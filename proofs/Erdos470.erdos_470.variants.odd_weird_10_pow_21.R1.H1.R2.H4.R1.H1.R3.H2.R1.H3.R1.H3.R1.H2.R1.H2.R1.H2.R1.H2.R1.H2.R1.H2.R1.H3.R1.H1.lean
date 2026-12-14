import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 29. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 16, small sums other than 2, 5, 6, 14, 15 come from divisors of 61047) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 18 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A178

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

/- ### Subset sums grow along a coprime prime power (threshold 16) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 16 ≤ t → t + 16 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15]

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
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | _ => 0

private lemma rep_ok : ∀ b, b < 16 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 61047 % x = 0 ∧ x < 61047 := by decide

private lemma shift_ok : ∀ b, b < 16 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 61047 ∣ B) (hB : 61047 ≤ B) (hb : b < 16) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 61047 ≤ A) (hP0 : 61047 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 31 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 32 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 16 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 16) q
  have hml := Nat.mod_lt (t - 16) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 16 ≤ a ∧ a ≤ 3 * q + 15 ∧
      (b < 16 → bad b = false) ∧ q * b + 16 ≤ t := by
    by_cases hbad : (t - 16) / q < 16 ∧ bad ((t - 16) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 16) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 16) / q) ≤ q * ((t - 16) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 16) / q - shf ((t - 16) / q)) =
          q * ((t - 16) / q) - q * shf ((t - 16) / q) := Nat.mul_sub _ _ _
      exact ⟨16 + (t - 16) % q + q * shf ((t - 16) / q), (t - 16) / q - shf ((t - 16) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨16 + (t - 16) % q, (t - 16) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 16) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 16 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 16 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 61047 ≤ A) (hP0 : 61047 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 31 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 32 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1887/1000 -/

private lemma grow' {A q : ℕ} (hA : 61047 ≤ A) (hP0 : 61047 ∣ A) (hP : PP A)
    (hr : 1887 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 3 * q + 31 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1887 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 32 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1887 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 61047 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1887 * A) = 1887 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1887 * (A * q ^ e) = (1887 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 61047 ≤ A) (hP0 : 61047 ∣ A) (hP : PP A)
    (hr : 1887 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q) (hs : 4 * q + 35 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1887 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 35 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 35 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 61047 ≤ A) (hP0 : 61047 ∣ A) (hP : PP A)
    (hr0 : 1887 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 31 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 61047 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 61047 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 16 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 32) ||
    containedB [(16, S - P - 16)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1887 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1887 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (nle (3 * min cap ((2 * A - 1) / d) + 31 + A) (S) &&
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
      PP A ∧ 1887 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 61047 ≤ A → 61047 ∣ A → 39 ≤ lo + 2 * k →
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
    3 * r + 31 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 61047 ≤ A) (hP0 : 61047 ∣ A) (hP : PP A)
    (hr0 : 1887 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 29 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 61047 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 61047 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 16 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 61047 ≤ A → 61047 ∣ A → 29 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 61047 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^e * 17^e * 19^e times 6 further primes, the first at least 29. -/

private def PF (b0 b1 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 17 ^ b2 * 19 ^ b3

private def SF (b0 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 17 b2 * sigmaPE 19 b3

private lemma sigPF (b0 b1 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3).divisors, d = SF b0 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 17 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b0 b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 61047 ≤ PF b0 b1 b2 b3 := by
  unfold PF
  calc (61047 : ℕ) = 3 ^ 3 * 7 ^ 1 * 17 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 17 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 61047 ∣ PF b0 b1 b2 b3 := by
  unfold PF
  rw [show (61047 : ℕ) = 3 ^ 3 * 7 ^ 1 * 17 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 17 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 _b1 _b2 _b3 q : ℕ) : Bool :=
  (q == 29) ||
  ((decide (33 ≤ q)))

private def caseOK (b0 b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 q ||
  (decide (18 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) ||
  decide (SF b0 b1 b2 b3 * tN q 5 ≤ 2 * PF b0 b1 b2 b3 * tD q 5)

private def qsR (b0 b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b0 b1 b2 b3 q e))

private def qsOK (b0 b1 b2 b3 : ℕ) : Bool := qsR b0 b1 b2 b3 29 235

private def boxOK (b0 b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3) ||
    qsOK b0 b1 b2 b3

private lemma box_of {b0 b1 b2 b3 : ℕ} (hq : qsOK b0 b1 b2 b3 = true) : boxOK b0 b1 b2 b3 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b0 b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 29 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 b3 * (29 + 2 * c) * RQ (29 + 2 * c)) : qsOK b0 b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 29 + 2 * c ≤ 29 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 29 + 2 * i ≤ (29 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b0 b1 b2 b3 * (29 + 2 * c) * RQ (29 + 2 * c) ≤ PF b0 b1 b2 b3 * (29 + 2 * i) ^ e * RQ (29 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 b3 * (29 + 2 * i) ^ e * RQ (29 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b0 b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 29 c = true)
    (hcut : SF b0 b1 b2 b3 * tN (29 + 2 * c) 5 ≤ 2 * PF b0 b1 b2 b3 * tD (29 + 2 * c) 5) : qsOK b0 b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 29 + 2 * c ≤ 29 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 5 _ _ hqq (by omega)
    have hD := tD_pos 5 (29 + 2 * c) (by omega)
    have k1 : SF b0 b1 b2 b3 * tN (29 + 2 * i) 5 ≤ 2 * PF b0 b1 b2 b3 * tD (29 + 2 * i) 5 := by
      have k2 := Nat.mul_le_mul_right (tD (29 + 2 * i) 5) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b1 b2 b3 * tN (29 + 2 * i) 5 * tD (29 + 2 * c) 5
          = SF b0 b1 b2 b3 * (tN (29 + 2 * i) 5 * tD (29 + 2 * c) 5) := by ring
        _ ≤ SF b0 b1 b2 b3 * (tN (29 + 2 * c) 5 * tD (29 + 2 * i) 5) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b1 b2 b3 * tN (29 + 2 * c) 5 * tD (29 + 2 * i) 5 := by ring
        _ ≤ 2 * PF b0 b1 b2 b3 * tD (29 + 2 * c) 5 * tD (29 + 2 * i) 5 := k2
        _ = 2 * PF b0 b1 b2 b3 * tD (29 + 2 * i) 5 * tD (29 + 2 * c) 5 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 16 + 16 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 32 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 16 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 16 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 16 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 16 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 16 + m * q ^ a) = q * ((t - w) / q) + 16 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 16 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private lemma run3 : ∀ s, 17 ≤ s → s ≤ 17 + 3 - 1 → ∃ U ⊆ (2261 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [19, 17, 7, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 2261 ∣ m) (ha : 1 ≤ a) (hA : 61047 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1887 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1887 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 17 ≤ s → s ≤ 17 + 3 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run3 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run7 : ∀ s, 17 ≤ s → s ≤ 17 + 7 - 1 → ∃ U ⊆ (8721 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [19, 17, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp7 {m a : ℕ} (hqm : ¬ 7 ∣ m) (hm0 : 8721 ∣ m) (ha : 1 ≤ a) (hA : 61047 ≤ m * 7 ^ a)
    (hP : PP (m * 7 ^ a)) (hr : 1887 * (m * 7 ^ a) ≤ 1000 * ∑ d ∈ (m * 7 ^ a).divisors, d) :
    PP (m * 7 ^ (a + 1)) ∧ 1887 * (m * 7 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 7 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 17 ≤ s → s ≤ 17 + 7 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run7 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run17 : ∀ s, 19 ≤ s → s ≤ 19 + 17 - 1 → ∃ U ⊆ (3591 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp17 {m a : ℕ} (hqm : ¬ 17 ∣ m) (hm0 : 3591 ∣ m) (ha : 1 ≤ a) (hA : 61047 ≤ m * 17 ^ a)
    (hP : PP (m * 17 ^ a)) (hr : 1887 * (m * 17 ^ a) ≤ 1000 * ∑ d ∈ (m * 17 ^ a).divisors, d) :
    PP (m * 17 ^ (a + 1)) ∧ 1887 * (m * 17 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 17 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 17 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run17 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 24 ≤ s → s ≤ 24 + 19 - 1 → ∃ U ⊆ (3213 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [27, 21, 17, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 3213 ∣ m) (ha : 1 ≤ a) (hA : 61047 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1887 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1887 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 24 ≤ s → s ≤ 24 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 3 1 1 1) ∧ 1887 * PF 3 1 1 1 ≤ 1000 * ∑ d ∈ (PF 3 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 3 1 1 1) (fs := [(3, 3), (7, 1), (17, 1), (19, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 3 ≤ b0) : PP (PF b0 1 1 1) ∧ 1887 * PF b0 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (7 ^ 1 * 17 ^ 1 * 19 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 2261 ∣ 7 ^ 1 * 17 ^ 1 * 19 ^ 1 := by norm_num
    have hA : 61047 ≤ (7 ^ 1 * 17 ^ 1 * 19 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp3 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 7 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 17 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b1 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) : PP (PF b0 b1 1 1) ∧ 1887 * PF b0 b1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 = (3 ^ b0 * 17 ^ 1 * 19 ^ 1) * 7 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 8721 ∣ 3 ^ b0 * 17 ^ 1 * 19 ^ 1 := by
      rw [show (8721 : ℕ) = 3 ^ 3 * 17 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _))
    have hA : 61047 ≤ (3 ^ b0 * 17 ^ 1 * 19 ^ 1) * 7 ^ n := by rw [← e1]; exact P0_le hb0 hn (le_refl _) (le_refl _)
    exact bp7 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 17 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b0 b1 b2 1) ∧ 1887 * PF b0 b1 b2 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS2 hb0 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 x 1 = (3 ^ b0 * 7 ^ b1 * 19 ^ 1) * 17 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 3591 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ 1 := by
      rw [show (3591 : ℕ) = 3 ^ 3 * 7 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (dvd_refl _))
    have hA : 61047 ≤ (3 ^ b0 * 7 ^ b1 * 19 ^ 1) * 17 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hn (le_refl _)
    exact bp17 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b0 b1 b2 b3) ∧ 1887 * PF b0 b1 b2 b3 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS3 hb0 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 x = (3 ^ b0 * 7 ^ b1 * 17 ^ b2) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 3213 ∣ 3 ^ b0 * 7 ^ b1 * 17 ^ b2 := by
      rw [show (3213 : ℕ) = 3 ^ 3 * 7 ^ 1 * 17 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 17 hb2))
    have hA : 61047 ≤ (3 ^ b0 * 7 ^ b1 * 17 ^ b2) * 19 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hn
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 17 ^ b2)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b0 b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 lo a = true) (h2 : qsR b0 b1 b2 b3 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 q e : ℕ} (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) : caseOK b0 b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def X0 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X2 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 3 1 1 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 3 1 1 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def QS2 : PLift (qsR 3 1 2 1 29 1 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 1) 2 99582 1299 2186029428 912924672000 457450383411 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 1) 2 2186029428 912924672000 457450383411 133 1033 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 2186029428 912924672000 457450383411 285 463 = true) := ⟨by decide +kernel⟩
private lemma O6 : gBB 2 243 2186029428 912924672000 457450383411 = true :=
  gBB_succ (k := 1) (J := 463) (by decide +kernel) (qloop_seg (gBB 1) 2 2186029428 912924672000 457450383411 285 99715 463 S5.down (qloop_seg (gBB 1) 2 2186029428 912924672000 457450383411 133 99582 1033 S4.down T3.down))

private def E7 : PLift (eloop (gBB 2) 3 241 526833092155 3772416000 1898134371 99 58081 58323 = true) := ⟨by decide +kernel⟩
private def T8 : PLift (qloop (gBB 1) 2 99630 1111 1901924520 1048731648000 525783220767 = true) := ⟨by decide +kernel⟩
private def S9 : PLift (segQ (gBB 1) 2 1901924520 1048731648000 525783220767 189 733 = true) := ⟨by decide +kernel⟩
private def S10 : PLift (segQ (gBB 1) 2 1901924520 1048731648000 525783220767 181 371 = true) := ⟨by decide +kernel⟩
private lemma O11 : gBB 2 279 1901924520 1048731648000 525783220767 = true :=
  gBB_succ (k := 1) (J := 371) (by decide +kernel) (qloop_seg (gBB 1) 2 1901924520 1048731648000 525783220767 181 99819 371 S10.down (qloop_seg (gBB 1) 2 1901924520 1048731648000 525783220767 189 99630 733 S9.down T8.down))

private def E12 : PLift (eloop (gBB 2) 3 277 526833092155 3772416000 1898134371 99 76729 77007 = true) := ⟨by decide +kernel⟩
private def T13 : PLift (qloop (gBB 1) 2 99640 1081 1861601032 1071366144000 537172026993 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segQ (gBB 1) 2 1861601032 1071366144000 537172026993 186 709 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segQ (gBB 1) 2 1861601032 1071366144000 537172026993 174 361 = true) := ⟨by decide +kernel⟩
private lemma O16 : gBB 2 285 1861601032 1071366144000 537172026993 = true :=
  gBB_succ (k := 1) (J := 361) (by decide +kernel) (qloop_seg (gBB 1) 2 1861601032 1071366144000 537172026993 174 99826 361 S15.down (qloop_seg (gBB 1) 2 1861601032 1071366144000 537172026993 186 99640 709 S14.down T13.down))

private def E17 : PLift (eloop (gBB 2) 3 283 526833092155 3772416000 1898134371 99 80089 80373 = true) := ⟨by decide +kernel⟩
private def T18 : PLift (qloop (gBB 1) 2 99679 963 1683172818 1184538624000 594116058123 = true) := ⟨by decide +kernel⟩
private def S19 : PLift (segQ (gBB 1) 2 1683172818 1184538624000 594116058123 175 613 = true) := ⟨by decide +kernel⟩
private def S20 : PLift (segQ (gBB 1) 2 1683172818 1184538624000 594116058123 146 321 = true) := ⟨by decide +kernel⟩
private lemma O21 : gBB 2 315 1683172818 1184538624000 594116058123 = true :=
  gBB_succ (k := 1) (J := 321) (by decide +kernel) (qloop_seg (gBB 1) 2 1683172818 1184538624000 594116058123 146 99854 321 S20.down (qloop_seg (gBB 1) 2 1683172818 1184538624000 594116058123 175 99679 613 S19.down T18.down))

private def E22 : PLift (eloop (gBB 2) 3 313 526833092155 3772416000 1898134371 99 97969 98283 = true) := ⟨by decide +kernel⟩
private def T23 : PLift (qloop (gBB 1) 2 99710 913 1591640761 1252442112000 628282476801 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 1) 2 1591640761 1252442112000 628282476801 171 571 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 1) 2 1591640761 1252442112000 628282476801 119 333 = true) := ⟨by decide +kernel⟩
private lemma O26 : gBB 2 333 1591640761 1252442112000 628282476801 = true :=
  gBB_succ (k := 1) (J := 333) (by decide +kernel) (qloop_seg (gBB 1) 2 1591640761 1252442112000 628282476801 119 99881 333 S25.down (qloop_seg (gBB 1) 2 1591640761 1252442112000 628282476801 171 99710 571 S24.down T23.down))

private def E27 : PLift (eloop (gBB 2) 3 331 526833092155 3772416000 1898134371 99 109561 109893 = true) := ⟨by decide +kernel⟩
private def T28 : PLift (qloop (gBB 1) 2 99721 897 1563302944 1275076608000 639671283027 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 1) 2 1563302944 1275076608000 639671283027 163 571 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 1) 2 1563302944 1275076608000 639671283027 116 339 = true) := ⟨by decide +kernel⟩
private lemma O31 : gBB 2 339 1563302944 1275076608000 639671283027 = true :=
  gBB_succ (k := 1) (J := 339) (by decide +kernel) (qloop_seg (gBB 1) 2 1563302944 1275076608000 639671283027 116 99884 339 S30.down (qloop_seg (gBB 1) 2 1563302944 1275076608000 639671283027 163 99721 571 S29.down T28.down))

private def E32 : PLift (eloop (gBB 2) 3 337 526833092155 3772416000 1898134371 99 113569 113907 = true) := ⟨by decide +kernel⟩
private def T33 : PLift (qloop (gBB 1) 2 99766 837 1435512512 1388249088000 696615314157 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 1) 2 1435512512 1388249088000 696615314157 88 661 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 1) 2 1435512512 1388249088000 696615314157 146 369 = true) := ⟨by decide +kernel⟩
private lemma O36 : gBB 2 369 1435512512 1388249088000 696615314157 = true :=
  gBB_succ (k := 1) (J := 369) (by decide +kernel) (qloop_seg (gBB 1) 2 1435512512 1388249088000 696615314157 146 99854 369 S35.down (qloop_seg (gBB 1) 2 1435512512 1388249088000 696615314157 88 99766 661 S34.down T33.down))

private def E37 : PLift (eloop (gBB 2) 3 367 526833092155 3772416000 1898134371 99 134689 135057 = true) := ⟨by decide +kernel⟩
private def T38 : PLift (qloop (gBB 2) 3 99763 633 526833092155 3772416000 1898134371 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 85 463 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 12 439 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 9 421 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 6 409 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 20 369 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 14 339 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 2 333 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 8 315 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 14 285 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 2 279 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 17 243 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 6 229 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 2) 3 526833092155 3772416000 1898134371 35 159 = true) := ⟨by decide +kernel⟩
private lemma O52 : gBB 3 61 526833092155 3772416000 1898134371 = true :=
  gBB_succ (k := 2) (J := 159) (by decide +kernel) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 35 99965 159 S51.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 6 99959 229 S50.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99958 241 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 241) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 241) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 241) (s := 242) (rec_ok (a := gtest 912924672000 457450383411) O6) E7.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 17 99941 243 S49.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99940 277 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 277) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 277) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 277) (s := 278) (rec_ok (a := gtest 1048731648000 525783220767) O11) E12.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 2 99938 279 S48.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99937 283 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 283) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 283) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 1071366144000 537172026993) O16) E17.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 14 99923 285 S47.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99922 313 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 313) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 313) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 1184538624000 594116058123) O21) E22.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 8 99914 315 S46.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99913 331 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 331) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 331) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 1252442112000 628282476801) O26) E27.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 2 99911 333 S45.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99910 337 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 337) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 337) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 1275076608000 639671283027) O31) E32.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 14 99896 339 S44.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 1 99895 367 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (q := 367) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 367) (cap := 526833092155) (num := 3772416000) (den := 1898134371) (n := 99) (pw := 367) (s := 368) (rec_ok (a := gtest 1388249088000 696615314157) O36) E37.down)) (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 20 99875 369 S43.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 6 99869 409 S42.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 9 99860 421 S41.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 12 99848 439 S40.down (qloop_seg (gBB 2) 3 526833092155 3772416000 1898134371 85 99763 463 S39.down T38.down))))))))))))))))))))

private def H53 : PLift ((gtest 222635417600 111989927889 || gBB 3 61 8929374443 222635417600 111989927889) = true) := ⟨by decide +kernel⟩
private def H54 : PLift ((gtest 13135552512000 6607405745451 || gBB 3 61 151345329 13135552512000 6607405745451) = true) := ⟨by decide +kernel⟩
private def E55 : PLift (eloop (gBB 3) 4 59 31083152437156 62873600 32171769 97 12117361 12326281 = true) := ⟨by decide +kernel⟩
private def T56 : PLift (qloop (gBB 1) 2 99553 1497 3352729202 595538739200 298264470399 = true) := ⟨by decide +kernel⟩
private def S57 : PLift (segQ (gBB 1) 2 3352729202 595538739200 298264470399 158 1181 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segQ (gBB 1) 2 3352729202 595538739200 298264470399 289 603 = true) := ⟨by decide +kernel⟩
private lemma O59 : gBB 2 129 3352729202 595538739200 298264470399 = true :=
  gBB_succ (k := 1) (J := 603) (by decide +kernel) (qloop_seg (gBB 1) 2 3352729202 595538739200 298264470399 289 99711 603 S58.down (qloop_seg (gBB 1) 2 3352729202 595538739200 298264470399 158 99553 1181 S57.down T56.down))

private def H60 : PLift ((gtest 75638072524800 37879587740673 || gBB 2 129 26399442 75638072524800 37879587740673) = true) := ⟨by decide +kernel⟩
private def E61 : PLift (eloop (gBB 2) 3 127 425796608728 4652646400 2348539137 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T62 : PLift (qloop (gBB 1) 2 99522 1483 3250355791 614149324800 307658626947 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 1) 2 3250355791 614149324800 307658626947 216 1051 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 1) 2 3250355791 614149324800 307658626947 262 527 = true) := ⟨by decide +kernel⟩
private lemma O65 : gBB 2 133 3250355791 614149324800 307658626947 = true :=
  gBB_succ (k := 1) (J := 527) (by decide +kernel) (qloop_seg (gBB 1) 2 3250355791 614149324800 307658626947 262 99738 527 S64.down (qloop_seg (gBB 1) 2 3250355791 614149324800 307658626947 216 99522 1051 S63.down T62.down))

private def H66 : PLift ((gtest 80458214195200 40303280130057 || gBB 2 133 24811876 80458214195200 40303280130057) = true) := ⟨by decide +kernel⟩
private def E67 : PLift (eloop (gBB 2) 3 131 425796608728 4652646400 2348539137 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T68 : PLift (qloop (gBB 1) 2 99553 1343 3108004443 642065203200 321749861769 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 1) 2 3108004443 642065203200 321749861769 125 1093 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 1) 2 3108004443 642065203200 321749861769 135 823 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 1) 2 3108004443 642065203200 321749861769 187 449 = true) := ⟨by decide +kernel⟩
private lemma O72 : gBB 2 139 3108004443 642065203200 321749861769 = true :=
  gBB_succ (k := 1) (J := 449) (by decide +kernel) (qloop_seg (gBB 1) 2 3108004443 642065203200 321749861769 187 99813 449 S71.down (qloop_seg (gBB 1) 2 3108004443 642065203200 321749861769 135 99678 823 S70.down (qloop_seg (gBB 1) 2 3108004443 642065203200 321749861769 125 99553 1093 S69.down T68.down)))

private def H73 : PLift ((gtest 87967585484800 44079731062353 || gBB 2 139 22686163 87967585484800 44079731062353) = true) := ⟨by decide +kernel⟩
private def E74 : PLift (eloop (gBB 2) 3 137 425796608728 4652646400 2348539137 98 2571353 2590260 = true) := ⟨by decide +kernel⟩
private def T75 : PLift (qloop (gBB 1) 2 99573 1283 3063284954 651370496000 326446940043 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 1) 2 3063284954 651370496000 326446940043 77 1129 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 1) 2 3063284954 651370496000 326446940043 150 829 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 1) 2 3063284954 651370496000 326446940043 51 727 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 1) 2 3063284954 651370496000 326446940043 149 429 = true) := ⟨by decide +kernel⟩
private lemma O80 : gBB 2 141 3063284954 651370496000 326446940043 = true :=
  gBB_succ (k := 1) (J := 429) (by decide +kernel) (qloop_seg (gBB 1) 2 3063284954 651370496000 326446940043 149 99851 429 S79.down (qloop_seg (gBB 1) 2 3063284954 651370496000 326446940043 51 99800 727 S78.down (qloop_seg (gBB 1) 2 3063284954 651370496000 326446940043 150 99650 829 S77.down (qloop_seg (gBB 1) 2 3063284954 651370496000 326446940043 77 99573 1129 S76.down T75.down))))

private def H81 : PLift ((gtest 90545151590400 45376124665977 || gBB 2 141 22038021 90545151590400 45376124665977) = true) := ⟨by decide +kernel⟩
private def E82 : PLift (eloop (gBB 2) 3 139 425796608728 4652646400 2348539137 98 2685619 2705080 = true) := ⟨by decide +kernel⟩
private def T83 : PLift (qloop (gBB 1) 2 99645 1065 2857695360 697896960000 349932331413 = true) := ⟨by decide +kernel⟩
private def S84 : PLift (segQ (gBB 1) 2 2857695360 697896960000 349932331413 73 919 = true) := ⟨by decide +kernel⟩
private def S85 : PLift (segQ (gBB 1) 2 2857695360 697896960000 349932331413 153 613 = true) := ⟨by decide +kernel⟩
private def S86 : PLift (segQ (gBB 1) 2 2857695360 697896960000 349932331413 129 355 = true) := ⟨by decide +kernel⟩
private lemma O87 : gBB 2 151 2857695360 697896960000 349932331413 = true :=
  gBB_succ (k := 1) (J := 355) (by decide +kernel) (qloop_seg (gBB 1) 2 2857695360 697896960000 349932331413 129 99871 355 S86.down (qloop_seg (gBB 1) 2 2857695360 697896960000 349932331413 153 99718 613 S85.down (qloop_seg (gBB 1) 2 2857695360 697896960000 349932331413 73 99645 919 S84.down T83.down)))

private def H88 : PLift ((gtest 103991299686400 52139917380537 || gBB 2 151 19179163 103991299686400 52139917380537) = true) := ⟨by decide +kernel⟩
private def E89 : PLift (eloop (gBB 2) 3 149 425796608728 4652646400 2348539137 98 3307949 3330300 = true) := ⟨by decide +kernel⟩
private def T90 : PLift (qloop (gBB 1) 2 99683 951 2712080310 735118131200 368720644509 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 1) 2 2712080310 735118131200 368720644509 109 733 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 1) 2 2712080310 735118131200 368720644509 81 571 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 1) 2 2712080310 735118131200 368720644509 57 457 = true) := ⟨by decide +kernel⟩
private def S94 : PLift (segQ (gBB 1) 2 2712080310 735118131200 368720644509 70 317 = true) := ⟨by decide +kernel⟩
private lemma O95 : gBB 2 159 2712080310 735118131200 368720644509 = true :=
  gBB_succ (k := 1) (J := 317) (by decide +kernel) (qloop_seg (gBB 1) 2 2712080310 735118131200 368720644509 70 99930 317 S94.down (qloop_seg (gBB 1) 2 2712080310 735118131200 368720644509 57 99873 457 S93.down (qloop_seg (gBB 1) 2 2712080310 735118131200 368720644509 81 99792 571 S92.down (qloop_seg (gBB 1) 2 2712080310 735118131200 368720644509 109 99683 733 S91.down T90.down))))

private def H96 : PLift ((gtest 115418199244800 57889141187913 || gBB 2 159 17274396 115418199244800 57889141187913) = true) := ⟨by decide +kernel⟩
private def E97 : PLift (eloop (gBB 2) 3 157 425796608728 4652646400 2348539137 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T98 : PLift (qloop (gBB 1) 2 99705 885 2612249133 763034009600 382811879331 = true) := ⟨by decide +kernel⟩
private def S99 : PLift (segQ (gBB 1) 2 2612249133 763034009600 382811879331 76 733 = true) := ⟨by decide +kernel⟩
private def S100 : PLift (segQ (gBB 1) 2 2612249133 763034009600 382811879331 96 541 = true) := ⟨by decide +kernel⟩
private def S101 : PLift (segQ (gBB 1) 2 2612249133 763034009600 382811879331 66 409 = true) := ⟨by decide +kernel⟩
private def S102 : PLift (segQ (gBB 1) 2 2612249133 763034009600 382811879331 57 295 = true) := ⟨by decide +kernel⟩
private lemma O103 : gBB 2 165 2612249133 763034009600 382811879331 = true :=
  gBB_succ (k := 1) (J := 295) (by decide +kernel) (qloop_seg (gBB 1) 2 2612249133 763034009600 382811879331 57 99943 295 S102.down (qloop_seg (gBB 1) 2 2612249133 763034009600 382811879331 66 99877 409 S101.down (qloop_seg (gBB 1) 2 2612249133 763034009600 382811879331 96 99781 541 S100.down (qloop_seg (gBB 1) 2 2612249133 763034009600 382811879331 76 99705 733 S99.down T98.down))))

private def H104 : PLift ((gtest 124379196211200 62398336330953 || gBB 2 165 16026068 124379196211200 62398336330953) = true) := ⟨by decide +kernel⟩
private def E105 : PLift (eloop (gBB 2) 3 163 425796608728 4652646400 2348539137 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T106 : PLift (qloop (gBB 1) 2 99733 801 2461252073 809560473600 406297270701 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 1) 2 2461252073 809560473600 406297270701 151 499 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 1) 2 2461252073 809560473600 406297270701 116 267 = true) := ⟨by decide +kernel⟩
private lemma O109 : gBB 2 175 2461252073 809560473600 406297270701 = true :=
  gBB_succ (k := 1) (J := 267) (by decide +kernel) (qloop_seg (gBB 1) 2 2461252073 809560473600 406297270701 116 99884 267 S108.down (qloop_seg (gBB 1) 2 2461252073 809560473600 406297270701 151 99733 499 S107.down T106.down))

private def H110 : PLift ((gtest 140058614579200 70289427831273 || gBB 2 175 14226890 140058614579200 70289427831273) = true) := ⟨by decide +kernel⟩
private def E111 : PLift (eloop (gBB 2) 3 173 425796608728 4652646400 2348539137 98 5177717 5207820 = true) := ⟨by decide +kernel⟩
private def T112 : PLift (qloop (gBB 1) 2 99750 751 2352467451 846781644800 425085583797 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 1) 2 2352467451 846781644800 425085583797 144 463 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 1) 2 2352467451 846781644800 425085583797 106 251 = true) := ⟨by decide +kernel⟩
private lemma O115 : gBB 2 183 2352467451 846781644800 425085583797 = true :=
  gBB_succ (k := 1) (J := 251) (by decide +kernel) (qloop_seg (gBB 1) 2 2352467451 846781644800 425085583797 106 99894 251 S114.down (qloop_seg (gBB 1) 2 2352467451 846781644800 425085583797 144 99750 463 S113.down T112.down))

private def H116 : PLift ((gtest 153272130355200 76940490667257 || gBB 2 183 12997057 153272130355200 76940490667257) = true) := ⟨by decide +kernel⟩
private def E117 : PLift (eloop (gBB 2) 3 181 425796608728 4652646400 2348539137 98 5929741 5962684 = true) := ⟨by decide +kernel⟩
private def T118 : PLift (qloop (gBB 1) 2 99767 701 2229301616 893308108800 448570975167 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 1) 2 2229301616 893308108800 448570975167 101 499 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 1) 2 2229301616 893308108800 448570975167 132 235 = true) := ⟨by decide +kernel⟩
private lemma O121 : gBB 2 193 2229301616 893308108800 448570975167 = true :=
  gBB_succ (k := 1) (J := 235) (by decide +kernel) (qloop_seg (gBB 1) 2 2229301616 893308108800 448570975167 132 99868 235 S120.down (qloop_seg (gBB 1) 2 2229301616 893308108800 448570975167 101 99767 499 S119.down T118.down))

private def H122 : PLift ((gtest 170626501427200 85677056256897 || gBB 2 193 11671736 170626501427200 85677056256897) = true) := ⟨by decide +kernel⟩
private def E123 : PLift (eloop (gBB 2) 3 191 425796608728 4652646400 2348539137 98 6967871 7004544 = true) := ⟨by decide +kernel⟩
private def T124 : PLift (qloop (gBB 1) 2 99770 691 2206200045 902613401600 453268053441 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 1) 2 2206200045 902613401600 453268053441 102 487 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 1) 2 2206200045 902613401600 453268053441 75 337 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 1) 2 2206200045 902613401600 453268053441 53 231 = true) := ⟨by decide +kernel⟩
private lemma O128 : gBB 2 195 2206200045 902613401600 453268053441 = true :=
  gBB_succ (k := 1) (J := 231) (by decide +kernel) (qloop_seg (gBB 1) 2 2206200045 902613401600 453268053441 53 99947 231 S127.down (qloop_seg (gBB 1) 2 2206200045 902613401600 453268053441 75 99872 337 S126.down (qloop_seg (gBB 1) 2 2206200045 902613401600 453268053441 102 99770 487 S125.down T124.down)))

private def H129 : PLift ((gtest 174209039155200 87480734314113 || gBB 2 195 11431088 174209039155200 87480734314113) = true) := ⟨by decide +kernel⟩
private def E130 : PLift (eloop (gBB 2) 3 193 425796608728 4652646400 2348539137 98 7189057 7226500 = true) := ⟨by decide +kernel⟩
private def T131 : PLift (qloop (gBB 1) 2 99778 667 2139681450 930529280000 467359288263 = true) := ⟨by decide +kernel⟩
private def S132 : PLift (segQ (gBB 1) 2 2139681450 930529280000 467359288263 60 547 = true) := ⟨by decide +kernel⟩
private def S133 : PLift (segQ (gBB 1) 2 2139681450 930529280000 467359288263 105 337 = true) := ⟨by decide +kernel⟩
private def S134 : PLift (segQ (gBB 1) 2 2139681450 930529280000 467359288263 57 223 = true) := ⟨by decide +kernel⟩
private lemma O135 : gBB 2 201 2139681450 930529280000 467359288263 = true :=
  gBB_succ (k := 1) (J := 223) (by decide +kernel) (qloop_seg (gBB 1) 2 2139681450 930529280000 467359288263 57 99943 223 S134.down (qloop_seg (gBB 1) 2 2139681450 930529280000 467359288263 105 99838 337 S133.down (qloop_seg (gBB 1) 2 2139681450 930529280000 467359288263 60 99778 547 S132.down T131.down)))

private def H136 : PLift ((gtest 185179979366400 93004498364337 || gBB 2 201 10752168 185179979366400 93004498364337) = true) := ⟨by decide +kernel⟩
private def E137 : PLift (eloop (gBB 2) 3 199 425796608728 4652646400 2348539137 98 7880599 7920400 = true) := ⟨by decide +kernel⟩
private def T138 : PLift (qloop (gBB 1) 2 99793 627 2017993406 986361036800 495541757907 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 1) 2 2017993406 986361036800 495541757907 14 599 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 1) 2 2017993406 986361036800 495541757907 141 317 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 1) 2 2017993406 986361036800 495541757907 52 213 = true) := ⟨by decide +kernel⟩
private lemma O142 : gBB 2 213 2017993406 986361036800 495541757907 = true :=
  gBB_succ (k := 1) (J := 213) (by decide +kernel) (qloop_seg (gBB 1) 2 2017993406 986361036800 495541757907 52 99948 213 S141.down (qloop_seg (gBB 1) 2 2017993406 986361036800 495541757907 141 99807 317 S140.down (qloop_seg (gBB 1) 2 2017993406 986361036800 495541757907 14 99793 599 S139.down T138.down)))

private def H143 : PLift ((gtest 208126831411200 104559310918377 || gBB 2 213 9563949 208126831411200 104559310918377) = true) := ⟨by decide +kernel⟩
private def E144 : PLift (eloop (gBB 2) 3 211 425796608728 4652646400 2348539137 98 9393931 9438664 = true) := ⟨by decide +kernel⟩
private def T145 : PLift (qloop (gBB 1) 2 99824 583 1859373837 1070108672000 537815462373 = true) := ⟨by decide +kernel⟩
private def S146 : PLift (segQ (gBB 1) 2 1859373837 1070108672000 537815462373 108 367 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 1) 2 1859373837 1070108672000 537815462373 68 231 = true) := ⟨by decide +kernel⟩
private lemma O148 : gBB 2 231 1859373837 1070108672000 537815462373 = true :=
  gBB_succ (k := 1) (J := 231) (by decide +kernel) (qloop_seg (gBB 1) 2 1859373837 1070108672000 537815462373 68 99932 231 S147.down (qloop_seg (gBB 1) 2 1859373837 1070108672000 537815462373 108 99824 367 S146.down T145.down))

private def E149 : PLift (eloop (gBB 2) 3 229 425796608728 4652646400 2348539137 99 52441 52671 = true) := ⟨by decide +kernel⟩
private def T150 : PLift (qloop (gBB 1) 2 99842 559 1766790907 1125940428800 565997932017 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 1) 2 1766790907 1125940428800 565997932017 51 457 = true) := ⟨by decide +kernel⟩
private def S152 : PLift (segQ (gBB 1) 2 1766790907 1125940428800 565997932017 107 243 = true) := ⟨by decide +kernel⟩
private lemma O153 : gBB 2 243 1766790907 1125940428800 565997932017 = true :=
  gBB_succ (k := 1) (J := 243) (by decide +kernel) (qloop_seg (gBB 1) 2 1766790907 1125940428800 565997932017 107 99893 243 S152.down (qloop_seg (gBB 1) 2 1766790907 1125940428800 565997932017 51 99842 457 S151.down T150.down))

private def E154 : PLift (eloop (gBB 2) 3 241 425796608728 4652646400 2348539137 99 58081 58323 = true) := ⟨by decide +kernel⟩
private def T155 : PLift (qloop (gBB 2) 3 99843 419 425796608728 4652646400 2348539137 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 51 317 = true) := ⟨by decide +kernel⟩
private def S157 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 17 283 = true) := ⟨by decide +kernel⟩
private def S158 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 3 277 = true) := ⟨by decide +kernel⟩
private def S159 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 17 243 = true) := ⟨by decide +kernel⟩
private def S160 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 5 231 = true) := ⟨by decide +kernel⟩
private def S161 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 8 213 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 5 201 = true) := ⟨by decide +kernel⟩
private def S163 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 2 195 = true) := ⟨by decide +kernel⟩
private def S164 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 4 183 = true) := ⟨by decide +kernel⟩
private def S165 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 3 175 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 4 165 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 2 159 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 3 151 = true) := ⟨by decide +kernel⟩
private def S169 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 4 141 = true) := ⟨by decide +kernel⟩
private def S170 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 2 133 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 1 129 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 2) 3 425796608728 4652646400 2348539137 11 105 = true) := ⟨by decide +kernel⟩
private lemma O173 : gBB 3 75 425796608728 4652646400 2348539137 = true :=
  gBB_succ (k := 2) (J := 105) (by decide +kernel) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 11 99989 105 S172.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99988 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 595538739200 298264470399) O59) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 16129) (s := 16257) H60.down E61.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99987 129 S171.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99986 131 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 131) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 131) (s := 132) (rec_ok (a := gtest 614149324800 307658626947) O65) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 17161) (s := 17293) H66.down E67.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 2 99984 133 S170.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99983 137 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 137) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 137) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 137) (s := 138) (rec_ok (a := gtest 642065203200 321749861769) O72) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 137) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 18769) (s := 18907) H73.down E74.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99982 139 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 139) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 139) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 139) (s := 140) (rec_ok (a := gtest 651370496000 326446940043) O80) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 139) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 19321) (s := 19461) H81.down E82.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 4 99978 141 S169.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99977 149 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 149) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 149) (s := 150) (rec_ok (a := gtest 697896960000 349932331413) O87) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 22201) (s := 22351) H88.down E89.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 3 99974 151 S168.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99973 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 735118131200 368720644509) O95) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 24649) (s := 24807) H96.down E97.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 2 99971 159 S167.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99970 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 763034009600 382811879331) O103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 26569) (s := 26733) H104.down E105.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 4 99966 165 S166.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99965 173 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 173) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 173) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 173) (s := 174) (rec_ok (a := gtest 809560473600 406297270701) O109) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 173) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 29929) (s := 30103) H110.down E111.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 3 99962 175 S165.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99961 181 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 181) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 181) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 846781644800 425085583797) O115) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 181) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 32761) (s := 32943) H116.down E117.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 4 99957 183 S164.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99956 191 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 191) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 191) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 191) (s := 192) (rec_ok (a := gtest 893308108800 448570975167) O121) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 191) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 36481) (s := 36673) H122.down E123.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99955 193 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 193) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 902613401600 453268053441) O128) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 37249) (s := 37443) H129.down E130.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 2 99953 195 S163.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99952 199 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 199) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 199) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 199) (s := 200) (rec_ok (a := gtest 930529280000 467359288263) O135) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 199) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 39601) (s := 39801) H136.down E137.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 5 99947 201 S162.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99946 211 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 211) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 986361036800 495541757907) O142) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 98) (pw := 44521) (s := 44733) H143.down E144.down))) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 8 99938 213 S161.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99937 229 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 229) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 229) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 229) (s := 230) (rec_ok (a := gtest 1070108672000 537815462373) O148) E149.down)) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 5 99932 231 S160.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 1 99931 241 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (q := 241) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 241) (cap := 425796608728) (num := 4652646400) (den := 2348539137) (n := 99) (pw := 241) (s := 242) (rec_ok (a := gtest 1125940428800 565997932017) O153) E154.down)) (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 17 99914 243 S159.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 3 99911 277 S158.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 17 99894 283 S157.down (qloop_seg (gBB 2) 3 425796608728 4652646400 2348539137 51 99843 317 S156.down T155.down))))))))))))))))))))))))))))))))

private def H174 : PLift ((gtest 339706060800 171443357001 || gBB 3 75 5832830256 339706060800 171443357001) = true) := ⟨by decide +kernel⟩
private def H175 : PLift ((gtest 24798605312000 12515365061073 || gBB 3 75 79901784 24798605312000 12515365061073) = true) := ⟨by decide +kernel⟩
private def E176 : PLift (eloop (gBB 3) 4 73 31083152437156 62873600 32171769 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T177 : PLift (qloop (gBB 1) 2 99629 1115 3098091541 643825664000 322779358377 = true) := ⟨by decide +kernel⟩
private def S178 : PLift (segQ (gBB 1) 2 3098091541 643825664000 322779358377 152 811 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 1) 2 3098091541 643825664000 322779358377 75 661 = true) := ⟨by decide +kernel⟩
private def S180 : PLift (segQ (gBB 1) 2 3098091541 643825664000 322779358377 49 563 = true) := ⟨by decide +kernel⟩
private def S181 : PLift (segQ (gBB 1) 2 3098091541 643825664000 322779358377 95 373 = true) := ⟨by decide +kernel⟩
private lemma O182 : gBB 2 129 3098091541 643825664000 322779358377 = true :=
  gBB_succ (k := 1) (J := 373) (by decide +kernel) (qloop_seg (gBB 1) 2 3098091541 643825664000 322779358377 95 99905 373 S181.down (qloop_seg (gBB 1) 2 3098091541 643825664000 322779358377 49 99856 563 S180.down (qloop_seg (gBB 1) 2 3098091541 643825664000 322779358377 75 99781 661 S179.down (qloop_seg (gBB 1) 2 3098091541 643825664000 322779358377 152 99629 811 S178.down T177.down))))

private def H183 : PLift ((gtest 81770889216000 40992978513879 || gBB 2 129 24394421 81770889216000 40992978513879) = true) := ⟨by decide +kernel⟩
private def E184 : PLift (eloop (gBB 2) 3 127 393457625786 5029888000 2541569751 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T185 : PLift (qloop (gBB 1) 2 99659 1025 3003493326 663945216000 332945637381 = true) := ⟨by decide +kernel⟩
private def S186 : PLift (segQ (gBB 1) 2 3003493326 663945216000 332945637381 227 571 = true) := ⟨by decide +kernel⟩
private def S187 : PLift (segQ (gBB 1) 2 3003493326 663945216000 332945637381 114 343 = true) := ⟨by decide +kernel⟩
private lemma O188 : gBB 2 133 3003493326 663945216000 332945637381 = true :=
  gBB_succ (k := 1) (J := 343) (by decide +kernel) (qloop_seg (gBB 1) 2 3003493326 663945216000 332945637381 114 99886 343 S187.down (qloop_seg (gBB 1) 2 3003493326 663945216000 332945637381 227 99659 571 S186.down T185.down))

private def H189 : PLift ((gtest 86981853184000 43615878496911 || gBB 2 133 22927429 86981853184000 43615878496911) = true) := ⟨by decide +kernel⟩
private def E190 : PLift (eloop (gBB 2) 3 131 393457625786 5029888000 2541569751 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T191 : PLift (qloop (gBB 1) 2 99693 921 2871953472 694124544000 348195055887 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 1) 2 2871953472 694124544000 348195055887 199 523 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 1) 2 2871953472 694124544000 348195055887 108 307 = true) := ⟨by decide +kernel⟩
private lemma O194 : gBB 2 139 2871953472 694124544000 348195055887 = true :=
  gBB_succ (k := 1) (J := 307) (by decide +kernel) (qloop_seg (gBB 1) 2 2871953472 694124544000 348195055887 108 99892 307 S193.down (qloop_seg (gBB 1) 2 2871953472 694124544000 348195055887 199 99693 523 S192.down T191.down))

private def H195 : PLift ((gtest 95100092416000 47702722656519 || gBB 2 139 20963164 95100092416000 47702722656519) = true) := ⟨by decide +kernel⟩
private def E196 : PLift (eloop (gBB 2) 3 137 393457625786 5029888000 2541569751 98 2571353 2590260 = true) := ⟨by decide +kernel⟩
private def T197 : PLift (qloop (gBB 1) 2 99703 891 2830630401 704184320000 353278195389 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 1) 2 2830630401 704184320000 353278195389 196 499 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 1) 2 2830630401 704184320000 353278195389 101 297 = true) := ⟨by decide +kernel⟩
private lemma O200 : gBB 2 141 2830630401 704184320000 353278195389 = true :=
  gBB_succ (k := 1) (J := 297) (by decide +kernel) (qloop_seg (gBB 1) 2 2830630401 704184320000 353278195389 101 99899 297 S199.down (qloop_seg (gBB 1) 2 2830630401 704184320000 353278195389 196 99703 499 S198.down T197.down))

private def H201 : PLift ((gtest 97886650368000 49105669159071 || gBB 2 141 20364247 97886650368000 49105669159071) = true) := ⟨by decide +kernel⟩
private def E202 : PLift (eloop (gBB 2) 3 139 393457625786 5029888000 2541569751 98 2685619 2705080 = true) := ⟨by decide +kernel⟩
private def T203 : PLift (qloop (gBB 1) 2 99740 781 2640655206 754483200000 378693892899 = true) := ⟨by decide +kernel⟩
private def S204 : PLift (segQ (gBB 1) 2 2640655206 754483200000 378693892899 141 499 = true) := ⟨by decide +kernel⟩
private def S205 : PLift (segQ (gBB 1) 2 2640655206 754483200000 378693892899 119 261 = true) := ⟨by decide +kernel⟩
private lemma O206 : gBB 2 151 2640655206 754483200000 378693892899 = true :=
  gBB_succ (k := 1) (J := 261) (by decide +kernel) (qloop_seg (gBB 1) 2 2640655206 754483200000 378693892899 119 99881 261 S205.down (qloop_seg (gBB 1) 2 2640655206 754483200000 378693892899 141 99740 499 S204.down T203.down))

private def H207 : PLift ((gtest 112423026688000 56425390041951 || gBB 2 151 17722518 112423026688000 56425390041951) = true) := ⟨by decide +kernel⟩
private def E208 : PLift (eloop (gBB 2) 3 149 393457625786 5029888000 2541569751 98 3307949 3330300 = true) := ⟨by decide +kernel⟩
private def T209 : PLift (qloop (gBB 1) 2 99774 679 2413850464 824901632000 414275869413 = true) := ⟨by decide +kernel⟩
private def S210 : PLift (segQ (gBB 1) 2 2413850464 824901632000 414275869413 94 491 = true) := ⟨by decide +kernel⟩
private def S211 : PLift (segQ (gBB 1) 2 2413850464 824901632000 414275869413 77 337 = true) := ⟨by decide +kernel⟩
private def S212 : PLift (segQ (gBB 1) 2 2413850464 824901632000 414275869413 55 227 = true) := ⟨by decide +kernel⟩
private lemma O213 : gBB 2 165 2413850464 824901632000 414275869413 = true :=
  gBB_succ (k := 1) (J := 227) (by decide +kernel) (qloop_seg (gBB 1) 2 2413850464 824901632000 414275869413 55 99945 227 S212.down (qloop_seg (gBB 1) 2 2413850464 824901632000 414275869413 77 99868 337 S211.down (qloop_seg (gBB 1) 2 2413850464 824901632000 414275869413 94 99774 491 S210.down T209.down)))

private def H214 : PLift ((gtest 134463995904000 67526966714319 || gBB 2 165 14808898 134463995904000 67526966714319) = true) := ⟨by decide +kernel⟩
private def E215 : PLift (eloop (gBB 2) 3 163 393457625786 5029888000 2541569751 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T216 : PLift (qloop (gBB 1) 2 99791 629 2274321536 875200512000 439691566923 = true) := ⟨by decide +kernel⟩
private def S217 : PLift (segQ (gBB 1) 2 2274321536 875200512000 439691566923 29 571 = true) := ⟨by decide +kernel⟩
private def S218 : PLift (segQ (gBB 1) 2 2274321536 875200512000 439691566923 180 211 = true) := ⟨by decide +kernel⟩
private lemma O219 : gBB 2 175 2274321536 875200512000 439691566923 = true :=
  gBB_succ (k := 1) (J := 211) (by decide +kernel) (qloop_seg (gBB 1) 2 2274321536 875200512000 439691566923 180 99820 211 S218.down (qloop_seg (gBB 1) 2 2274321536 875200512000 439691566923 29 99791 571 S217.down T216.down))

private def H220 : PLift ((gtest 151414718464000 76066641077679 || gBB 2 175 13146367 151414718464000 76066641077679) = true) := ⟨by decide +kernel⟩
private def E221 : PLift (eloop (gBB 2) 3 173 393457625786 5029888000 2541569751 98 5177717 5207820 = true) := ⟨by decide +kernel⟩
private def T222 : PLift (qloop (gBB 1) 2 99801 597 2173799037 915439616000 460024124931 = true) := ⟨by decide +kernel⟩
private def S223 : PLift (segQ (gBB 1) 2 2173799037 915439616000 460024124931 70 457 = true) := ⟨by decide +kernel⟩
private def S224 : PLift (segQ (gBB 1) 2 2173799037 915439616000 460024124931 129 199 = true) := ⟨by decide +kernel⟩
private lemma O225 : gBB 2 183 2173799037 915439616000 460024124931 = true :=
  gBB_succ (k := 1) (J := 199) (by decide +kernel) (qloop_seg (gBB 1) 2 2173799037 915439616000 460024124931 129 99871 199 S224.down (qloop_seg (gBB 1) 2 2173799037 915439616000 460024124931 70 99801 457 S223.down T222.down))

private def H226 : PLift ((gtest 165699600384000 83264366612511 || gBB 2 183 12009939 165699600384000 83264366612511) = true) := ⟨by decide +kernel⟩
private def E227 : PLift (eloop (gBB 2) 3 181 393457625786 5029888000 2541569751 98 5929741 5962684 = true) := ⟨by decide +kernel⟩
private def T228 : PLift (qloop (gBB 1) 2 99818 559 2038640548 975798272000 490522961943 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 1) 2 2038640548 975798272000 490522961943 123 313 = true) := ⟨by decide +kernel⟩
private def S230 : PLift (segQ (gBB 1) 2 2038640548 975798272000 490522961943 59 195 = true) := ⟨by decide +kernel⟩
private lemma O231 : gBB 2 195 2038640548 975798272000 490522961943 = true :=
  gBB_succ (k := 1) (J := 195) (by decide +kernel) (qloop_seg (gBB 1) 2 2038640548 975798272000 490522961943 59 99941 195 S230.down (qloop_seg (gBB 1) 2 2038640548 975798272000 490522961943 123 99818 313 S229.down T228.down))

private def H232 : PLift ((gtest 188334096384000 94670931654999 || gBB 2 195 10562904 188334096384000 94670931654999) = true) := ⟨by decide +kernel⟩
private def E233 : PLift (eloop (gBB 2) 3 193 393457625786 5029888000 2541569751 98 7189057 7226500 = true) := ⟨by decide +kernel⟩
private def T234 : PLift (qloop (gBB 1) 2 99829 543 1977173998 1005977600000 505772380449 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 1) 2 1977173998 1005977600000 505772380449 103 337 = true) := ⟨by decide +kernel⟩
private def S236 : PLift (segQ (gBB 1) 2 1977173998 1005977600000 505772380449 68 201 = true) := ⟨by decide +kernel⟩
private lemma O237 : gBB 2 201 1977173998 1005977600000 505772380449 = true :=
  gBB_succ (k := 1) (J := 201) (by decide +kernel) (qloop_seg (gBB 1) 2 1977173998 1005977600000 505772380449 68 99932 201 S236.down (qloop_seg (gBB 1) 2 1977173998 1005977600000 505772380449 103 99829 337 S235.down T234.down))

private def H238 : PLift ((gtest 200194572288000 100648703709351 || gBB 2 201 9935547 200194572288000 100648703709351) = true) := ⟨by decide +kernel⟩
private def E239 : PLift (eloop (gBB 2) 3 199 393457625786 5029888000 2541569751 98 7880599 7920400 = true) := ⟨by decide +kernel⟩
private def T240 : PLift (qloop (gBB 1) 2 99848 517 1864728084 1066336256000 536271217461 = true) := ⟨by decide +kernel⟩
private def S241 : PLift (segQ (gBB 1) 2 1864728084 1066336256000 536271217461 54 409 = true) := ⟨by decide +kernel⟩
private def S242 : PLift (segQ (gBB 1) 2 1864728084 1066336256000 536271217461 98 213 = true) := ⟨by decide +kernel⟩
private lemma O243 : gBB 2 213 1864728084 1066336256000 536271217461 = true :=
  gBB_succ (k := 1) (J := 213) (by decide +kernel) (qloop_seg (gBB 1) 2 1864728084 1066336256000 536271217461 98 99902 213 S242.down (qloop_seg (gBB 1) 2 1864728084 1066336256000 536271217461 54 99848 409 S241.down T240.down))

private def E244 : PLift (eloop (gBB 2) 3 211 393457625786 5029888000 2541569751 99 44521 44733 = true) := ⟨by decide +kernel⟩
private def T245 : PLift (qloop (gBB 2) 3 99858 379 393457625786 5029888000 2541569751 = true) := ⟨by decide +kernel⟩
private def S246 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 48 283 = true) := ⟨by decide +kernel⟩
private def S247 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 13 257 = true) := ⟨by decide +kernel⟩
private def S248 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 9 239 = true) := ⟨by decide +kernel⟩
private def S249 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 5 229 = true) := ⟨by decide +kernel⟩
private def S250 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 8 213 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 5 201 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 2 195 = true) := ⟨by decide +kernel⟩
private def S253 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 5 183 = true) := ⟨by decide +kernel⟩
private def S254 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 3 175 = true) := ⟨by decide +kernel⟩
private def S255 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 4 165 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 6 151 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 4 141 = true) := ⟨by decide +kernel⟩
private def S258 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 2 133 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 1 129 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 2) 3 393457625786 5029888000 2541569751 16 95 = true) := ⟨by decide +kernel⟩
private lemma O261 : gBB 3 81 393457625786 5029888000 2541569751 = true :=
  gBB_succ (k := 2) (J := 95) (by decide +kernel) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 16 99984 95 S260.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99983 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 643825664000 322779358377) O182) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 16129) (s := 16257) H183.down E184.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99982 129 S259.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99981 131 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 131) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 131) (s := 132) (rec_ok (a := gtest 663945216000 332945637381) O188) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 17161) (s := 17293) H189.down E190.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 2 99979 133 S258.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99978 137 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 137) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 137) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 137) (s := 138) (rec_ok (a := gtest 694124544000 348195055887) O194) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 137) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 18769) (s := 18907) H195.down E196.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99977 139 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 139) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 139) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 139) (s := 140) (rec_ok (a := gtest 704184320000 353278195389) O200) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 139) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 19321) (s := 19461) H201.down E202.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 4 99973 141 S257.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99972 149 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 149) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 149) (s := 150) (rec_ok (a := gtest 754483200000 378693892899) O206) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 22201) (s := 22351) H207.down E208.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 6 99966 151 S256.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99965 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 824901632000 414275869413) O213) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 26569) (s := 26733) H214.down E215.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 4 99961 165 S255.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99960 173 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 173) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 173) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 173) (s := 174) (rec_ok (a := gtest 875200512000 439691566923) O219) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 173) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 29929) (s := 30103) H220.down E221.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 3 99957 175 S254.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99956 181 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 181) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 181) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 915439616000 460024124931) O225) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 181) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 32761) (s := 32943) H226.down E227.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 5 99951 183 S253.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99950 193 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 193) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 975798272000 490522961943) O231) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 37249) (s := 37443) H232.down E233.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 2 99948 195 S252.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99947 199 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 199) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 199) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 199) (s := 200) (rec_ok (a := gtest 1005977600000 505772380449) O237) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 199) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 98) (pw := 39601) (s := 39801) H238.down E239.down))) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 5 99942 201 S251.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 1 99941 211 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (q := 211) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 393457625786) (num := 5029888000) (den := 2541569751) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 1066336256000 536271217461) O243) E244.down)) (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 8 99933 213 S250.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 5 99928 229 S249.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 9 99919 239 S248.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 13 99906 257 S247.down (qloop_seg (gBB 2) 3 393457625786 5029888000 2541569751 48 99858 283 S246.down T245.down))))))))))))))))))))))))))

private def H262 : PLift ((gtest 397424025600 200784010329 || gBB 3 81 4980476275 397424025600 200784010329) = true) := ⟨by decide +kernel⟩
private def H263 : PLift ((gtest 31396560896000 15861936815991 || gBB 3 81 63044003 31396560896000 15861936815991) = true) := ⟨by decide +kernel⟩
private def E264 : PLift (eloop (gBB 3) 4 79 31083152437156 62873600 32171769 97 38950081 39449441 = true) := ⟨by decide +kernel⟩
private def T265 : PLift (qloop (gBB 1) 2 99687 939 3111115247 640807731200 321428144079 = true) := ⟨by decide +kernel⟩
private def S266 : PLift (segQ (gBB 1) 2 3111115247 640807731200 321428144079 85 769 = true) := ⟨by decide +kernel⟩
private def S267 : PLift (segQ (gBB 1) 2 3111115247 640807731200 321428144079 123 523 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 1) 2 3111115247 640807731200 321428144079 105 313 = true) := ⟨by decide +kernel⟩
private lemma O269 : gBB 2 105 3111115247 640807731200 321428144079 = true :=
  gBB_succ (k := 1) (J := 313) (by decide +kernel) (qloop_seg (gBB 1) 2 3111115247 640807731200 321428144079 105 99895 313 S268.down (qloop_seg (gBB 1) 2 3111115247 640807731200 321428144079 123 99772 523 S267.down (qloop_seg (gBB 1) 2 3111115247 640807731200 321428144079 85 99687 769 S266.down T265.down)))

private def H270 : PLift ((gtest 66009357926400 33107098840137 || gBB 2 105 30205002 66009357926400 33107098840137) = true) := ⟨by decide +kernel⟩
private def E271 : PLift (eloop (gBB 2) 3 103 320444870486 6161612800 3120661593 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T272 : PLift (qloop (gBB 1) 2 99732 805 2939861197 677777408000 340152113637 = true) := ⟨by decide +kernel⟩
private def S273 : PLift (segQ (gBB 1) 2 2939861197 677777408000 340152113637 174 457 = true) := ⟨by decide +kernel⟩
private def S274 : PLift (segQ (gBB 1) 2 2939861197 677777408000 340152113637 94 269 = true) := ⟨by decide +kernel⟩
private lemma O275 : gBB 2 111 2939861197 677777408000 340152113637 = true :=
  gBB_succ (k := 1) (J := 269) (by decide +kernel) (qloop_seg (gBB 1) 2 2939861197 677777408000 340152113637 94 99906 269 S274.down (qloop_seg (gBB 1) 2 2939861197 677777408000 340152113637 174 99732 457 S273.down T272.down))

private def H276 : PLift ((gtest 73883899084800 37076580386433 || gBB 2 111 26971203 73883899084800 37076580386433) = true) := ⟨by decide +kernel⟩
private def E277 : PLift (eloop (gBB 2) 3 109 320444870486 6161612800 3120661593 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T278 : PLift (qloop (gBB 1) 2 99801 599 2523187956 788686438400 396324022311 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 1) 2 2523187956 788686438400 396324022311 80 439 = true) := ⟨by decide +kernel⟩
private def S280 : PLift (segQ (gBB 1) 2 2523187956 788686438400 396324022311 119 201 = true) := ⟨by decide +kernel⟩
private lemma O281 : gBB 2 129 2523187956 788686438400 396324022311 = true :=
  gBB_succ (k := 1) (J := 201) (by decide +kernel) (qloop_seg (gBB 1) 2 2523187956 788686438400 396324022311 119 99881 201 S280.down (qloop_seg (gBB 1) 2 2523187956 788686438400 396324022311 80 99801 439 S279.down T278.down))

private def H282 : PLift ((gtest 100169339289600 50333150833497 || gBB 2 129 19867621 100169339289600 50333150833497) = true) := ⟨by decide +kernel⟩
private def E283 : PLift (eloop (gBB 2) 3 127 320444870486 6161612800 3120661593 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T284 : PLift (qloop (gBB 2) 3 99895 309 320444870486 6161612800 3120661593 = true) := ⟨by decide +kernel⟩
private def S285 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 55 199 = true) := ⟨by decide +kernel⟩
private def S286 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 18 163 = true) := ⟨by decide +kernel⟩
private def S287 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 3 157 = true) := ⟨by decide +kernel⟩
private def S288 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 14 129 = true) := ⟨by decide +kernel⟩
private def S289 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 8 111 = true) := ⟨by decide +kernel⟩
private def S290 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 2 105 = true) := ⟨by decide +kernel⟩
private def S291 : PLift (segQ (gBB 2) 3 320444870486 6161612800 3120661593 2 99 = true) := ⟨by decide +kernel⟩
private lemma O292 : gBB 3 99 320444870486 6161612800 3120661593 = true :=
  gBB_succ (k := 2) (J := 99) (by decide +kernel) (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 2 99998 99 S291.down (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 1 99997 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 640807731200 321428144079) O269) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (n := 98) (pw := 10609) (s := 10713) H270.down E271.down))) (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 2 99995 105 S290.down (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 1 99994 109 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (q := 109) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 677777408000 340152113637) O275) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (n := 98) (pw := 11881) (s := 11991) H276.down E277.down))) (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 8 99986 111 S289.down (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 1 99985 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 788686438400 396324022311) O281) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 320444870486) (num := 6161612800) (den := 3120661593) (n := 98) (pw := 16129) (s := 16257) H282.down E283.down))) (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 14 99971 129 S288.down (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 3 99968 157 S287.down (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 18 99950 163 S286.down (qloop_seg (gBB 2) 3 320444870486 6161612800 3120661593 55 99895 199 S285.down T284.down))))))))))

private def H293 : PLift ((gtest 597739315200 302704174521 || gBB 3 99 3303555365 597739315200 302704174521) = true) := ⟨by decide +kernel⟩
private def E294 : PLift (eloop (gBB 3) 4 97 31083152437156 62873600 32171769 98 912673 922180 = true) := ⟨by decide +kernel⟩
private def T295 : PLift (qloop (gBB 1) 2 99769 695 2768607146 719273984000 361192450563 = true) := ⟨by decide +kernel⟩
private def S296 : PLift (segQ (gBB 1) 2 2768607146 719273984000 361192450563 116 463 = true) := ⟨by decide +kernel⟩
private def S297 : PLift (segQ (gBB 1) 2 2768607146 719273984000 361192450563 66 331 = true) := ⟨by decide +kernel⟩
private def S298 : PLift (segQ (gBB 1) 2 2768607146 719273984000 361192450563 49 233 = true) := ⟨by decide +kernel⟩
private lemma O299 : gBB 2 111 2768607146 719273984000 361192450563 = true :=
  gBB_succ (k := 1) (J := 233) (by decide +kernel) (qloop_seg (gBB 1) 2 2768607146 719273984000 361192450563 49 99951 233 S298.down (qloop_seg (gBB 1) 2 2768607146 719273984000 361192450563 66 99885 331 S297.down (qloop_seg (gBB 1) 2 2768607146 719273984000 361192450563 116 99769 463 S296.down T295.down)))

private def H300 : PLift ((gtest 78407403110400 39369977111367 || gBB 2 111 25400065 78407403110400 39369977111367) = true) := ⟨by decide +kernel⟩
private def E301 : PLift (eloop (gBB 2) 3 109 301778179001 6538854400 3313692207 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T302 : PLift (qloop (gBB 1) 2 99822 535 2376206133 836973363200 420838910289 = true) := ⟨by decide +kernel⟩
private def S303 : PLift (segQ (gBB 1) 2 2376206133 836973363200 420838910289 129 277 = true) := ⟨by decide +kernel⟩
private def S304 : PLift (segQ (gBB 1) 2 2376206133 836973363200 420838910289 49 179 = true) := ⟨by decide +kernel⟩
private lemma O305 : gBB 2 129 2376206133 836973363200 420838910289 = true :=
  gBB_succ (k := 1) (J := 179) (by decide +kernel) (qloop_seg (gBB 1) 2 2376206133 836973363200 420838910289 49 99951 179 S304.down (qloop_seg (gBB 1) 2 2376206133 836973363200 420838910289 129 99822 277 S303.down T302.down))

private def H306 : PLift ((gtest 106302155980800 53446541606703 || gBB 2 129 18710284 106302155980800 53446541606703) = true) := ⟨by decide +kernel⟩
private def E307 : PLift (eloop (gBB 2) 3 127 301778179001 6538854400 3313692207 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T308 : PLift (qloop (gBB 2) 3 99905 295 301778179001 6538854400 3313692207 = true) := ⟨by decide +kernel⟩
private def S309 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 28 239 = true) := ⟨by decide +kernel⟩
private def S310 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 23 193 = true) := ⟨by decide +kernel⟩
private def S311 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 10 173 = true) := ⟨by decide +kernel⟩
private def S312 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 5 163 = true) := ⟨by decide +kernel⟩
private def S313 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 3 157 = true) := ⟨by decide +kernel⟩
private def S314 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 4 149 = true) := ⟨by decide +kernel⟩
private def S315 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 5 139 = true) := ⟨by decide +kernel⟩
private def S316 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 1 137 = true) := ⟨by decide +kernel⟩
private def S317 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 4 129 = true) := ⟨by decide +kernel⟩
private def S318 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 8 111 = true) := ⟨by decide +kernel⟩
private def S319 : PLift (segQ (gBB 2) 3 301778179001 6538854400 3313692207 2 105 = true) := ⟨by decide +kernel⟩
private lemma O320 : gBB 3 105 301778179001 6538854400 3313692207 = true :=
  gBB_succ (k := 2) (J := 105) (by decide +kernel) (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 2 99998 105 S319.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 1 99997 109 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 301778179001) (num := 6538854400) (den := 3313692207) (q := 109) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 301778179001) (num := 6538854400) (den := 3313692207) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 719273984000 361192450563) O299) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 301778179001) (num := 6538854400) (den := 3313692207) (n := 98) (pw := 11881) (s := 11991) H300.down E301.down))) (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 8 99989 111 S318.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 1 99988 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 301778179001) (num := 6538854400) (den := 3313692207) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 301778179001) (num := 6538854400) (den := 3313692207) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 836973363200 420838910289) O305) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 301778179001) (num := 6538854400) (den := 3313692207) (n := 98) (pw := 16129) (s := 16257) H306.down E307.down))) (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 4 99984 129 S317.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 1 99983 137 S316.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 5 99978 139 S315.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 4 99974 149 S314.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 3 99971 157 S313.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 5 99966 163 S312.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 10 99956 173 S311.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 23 99933 193 S310.down (qloop_seg (gBB 2) 3 301778179001 6538854400 3313692207 28 99905 239 S309.down T308.down)))))))))))))

private def H321 : PLift ((gtest 673564876800 341310297321 || gBB 3 105 2929885233 673564876800 341310297321) = true) := ⟨by decide +kernel⟩
private def E322 : PLift (eloop (gBB 3) 4 103 31083152437156 62873600 32171769 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T323 : PLift (qloop (gBB 1) 2 99837 489 2245405796 885260288000 445353798267 = true) := ⟨by decide +kernel⟩
private def S324 : PLift (segQ (gBB 1) 2 2245405796 885260288000 445353798267 106 277 = true) := ⟨by decide +kernel⟩
private def S325 : PLift (segQ (gBB 1) 2 2245405796 885260288000 445353798267 57 163 = true) := ⟨by decide +kernel⟩
private lemma O326 : gBB 2 129 2245405796 885260288000 445353798267 = true :=
  gBB_succ (k := 1) (J := 163) (by decide +kernel) (qloop_seg (gBB 1) 2 2245405796 885260288000 445353798267 57 99943 163 S325.down (qloop_seg (gBB 1) 2 2245405796 885260288000 445353798267 106 99837 277 S324.down T323.down))

private def H327 : PLift ((gtest 112434972672000 56559932379909 || gBB 2 129 17680360 112434972672000 56559932379909) = true) := ⟨by decide +kernel⟩
private def E328 : PLift (eloop (gBB 2) 3 127 285166536120 6916096000 3506722821 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T329 : PLift (qloop (gBB 2) 3 99913 285 285166536120 6916096000 3506722821 = true) := ⟨by decide +kernel⟩
private def S330 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 37 211 = true) := ⟨by decide +kernel⟩
private def S331 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 15 181 = true) := ⟨by decide +kernel⟩
private def S332 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 9 163 = true) := ⟨by decide +kernel⟩
private def S333 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 3 157 = true) := ⟨by decide +kernel⟩
private def S334 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 4 149 = true) := ⟨by decide +kernel⟩
private def S335 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 5 139 = true) := ⟨by decide +kernel⟩
private def S336 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 1 137 = true) := ⟨by decide +kernel⟩
private def S337 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 4 129 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 2) 3 285166536120 6916096000 3506722821 8 111 = true) := ⟨by decide +kernel⟩
private lemma O339 : gBB 3 111 285166536120 6916096000 3506722821 = true :=
  gBB_succ (k := 2) (J := 111) (by decide +kernel) (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 8 99992 111 S338.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 1 99991 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 285166536120) (num := 6916096000) (den := 3506722821) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 285166536120) (num := 6916096000) (den := 3506722821) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 885260288000 445353798267) O326) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 285166536120) (num := 6916096000) (den := 3506722821) (n := 98) (pw := 16129) (s := 16257) H327.down E328.down))) (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 4 99987 129 S337.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 1 99986 137 S336.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 5 99981 139 S335.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 4 99977 149 S334.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 3 99974 157 S333.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 9 99965 163 S332.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 15 99950 181 S331.down (qloop_seg (gBB 2) 3 285166536120 6916096000 3506722821 37 99913 211 S330.down T329.down))))))))))

private def H340 : PLift ((gtest 753917337600 382232787489 || gBB 3 111 2616206753 753917337600 382232787489) = true) := ⟨by decide +kernel⟩
private def E341 : PLift (eloop (gBB 3) 4 109 31083152437156 62873600 32171769 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T342 : PLift (qloop (gBB 2) 3 99934 261 244749231788 8047820800 4085814663 = true) := ⟨by decide +kernel⟩
private def S343 : PLift (segQ (gBB 2) 3 244749231788 8047820800 4085814663 40 181 = true) := ⟨by decide +kernel⟩
private def S344 : PLift (segQ (gBB 2) 3 244749231788 8047820800 4085814663 12 157 = true) := ⟨by decide +kernel⟩
private def S345 : PLift (segQ (gBB 2) 3 244749231788 8047820800 4085814663 9 139 = true) := ⟨by decide +kernel⟩
private def S346 : PLift (segQ (gBB 2) 3 244749231788 8047820800 4085814663 5 129 = true) := ⟨by decide +kernel⟩
private lemma O347 : gBB 3 129 244749231788 8047820800 4085814663 = true :=
  gBB_succ (k := 2) (J := 129) (by decide +kernel) (qloop_seg (gBB 2) 3 244749231788 8047820800 4085814663 5 99995 129 S346.down (qloop_seg (gBB 2) 3 244749231788 8047820800 4085814663 9 99986 139 S345.down (qloop_seg (gBB 2) 3 244749231788 8047820800 4085814663 12 99974 157 S344.down (qloop_seg (gBB 2) 3 244749231788 8047820800 4085814663 40 99934 181 S343.down T342.down))))

private def H348 : PLift ((gtest 1022136115200 518898462201 || gBB 3 129 1927159305 1022136115200 518898462201) = true) := ⟨by decide +kernel⟩
private def E349 : PLift (eloop (gBB 3) 4 127 31083152437156 62873600 32171769 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T350 : PLift (qloop (gBB 3) 4 99915 213 31083152437156 62873600 32171769 = true) := ⟨by decide +kernel⟩
private def S351 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 28 157 = true) := ⟨by decide +kernel⟩
private def S352 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 9 139 = true) := ⟨by decide +kernel⟩
private def S353 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 1 137 = true) := ⟨by decide +kernel⟩
private def S354 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 4 129 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 8 111 = true) := ⟨by decide +kernel⟩
private def S356 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 2 105 = true) := ⟨by decide +kernel⟩
private def S357 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 2 99 = true) := ⟨by decide +kernel⟩
private def S358 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 8 81 = true) := ⟨by decide +kernel⟩
private def S359 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 2 75 = true) := ⟨by decide +kernel⟩
private def S360 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 6 61 = true) := ⟨by decide +kernel⟩
private def S361 : PLift (segQ (gBB 3) 4 31083152437156 62873600 32171769 8 43 = true) := ⟨by decide +kernel⟩
private lemma O362 : gBB 4 33 31083152437156 62873600 32171769 = true :=
  gBB_succ (k := 3) (J := 43) (by decide +kernel) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 8 99992 43 S361.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99991 59 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 59) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 3772416000 1898134371) O52) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 3481) (s := 3541) H53.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 97) (pw := 205379) (s := 208920) H54.down E55.down)))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 6 99985 61 S360.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99984 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 4652646400 2348539137) O173) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 5329) (s := 5403) H174.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 97) (pw := 389017) (s := 394420) H175.down E176.down)))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 2 99982 75 S359.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99981 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 5029888000 2541569751) O261) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 6241) (s := 6321) H262.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 97) (pw := 493039) (s := 499360) H263.down E264.down)))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 8 99973 81 S358.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99972 97 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 97) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 97) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 97) (s := 98) (rec_ok (a := gtest 6161612800 3120661593) O292) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 97) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 9409) (s := 9507) H293.down E294.down))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 2 99970 99 S357.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99969 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 6538854400 3313692207) O320) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 10609) (s := 10713) H321.down E322.down))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 2 99967 105 S356.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99966 109 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 109) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 109) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 6916096000 3506722821) O339) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 109) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 11881) (s := 11991) H340.down E341.down))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 8 99958 111 S355.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99957 127 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 31083152437156) (num := 62873600) (den := 32171769) (q := 127) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 8047820800 4085814663) O347) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 31083152437156) (num := 62873600) (den := 32171769) (n := 98) (pw := 16129) (s := 16257) H348.down E349.down))) (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 4 99953 129 S354.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 1 99952 137 S353.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 9 99943 139 S352.down (qloop_seg (gBB 3) 4 31083152437156 62873600 32171769 28 99915 157 S351.down T350.down))))))))))))))))))

private def T363 : PLift (qloop (gBB 3) 4 99911 223 1002682336682 1951046400 997324839 = true) := ⟨by decide +kernel⟩
private def S364 : PLift (segQ (gBB 3) 4 1002682336682 1951046400 997324839 30 163 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 3) 4 1002682336682 1951046400 997324839 18 127 = true) := ⟨by decide +kernel⟩
private def S366 : PLift (segQ (gBB 3) 4 1002682336682 1951046400 997324839 9 109 = true) := ⟨by decide +kernel⟩
private def S367 : PLift (segQ (gBB 3) 4 1002682336682 1951046400 997324839 32 45 = true) := ⟨by decide +kernel⟩
private lemma O368 : gBB 4 33 1002682336682 1951046400 997324839 = true :=
  gBB_succ (k := 3) (J := 45) (by decide +kernel) (qloop_seg (gBB 3) 4 1002682336682 1951046400 997324839 32 99968 45 S367.down (qloop_seg (gBB 3) 4 1002682336682 1951046400 997324839 9 99959 109 S366.down (qloop_seg (gBB 3) 4 1002682336682 1951046400 997324839 18 99941 127 S365.down (qloop_seg (gBB 3) 4 1002682336682 1951046400 997324839 30 99911 163 S364.down T363.down))))

private def C369 : PLift (caseOK 3 1 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def C370 : PLift (caseOK 3 1 2 1 31 4 = true) := ⟨by decide +kernel⟩
private def C371 : PLift (caseOK 3 1 2 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH372 : qsR 3 1 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O362)
    · exact (caseOK_of (q := 31) (e := 2) O368)
    · exact C369.down
    · exact C370.down
    · exact C371.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 3 1 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS373 : PLift (qsR 3 1 2 1 33 36 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 38 (qs_split 29 1 37 QS2.down (qs_split 31 1 36 QH372 QS373.down)) (by decide +kernel))⟩

private def QS375 : PLift (qsR 3 1 2 2 29 1 = true) := ⟨by decide +kernel⟩
private def T376 : PLift (qloop (gBB 3) 4 99904 241 1635955391429 1197742080 611263611 = true) := ⟨by decide +kernel⟩
private def S377 : PLift (segQ (gBB 3) 4 1635955391429 1197742080 611263611 42 157 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 3) 4 1635955391429 1197742080 611263611 24 109 = true) := ⟨by decide +kernel⟩
private def S379 : PLift (segQ (gBB 3) 4 1635955391429 1197742080 611263611 3 103 = true) := ⟨by decide +kernel⟩
private def S380 : PLift (segQ (gBB 3) 4 1635955391429 1197742080 611263611 27 49 = true) := ⟨by decide +kernel⟩
private lemma O381 : gBB 4 33 1635955391429 1197742080 611263611 = true :=
  gBB_succ (k := 3) (J := 49) (by decide +kernel) (qloop_seg (gBB 3) 4 1635955391429 1197742080 611263611 27 99973 49 S380.down (qloop_seg (gBB 3) 4 1635955391429 1197742080 611263611 3 99970 103 S379.down (qloop_seg (gBB 3) 4 1635955391429 1197742080 611263611 24 99946 109 S378.down (qloop_seg (gBB 3) 4 1635955391429 1197742080 611263611 42 99904 157 S377.down T376.down))))

private def C382 : PLift (caseOK 3 1 2 2 31 2 = true) := ⟨by decide +kernel⟩
private def C383 : PLift (caseOK 3 1 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C384 : PLift (caseOK 3 1 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C385 : PLift (caseOK 3 1 2 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH386 : qsR 3 1 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O381)
    · exact C382.down
    · exact C383.down
    · exact C384.down
    · exact C385.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 3 1 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS387 : PLift (qsR 3 1 2 2 33 39 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cutA 41 (qs_split 29 1 40 QS375.down (qs_split 31 1 39 QH386 QS387.down)) (by decide +kernel))⟩

private def X8 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 3 1 2 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 3 1 2 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 3 1 3 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 3 1 4 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 3 1 5 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 3 1 6 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 3 2 1 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cutA 65 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 3 2 2 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 3 2 3 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 3 2 3 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 2 4 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 3 2 5 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 3 2 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 3 3 1 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 3 3 1 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 3 3 2 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 3 3 2 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 3 3 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 3 3 3 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 3 3 3 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 3 3 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 3 3 4 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 3 3 4 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 3 3 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cutA 64 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 3 4 1 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 3 4 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 3 4 2 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 3 4 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 3 4 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 3 4 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 3 4 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 3 5 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 3 5 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 3 5 2 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 3 5 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 3 5 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 3 6 1 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 3 6 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 3 6 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 3 6 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 3 6 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 3 6 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 3 7 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 3 7 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 3 7 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 3 8 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 3 9 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 4 1 1 5 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 4 1 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS389 : PLift (qsR 4 1 2 1 29 1 = true) := ⟨by decide +kernel⟩
private def T390 : PLift (qloop (gBB 2) 3 99805 535 81583077262 24344657920 12257443989 = true) := ⟨by decide +kernel⟩
private def S391 : PLift (segQ (gBB 2) 3 81583077262 24344657920 12257443989 57 421 = true) := ⟨by decide +kernel⟩
private def S392 : PLift (segQ (gBB 2) 3 81583077262 24344657920 12257443989 16 389 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 2) 3 81583077262 24344657920 12257443989 18 353 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 2) 3 81583077262 24344657920 12257443989 8 337 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 2) 3 81583077262 24344657920 12257443989 13 311 = true) := ⟨by decide +kernel⟩
private def S396 : PLift (segQ (gBB 2) 3 81583077262 24344657920 12257443989 83 145 = true) := ⟨by decide +kernel⟩
private lemma O397 : gBB 3 129 81583077262 24344657920 12257443989 = true :=
  gBB_succ (k := 2) (J := 145) (by decide +kernel) (qloop_seg (gBB 2) 3 81583077262 24344657920 12257443989 83 99917 145 S396.down (qloop_seg (gBB 2) 3 81583077262 24344657920 12257443989 13 99904 311 S395.down (qloop_seg (gBB 2) 3 81583077262 24344657920 12257443989 8 99896 337 S394.down (qloop_seg (gBB 2) 3 81583077262 24344657920 12257443989 18 99878 353 S393.down (qloop_seg (gBB 2) 3 81583077262 24344657920 12257443989 16 99862 389 S392.down (qloop_seg (gBB 2) 3 81583077262 24344657920 12257443989 57 99805 421 S391.down T390.down))))))

private def H398 : PLift ((gtest 3091961748480 1556695386603 || gBB 3 129 642386435 3091961748480 1556695386603) = true) := ⟨by decide +kernel⟩
private def E399 : PLift (eloop (gBB 3) 4 127 10361050812385 190192640 96515307 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T400 : PLift (qloop (gBB 2) 3 99804 531 79091990934 25105428480 12643505217 = true) := ⟨by decide +kernel⟩
private def S401 : PLift (segQ (gBB 2) 3 79091990934 25105428480 12643505217 61 409 = true) := ⟨by decide +kernel⟩
private def S402 : PLift (segQ (gBB 2) 3 79091990934 25105428480 12643505217 39 331 = true) := ⟨by decide +kernel⟩
private def S403 : PLift (segQ (gBB 2) 3 79091990934 25105428480 12643505217 96 139 = true) := ⟨by decide +kernel⟩
private lemma O404 : gBB 3 133 79091990934 25105428480 12643505217 = true :=
  gBB_succ (k := 2) (J := 139) (by decide +kernel) (qloop_seg (gBB 2) 3 79091990934 25105428480 12643505217 96 99904 139 S403.down (qloop_seg (gBB 2) 3 79091990934 25105428480 12643505217 39 99865 331 S402.down (qloop_seg (gBB 2) 3 79091990934 25105428480 12643505217 61 99804 409 S401.down T400.down)))

private def H405 : PLift ((gtest 3289001323520 1656299183427 || gBB 3 133 603755655 3289001323520 1656299183427) = true) := ⟨by decide +kernel⟩
private def E406 : PLift (eloop (gBB 3) 4 131 10361050812385 190192640 96515307 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T407 : PLift (qloop (gBB 2) 3 99807 525 75628108119 26246584320 13222597059 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 2) 3 75628108119 26246584320 13222597059 79 367 = true) := ⟨by decide +kernel⟩
private def S409 : PLift (segQ (gBB 2) 3 75628108119 26246584320 13222597059 27 313 = true) := ⟨by decide +kernel⟩
private def S410 : PLift (segQ (gBB 2) 3 75628108119 26246584320 13222597059 87 139 = true) := ⟨by decide +kernel⟩
private lemma O411 : gBB 3 139 75628108119 26246584320 13222597059 = true :=
  gBB_succ (k := 2) (J := 139) (by decide +kernel) (qloop_seg (gBB 2) 3 75628108119 26246584320 13222597059 87 99913 139 S410.down (qloop_seg (gBB 2) 3 75628108119 26246584320 13222597059 27 99886 313 S409.down (qloop_seg (gBB 2) 3 75628108119 26246584320 13222597059 79 99807 367 S408.down T407.down)))

private def H412 : PLift ((gtest 3595972244480 1811495797083 || gBB 3 139 552029986 3595972244480 1811495797083) = true) := ⟨by decide +kernel⟩
private def E413 : PLift (eloop (gBB 3) 4 137 10361050812385 190192640 96515307 98 2571353 2590260 = true) := ⟨by decide +kernel⟩
private def T414 : PLift (qloop (gBB 2) 3 99810 521 74539933902 26626969600 13415627673 = true) := ⟨by decide +kernel⟩
private def S415 : PLift (segQ (gBB 2) 3 74539933902 26626969600 13415627673 62 397 = true) := ⟨by decide +kernel⟩
private def S416 : PLift (segQ (gBB 2) 3 74539933902 26626969600 13415627673 30 337 = true) := ⟨by decide +kernel⟩
private def S417 : PLift (segQ (gBB 2) 3 74539933902 26626969600 13415627673 12 313 = true) := ⟨by decide +kernel⟩
private def S418 : PLift (segQ (gBB 2) 3 74539933902 26626969600 13415627673 86 141 = true) := ⟨by decide +kernel⟩
private lemma O419 : gBB 3 141 74539933902 26626969600 13415627673 = true :=
  gBB_succ (k := 2) (J := 141) (by decide +kernel) (qloop_seg (gBB 2) 3 74539933902 26626969600 13415627673 86 99914 141 S418.down (qloop_seg (gBB 2) 3 74539933902 26626969600 13415627673 12 99902 313 S417.down (qloop_seg (gBB 2) 3 74539933902 26626969600 13415627673 30 99872 337 S416.down (qloop_seg (gBB 2) 3 74539933902 26626969600 13415627673 62 99810 397 S415.down T414.down))))

private def H420 : PLift ((gtest 3701338967040 1864772246547 || gBB 3 141 536258517 3701338967040 1864772246547) = true) := ⟨by decide +kernel⟩
private def E421 : PLift (eloop (gBB 3) 4 139 10361050812385 190192640 96515307 98 2685619 2705080 = true) := ⟨by decide +kernel⟩
private def T422 : PLift (qloop (gBB 2) 3 99830 491 69537253774 28528896000 14380780743 = true) := ⟨by decide +kernel⟩
private def S423 : PLift (segQ (gBB 2) 3 69537253774 28528896000 14380780743 77 337 = true) := ⟨by decide +kernel⟩
private def S424 : PLift (segQ (gBB 2) 3 69537253774 28528896000 14380780743 12 313 = true) := ⟨by decide +kernel⟩
private def S425 : PLift (segQ (gBB 2) 3 69537253774 28528896000 14380780743 18 277 = true) := ⟨by decide +kernel⟩
private def S426 : PLift (segQ (gBB 2) 3 69537253774 28528896000 14380780743 63 151 = true) := ⟨by decide +kernel⟩
private lemma O427 : gBB 3 151 69537253774 28528896000 14380780743 = true :=
  gBB_succ (k := 2) (J := 151) (by decide +kernel) (qloop_seg (gBB 2) 3 69537253774 28528896000 14380780743 63 99937 151 S426.down (qloop_seg (gBB 2) 3 69537253774 28528896000 14380780743 18 99919 277 S425.down (qloop_seg (gBB 2) 3 69537253774 28528896000 14380780743 12 99907 313 S424.down (qloop_seg (gBB 2) 3 69537253774 28528896000 14380780743 77 99830 337 S423.down T422.down))))

private def E428 : PLift (eloop (gBB 3) 4 149 10361050812385 190192640 96515307 99 22201 22351 = true) := ⟨by decide +kernel⟩
private def T429 : PLift (qloop (gBB 2) 3 99844 471 65993954219 30050437120 15152903199 = true) := ⟨by decide +kernel⟩
private def S430 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 59 353 = true) := ⟨by decide +kernel⟩
private def S431 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 8 337 = true) := ⟨by decide +kernel⟩
private def S432 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 3 331 = true) := ⟨by decide +kernel⟩
private def S433 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 10 311 = true) := ⟨by decide +kernel⟩
private def S434 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 14 283 = true) := ⟨by decide +kernel⟩
private def S435 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 1 281 = true) := ⟨by decide +kernel⟩
private def S436 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 2 277 = true) := ⟨by decide +kernel⟩
private def S437 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 10 257 = true) := ⟨by decide +kernel⟩
private def S438 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 8 241 = true) := ⟨by decide +kernel⟩
private def S439 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 1 239 = true) := ⟨by decide +kernel⟩
private def S440 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 5 229 = true) := ⟨by decide +kernel⟩
private def S441 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 9 211 = true) := ⟨by decide +kernel⟩
private def S442 : PLift (segQ (gBB 2) 3 65993954219 30050437120 15152903199 26 159 = true) := ⟨by decide +kernel⟩
private lemma O443 : gBB 3 159 65993954219 30050437120 15152903199 = true :=
  gBB_succ (k := 2) (J := 159) (by decide +kernel) (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 26 99974 159 S442.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 9 99965 211 S441.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 5 99960 229 S440.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 1 99959 239 S439.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 8 99951 241 S438.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 10 99941 257 S437.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 2 99939 277 S436.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 1 99938 281 S435.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 14 99924 283 S434.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 10 99914 311 S433.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 3 99911 331 S432.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 8 99903 337 S431.down (qloop_seg (gBB 2) 3 65993954219 30050437120 15152903199 59 99844 353 S430.down T429.down)))))))))))))

private def E444 : PLift (eloop (gBB 3) 4 157 10361050812385 190192640 96515307 99 24649 24807 = true) := ⟨by decide +kernel⟩
private def T445 : PLift (qloop (gBB 2) 3 99853 459 63564728910 31191592960 15731995041 = true) := ⟨by decide +kernel⟩
private def S446 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 38 383 = true) := ⟨by decide +kernel⟩
private def S447 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 23 337 = true) := ⟨by decide +kernel⟩
private def S448 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 10 317 = true) := ⟨by decide +kernel⟩
private def S449 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 3 311 = true) := ⟨by decide +kernel⟩
private def S450 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 14 283 = true) := ⟨by decide +kernel⟩
private def S451 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 1 281 = true) := ⟨by decide +kernel⟩
private def S452 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 2 277 = true) := ⟨by decide +kernel⟩
private def S453 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 7 263 = true) := ⟨by decide +kernel⟩
private def S454 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 3 257 = true) := ⟨by decide +kernel⟩
private def S455 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 8 241 = true) := ⟨by decide +kernel⟩
private def S456 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 1 239 = true) := ⟨by decide +kernel⟩
private def S457 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 5 229 = true) := ⟨by decide +kernel⟩
private def S458 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 3 223 = true) := ⟨by decide +kernel⟩
private def S459 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 12 199 = true) := ⟨by decide +kernel⟩
private def S460 : PLift (segQ (gBB 2) 3 63564728910 31191592960 15731995041 17 165 = true) := ⟨by decide +kernel⟩
private lemma O461 : gBB 3 165 63564728910 31191592960 15731995041 = true :=
  gBB_succ (k := 2) (J := 165) (by decide +kernel) (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 17 99983 165 S460.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 12 99971 199 S459.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 3 99968 223 S458.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 5 99963 229 S457.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 1 99962 239 S456.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 8 99954 241 S455.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 3 99951 257 S454.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 7 99944 263 S453.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 2 99942 277 S452.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 1 99941 281 S451.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 14 99927 283 S450.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 3 99924 311 S449.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 10 99914 317 S448.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 23 99891 337 S447.down (qloop_seg (gBB 2) 3 63564728910 31191592960 15731995041 38 99853 383 S446.down T445.down)))))))))))))))

private def E462 : PLift (eloop (gBB 3) 4 163 10361050812385 190192640 96515307 99 26569 26733 = true) := ⟨by decide +kernel⟩
private def T463 : PLift (qloop (gBB 2) 3 99867 441 59890467123 33093519360 16697148111 = true) := ⟨by decide +kernel⟩
private def S464 : PLift (segQ (gBB 2) 3 59890467123 33093519360 16697148111 79 283 = true) := ⟨by decide +kernel⟩
private def S465 : PLift (segQ (gBB 2) 3 59890467123 33093519360 16697148111 21 241 = true) := ⟨by decide +kernel⟩
private def S466 : PLift (segQ (gBB 2) 3 59890467123 33093519360 16697148111 15 211 = true) := ⟨by decide +kernel⟩
private def S467 : PLift (segQ (gBB 2) 3 59890467123 33093519360 16697148111 18 175 = true) := ⟨by decide +kernel⟩
private lemma O468 : gBB 3 175 59890467123 33093519360 16697148111 = true :=
  gBB_succ (k := 2) (J := 175) (by decide +kernel) (qloop_seg (gBB 2) 3 59890467123 33093519360 16697148111 18 99982 175 S467.down (qloop_seg (gBB 2) 3 59890467123 33093519360 16697148111 15 99967 211 S466.down (qloop_seg (gBB 2) 3 59890467123 33093519360 16697148111 21 99946 241 S465.down (qloop_seg (gBB 2) 3 59890467123 33093519360 16697148111 79 99867 283 S464.down T463.down))))

private def E469 : PLift (eloop (gBB 3) 4 173 10361050812385 190192640 96515307 99 29929 30103 = true) := ⟨by decide +kernel⟩
private def T470 : PLift (qloop (gBB 2) 3 99877 429 57243374654 34615060480 17469270567 = true) := ⟨by decide +kernel⟩
private def S471 : PLift (segQ (gBB 2) 3 57243374654 34615060480 17469270567 73 283 = true) := ⟨by decide +kernel⟩
private def S472 : PLift (segQ (gBB 2) 3 57243374654 34615060480 17469270567 21 241 = true) := ⟨by decide +kernel⟩
private def S473 : PLift (segQ (gBB 2) 3 57243374654 34615060480 17469270567 6 229 = true) := ⟨by decide +kernel⟩
private def S474 : PLift (segQ (gBB 2) 3 57243374654 34615060480 17469270567 3 223 = true) := ⟨by decide +kernel⟩
private def S475 : PLift (segQ (gBB 2) 3 57243374654 34615060480 17469270567 6 211 = true) := ⟨by decide +kernel⟩
private def S476 : PLift (segQ (gBB 2) 3 57243374654 34615060480 17469270567 14 183 = true) := ⟨by decide +kernel⟩
private lemma O477 : gBB 3 183 57243374654 34615060480 17469270567 = true :=
  gBB_succ (k := 2) (J := 183) (by decide +kernel) (qloop_seg (gBB 2) 3 57243374654 34615060480 17469270567 14 99986 183 S476.down (qloop_seg (gBB 2) 3 57243374654 34615060480 17469270567 6 99980 211 S475.down (qloop_seg (gBB 2) 3 57243374654 34615060480 17469270567 3 99977 223 S474.down (qloop_seg (gBB 2) 3 57243374654 34615060480 17469270567 6 99971 229 S473.down (qloop_seg (gBB 2) 3 57243374654 34615060480 17469270567 21 99950 241 S472.down (qloop_seg (gBB 2) 3 57243374654 34615060480 17469270567 73 99877 283 S471.down T470.down))))))

private def E478 : PLift (eloop (gBB 3) 4 181 10361050812385 190192640 96515307 99 32761 32943 = true) := ⟨by decide +kernel⟩
private def T479 : PLift (qloop (gBB 2) 3 99889 415 54246339331 36516986880 18434423637 = true) := ⟨by decide +kernel⟩
private def S480 : PLift (segQ (gBB 2) 3 54246339331 36516986880 18434423637 51 313 = true) := ⟨by decide +kernel⟩
private def S481 : PLift (segQ (gBB 2) 3 54246339331 36516986880 18434423637 36 241 = true) := ⟨by decide +kernel⟩
private def S482 : PLift (segQ (gBB 2) 3 54246339331 36516986880 18434423637 15 211 = true) := ⟨by decide +kernel⟩
private def S483 : PLift (segQ (gBB 2) 3 54246339331 36516986880 18434423637 9 193 = true) := ⟨by decide +kernel⟩
private lemma O484 : gBB 3 193 54246339331 36516986880 18434423637 = true :=
  gBB_succ (k := 2) (J := 193) (by decide +kernel) (qloop_seg (gBB 2) 3 54246339331 36516986880 18434423637 9 99991 193 S483.down (qloop_seg (gBB 2) 3 54246339331 36516986880 18434423637 15 99976 211 S482.down (qloop_seg (gBB 2) 3 54246339331 36516986880 18434423637 36 99940 241 S481.down (qloop_seg (gBB 2) 3 54246339331 36516986880 18434423637 51 99889 313 S480.down T479.down))))

private def E485 : PLift (eloop (gBB 3) 4 191 10361050812385 190192640 96515307 99 36481 36673 = true) := ⟨by decide +kernel⟩
private def T486 : PLift (qloop (gBB 2) 3 99891 413 53684201100 36897372160 18627454251 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 41 331 = true) := ⟨by decide +kernel⟩
private def S488 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 24 283 = true) := ⟨by decide +kernel⟩
private def S489 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 3 277 = true) := ⟨by decide +kernel⟩
private def S490 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 10 257 = true) := ⟨by decide +kernel⟩
private def S491 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 8 241 = true) := ⟨by decide +kernel⟩
private def S492 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 1 239 = true) := ⟨by decide +kernel⟩
private def S493 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 5 229 = true) := ⟨by decide +kernel⟩
private def S494 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 3 223 = true) := ⟨by decide +kernel⟩
private def S495 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 6 211 = true) := ⟨by decide +kernel⟩
private def S496 : PLift (segQ (gBB 2) 3 53684201100 36897372160 18627454251 8 195 = true) := ⟨by decide +kernel⟩
private lemma O497 : gBB 3 195 53684201100 36897372160 18627454251 = true :=
  gBB_succ (k := 2) (J := 195) (by decide +kernel) (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 8 99992 195 S496.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 6 99986 211 S495.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 3 99983 223 S494.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 5 99978 229 S493.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 1 99977 239 S492.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 8 99969 241 S491.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 10 99959 257 S490.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 3 99956 277 S489.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 24 99932 283 S488.down (qloop_seg (gBB 2) 3 53684201100 36897372160 18627454251 41 99891 331 S487.down T486.down))))))))))

private def E498 : PLift (eloop (gBB 3) 4 193 10361050812385 190192640 96515307 99 37249 37443 = true) := ⟨by decide +kernel⟩
private def T499 : PLift (qloop (gBB 2) 3 99897 407 52065581971 38038528000 19206546093 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 35 337 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 27 283 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 3 277 = true) := ⟨by decide +kernel⟩
private def S503 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 10 257 = true) := ⟨by decide +kernel⟩
private def S504 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 8 241 = true) := ⟨by decide +kernel⟩
private def S505 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 1 239 = true) := ⟨by decide +kernel⟩
private def S506 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 5 229 = true) := ⟨by decide +kernel⟩
private def S507 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 3 223 = true) := ⟨by decide +kernel⟩
private def S508 : PLift (segQ (gBB 2) 3 52065581971 38038528000 19206546093 11 201 = true) := ⟨by decide +kernel⟩
private lemma O509 : gBB 3 201 52065581971 38038528000 19206546093 = true :=
  gBB_succ (k := 2) (J := 201) (by decide +kernel) (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 11 99989 201 S508.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 3 99986 223 S507.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 5 99981 229 S506.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 1 99980 239 S505.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 8 99972 241 S504.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 10 99962 257 S503.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 3 99959 277 S502.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 27 99932 283 S501.down (qloop_seg (gBB 2) 3 52065581971 38038528000 19206546093 35 99897 337 S500.down T499.down)))))))))

private def E510 : PLift (eloop (gBB 3) 4 199 10361050812385 190192640 96515307 99 39601 39801 = true) := ⟨by decide +kernel⟩
private def T511 : PLift (qloop (gBB 2) 3 99909 395 49104506219 40320839680 20364729777 = true) := ⟨by decide +kernel⟩
private def S512 : PLift (segQ (gBB 2) 3 49104506219 40320839680 20364729777 56 283 = true) := ⟨by decide +kernel⟩
private def S513 : PLift (segQ (gBB 2) 3 49104506219 40320839680 20364729777 10 263 = true) := ⟨by decide +kernel⟩
private def S514 : PLift (segQ (gBB 2) 3 49104506219 40320839680 20364729777 11 241 = true) := ⟨by decide +kernel⟩
private def S515 : PLift (segQ (gBB 2) 3 49104506219 40320839680 20364729777 1 239 = true) := ⟨by decide +kernel⟩
private def S516 : PLift (segQ (gBB 2) 3 49104506219 40320839680 20364729777 5 229 = true) := ⟨by decide +kernel⟩
private def S517 : PLift (segQ (gBB 2) 3 49104506219 40320839680 20364729777 8 213 = true) := ⟨by decide +kernel⟩
private lemma O518 : gBB 3 213 49104506219 40320839680 20364729777 = true :=
  gBB_succ (k := 2) (J := 213) (by decide +kernel) (qloop_seg (gBB 2) 3 49104506219 40320839680 20364729777 8 99992 213 S517.down (qloop_seg (gBB 2) 3 49104506219 40320839680 20364729777 5 99987 229 S516.down (qloop_seg (gBB 2) 3 49104506219 40320839680 20364729777 1 99986 239 S515.down (qloop_seg (gBB 2) 3 49104506219 40320839680 20364729777 11 99975 241 S514.down (qloop_seg (gBB 2) 3 49104506219 40320839680 20364729777 10 99965 263 S513.down (qloop_seg (gBB 2) 3 49104506219 40320839680 20364729777 56 99909 283 S512.down T511.down))))))

private def E519 : PLift (eloop (gBB 3) 4 211 10361050812385 190192640 96515307 99 44521 44733 = true) := ⟨by decide +kernel⟩
private def T520 : PLift (qloop (gBB 2) 3 99920 385 46462111266 42603151360 21522913461 = true) := ⟨by decide +kernel⟩
private def S521 : PLift (segQ (gBB 2) 3 46462111266 42603151360 21522913461 51 283 = true) := ⟨by decide +kernel⟩
private def S522 : PLift (segQ (gBB 2) 3 46462111266 42603151360 21522913461 29 225 = true) := ⟨by decide +kernel⟩
private lemma O523 : gBB 3 225 46462111266 42603151360 21522913461 = true :=
  gBB_succ (k := 2) (J := 225) (by decide +kernel) (qloop_seg (gBB 2) 3 46462111266 42603151360 21522913461 29 99971 225 S522.down (qloop_seg (gBB 2) 3 46462111266 42603151360 21522913461 51 99920 283 S521.down T520.down))

private def E524 : PLift (eloop (gBB 3) 4 223 10361050812385 190192640 96515307 99 49729 49953 = true) := ⟨by decide +kernel⟩
private def T525 : PLift (qloop (gBB 2) 3 99925 381 45244763372 43744307200 22102005303 = true) := ⟨by decide +kernel⟩
private def S526 : PLift (segQ (gBB 2) 3 45244763372 43744307200 22102005303 49 283 = true) := ⟨by decide +kernel⟩
private def S527 : PLift (segQ (gBB 2) 3 45244763372 43744307200 22102005303 13 257 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 2) 3 45244763372 43744307200 22102005303 13 231 = true) := ⟨by decide +kernel⟩
private lemma O529 : gBB 3 231 45244763372 43744307200 22102005303 = true :=
  gBB_succ (k := 2) (J := 231) (by decide +kernel) (qloop_seg (gBB 2) 3 45244763372 43744307200 22102005303 13 99987 231 S528.down (qloop_seg (gBB 2) 3 45244763372 43744307200 22102005303 13 99974 257 S527.down (qloop_seg (gBB 2) 3 45244763372 43744307200 22102005303 49 99925 283 S526.down T525.down)))

private def E530 : PLift (eloop (gBB 3) 4 229 10361050812385 190192640 96515307 99 52441 52671 = true) := ⟨by decide +kernel⟩
private def T531 : PLift (qloop (gBB 2) 3 99935 373 42991912084 46026618880 23260188987 = true) := ⟨by decide +kernel⟩
private def S532 : PLift (segQ (gBB 2) 3 42991912084 46026618880 23260188987 30 313 = true) := ⟨by decide +kernel⟩
private def S533 : PLift (segQ (gBB 2) 3 42991912084 46026618880 23260188987 35 243 = true) := ⟨by decide +kernel⟩
private lemma O534 : gBB 3 243 42991912084 46026618880 23260188987 = true :=
  gBB_succ (k := 2) (J := 243) (by decide +kernel) (qloop_seg (gBB 2) 3 42991912084 46026618880 23260188987 35 99965 243 S533.down (qloop_seg (gBB 2) 3 42991912084 46026618880 23260188987 30 99935 313 S532.down T531.down))

private def E535 : PLift (eloop (gBB 3) 4 241 10361050812385 190192640 96515307 99 58081 58323 = true) := ⟨by decide +kernel⟩
private def T536 : PLift (qloop (gBB 3) 4 99867 335 10361050812385 190192640 96515307 = true) := ⟨by decide +kernel⟩
private def S537 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 46 243 = true) := ⟨by decide +kernel⟩
private def S538 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 5 231 = true) := ⟨by decide +kernel⟩
private def S539 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 2 225 = true) := ⟨by decide +kernel⟩
private def S540 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 5 213 = true) := ⟨by decide +kernel⟩
private def S541 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 5 201 = true) := ⟨by decide +kernel⟩
private def S542 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 2 195 = true) := ⟨by decide +kernel⟩
private def S543 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 4 183 = true) := ⟨by decide +kernel⟩
private def S544 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 3 175 = true) := ⟨by decide +kernel⟩
private def S545 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 4 165 = true) := ⟨by decide +kernel⟩
private def S546 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 2 159 = true) := ⟨by decide +kernel⟩
private def S547 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 3 151 = true) := ⟨by decide +kernel⟩
private def S548 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 4 141 = true) := ⟨by decide +kernel⟩
private def S549 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 2 133 = true) := ⟨by decide +kernel⟩
private def S550 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 1 129 = true) := ⟨by decide +kernel⟩
private def S551 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 9 109 = true) := ⟨by decide +kernel⟩
private def S552 : PLift (segQ (gBB 3) 4 10361050812385 190192640 96515307 20 69 = true) := ⟨by decide +kernel⟩
private lemma O553 : gBB 4 33 10361050812385 190192640 96515307 = true :=
  gBB_succ (k := 3) (J := 69) (by decide +kernel) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 20 99980 69 S552.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 9 99971 109 S551.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99970 127 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 127) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 24344657920 12257443989) O397) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 98) (pw := 16129) (s := 16257) H398.down E399.down))) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99969 129 S550.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99968 131 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 131) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 131) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 131) (s := 132) (rec_ok (a := gtest 25105428480 12643505217) O404) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 131) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 98) (pw := 17161) (s := 17293) H405.down E406.down))) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 2 99966 133 S549.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99965 137 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 137) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 137) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 137) (s := 138) (rec_ok (a := gtest 26246584320 13222597059) O411) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 137) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 98) (pw := 18769) (s := 18907) H412.down E413.down))) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99964 139 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 139) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 139) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 139) (s := 140) (rec_ok (a := gtest 26626969600 13415627673) O419) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 139) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 98) (pw := 19321) (s := 19461) H420.down E421.down))) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 4 99960 141 S548.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99959 149 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 149) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 149) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 149) (s := 150) (rec_ok (a := gtest 28528896000 14380780743) O427) E428.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 3 99956 151 S547.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99955 157 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 157) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 157) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 30050437120 15152903199) O443) E444.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 2 99953 159 S546.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99952 163 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 163) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 163) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 31191592960 15731995041) O461) E462.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 4 99948 165 S545.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99947 173 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 173) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 173) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 173) (s := 174) (rec_ok (a := gtest 33093519360 16697148111) O468) E469.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 3 99944 175 S544.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99943 181 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 181) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 181) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 34615060480 17469270567) O477) E478.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 4 99939 183 S543.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99938 191 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 191) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 191) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 191) (s := 192) (rec_ok (a := gtest 36516986880 18434423637) O484) E485.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99937 193 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 193) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 193) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 36897372160 18627454251) O497) E498.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 2 99935 195 S542.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99934 199 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 199) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 199) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 199) (s := 200) (rec_ok (a := gtest 38038528000 19206546093) O509) E510.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 5 99929 201 S541.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99928 211 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 211) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 211) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 40320839680 20364729777) O518) E519.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 5 99923 213 S540.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99922 223 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 223) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 223) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 223) (s := 224) (rec_ok (a := gtest 42603151360 21522913461) O523) E524.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 2 99920 225 S539.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99919 229 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 229) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 229) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 229) (s := 230) (rec_ok (a := gtest 43744307200 22102005303) O529) E530.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 5 99914 231 S538.down (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 1 99913 241 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10361050812385) (num := 190192640) (den := 96515307) (q := 241) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 241) (cap := 10361050812385) (num := 190192640) (den := 96515307) (n := 99) (pw := 241) (s := 242) (rec_ok (a := gtest 46026618880 23260188987) O534) E535.down)) (qloop_seg (gBB 3) 4 10361050812385 190192640 96515307 46 99867 243 S537.down T536.down))))))))))))))))))))))))))))))))

private def C554 : PLift (caseOK 4 1 2 1 31 2 = true) := ⟨by decide +kernel⟩
private def C555 : PLift (caseOK 4 1 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def C556 : PLift (caseOK 4 1 2 1 31 4 = true) := ⟨by decide +kernel⟩
private def C557 : PLift (caseOK 4 1 2 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH558 : qsR 4 1 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 4 1 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O553)
    · exact C554.down
    · exact C555.down
    · exact C556.down
    · exact C557.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 4 1 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS559 : PLift (qsR 4 1 2 1 33 46 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cutA 48 (qs_split 29 1 47 QS389.down (qs_split 31 1 46 QH558 QS559.down)) (by decide +kernel))⟩

private def X86 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 4 1 2 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 4 1 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 4 1 3 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 4 1 3 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 4 1 4 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 4 1 4 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 4 1 5 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 4 1 5 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 4 1 6 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cutA 77 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 4 2 1 2 = true) := ⟨box_of (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 4 2 1 3 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 4 2 1 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 4 2 1 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 4 2 2 1 = true) := ⟨box_of (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 4 2 2 2 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 4 2 2 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 4 2 2 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 4 2 3 1 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 4 2 3 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 4 2 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 4 2 4 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 4 2 4 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 4 2 5 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 4 3 1 1 = true) := ⟨box_of (qs_cutA 85 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 4 3 1 2 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 4 3 1 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 4 3 1 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 4 3 2 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 4 3 2 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 4 3 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 4 3 3 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 4 3 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 4 3 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 4 4 1 1 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 4 4 1 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 4 4 1 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 4 4 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 4 4 2 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 4 4 2 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 4 4 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 4 4 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 4 4 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 4 4 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 4 5 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 4 5 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 4 5 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 4 5 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 4 5 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 4 5 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 4 6 1 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 4 6 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 4 6 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 4 7 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 4 7 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 4 7 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 4 8 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 5 1 1 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 5 1 1 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 5 1 2 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 5 1 2 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 5 1 3 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 5 1 3 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 5 1 4 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 5 1 4 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 5 1 5 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 5 2 1 1 = true) := ⟨box_of (qs_cutA 86 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 5 2 1 2 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 5 2 1 3 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 5 2 1 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 5 2 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 5 2 2 1 = true) := ⟨box_of (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 5 2 2 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 5 2 2 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 5 2 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 5 2 3 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 5 2 3 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 5 2 3 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 5 2 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 5 2 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 5 2 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 5 3 1 1 = true) := ⟨box_of (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 5 3 1 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 5 3 1 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 5 3 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 5 3 2 1 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 5 3 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 5 3 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 5 3 3 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 5 3 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 5 3 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 5 4 1 1 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 5 4 1 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 5 4 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 5 4 2 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 5 4 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 5 4 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 5 5 1 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 5 5 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 5 5 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 5 5 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 5 5 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 5 5 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 5 6 1 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 5 6 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 5 6 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 5 7 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 5 8 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 6 1 1 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 6 1 1 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 6 1 2 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 6 1 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 6 1 3 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 6 1 3 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 6 1 4 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 6 1 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 6 1 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 6 2 1 1 = true) := ⟨box_of (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 6 2 1 2 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 6 2 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 6 2 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 6 2 2 1 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 6 2 2 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 6 2 2 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 6 2 3 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 6 2 3 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 6 2 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 6 3 1 1 = true) := ⟨box_of (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 6 3 1 2 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 6 3 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 6 3 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 6 3 2 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 6 3 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 6 3 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 6 3 3 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 6 3 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 6 3 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 6 4 1 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 6 4 1 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 6 4 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 6 4 2 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 6 4 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 6 4 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 6 5 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 6 5 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 6 5 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 6 6 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 6 6 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 6 6 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 6 7 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 7 1 1 3 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 7 1 1 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 7 1 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 7 1 2 2 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 7 1 2 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 7 1 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 7 1 3 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 7 1 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 7 1 3 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 7 1 4 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 7 1 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 7 1 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 7 2 1 1 = true) := ⟨box_of (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 7 2 1 2 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 7 2 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 7 2 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 7 2 2 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 7 2 2 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 7 2 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 7 2 3 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 7 2 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 7 2 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 7 3 1 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 7 3 1 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 7 3 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 7 3 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 7 3 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 7 3 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 7 4 1 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 7 4 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 7 4 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 7 4 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 7 4 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 7 4 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 7 5 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 7 5 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 7 5 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 7 6 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 7 7 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 8 1 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 8 1 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 8 1 2 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 8 1 2 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 8 1 3 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 8 1 3 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 8 1 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 8 2 1 1 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 8 2 1 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 8 2 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 8 2 2 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 8 2 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 8 2 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 8 2 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 8 2 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 8 2 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 8 3 1 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 8 3 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 8 3 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 8 3 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 8 3 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 8 3 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 8 4 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 8 4 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 8 4 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 8 5 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 8 5 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 8 6 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 9 1 1 2 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 9 1 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 9 1 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 9 1 2 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 9 1 2 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 9 1 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 9 1 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 9 1 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 9 1 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 9 2 1 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 9 2 1 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 9 2 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 9 2 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 9 2 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 9 2 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 9 3 1 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 9 3 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 9 3 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 9 3 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 9 4 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 9 4 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 9 4 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 9 5 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 10 1 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 10 1 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 10 1 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 10 1 2 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 10 1 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 10 1 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 10 1 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 10 2 1 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 10 2 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 10 2 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 10 2 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 10 2 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 10 2 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 10 3 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 10 3 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 10 3 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 10 4 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 10 5 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 11 1 1 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 11 1 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 11 1 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 11 1 2 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 11 1 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 11 1 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 11 2 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 11 2 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 11 2 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 11 3 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 11 3 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 11 3 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 11 4 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 12 1 1 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 12 1 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 12 1 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 12 1 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 12 1 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 12 1 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 12 2 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 12 2 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 12 2 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 12 3 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 12 4 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 13 1 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 13 1 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 13 1 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 13 2 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 13 2 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 13 2 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 13 3 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 14 1 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 14 1 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 14 1 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 14 2 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 14 3 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 15 1 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 15 1 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 15 1 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 15 2 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 16 1 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 17 1 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3] => boxOK b0 b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3] => decide (PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 6, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 2, 4], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 3, 3], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 5, 1], [3, 2, 6, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 2, 4], [3, 3, 3, 1], [3, 3, 3, 2], [3, 3, 3, 3], [3, 3, 4, 1], [3, 3, 4, 2], [3, 3, 5, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 2, 3], [3, 4, 3, 1], [3, 4, 3, 2], [3, 4, 4, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 2, 1], [3, 5, 2, 2], [3, 5, 3, 1], [3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 2, 1], [3, 6, 2, 2], [3, 6, 3, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 2, 1], [3, 8, 1, 1], [3, 9, 1, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [3, b1, b2, b3])))

private def cover3 : PLift ((allB3).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b1 b2 b3 < 2 * PF 3 b1 b2 b3) (hs : PF 3 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 3 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 7 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 1 7 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 7 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [3, b1, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b1, b2, b3] ∈ liveL0 ++ (liveL1) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [3, b1, b2, b3] h
  exact LC1 [3, b1, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 1, 6], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 6, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 1, 4], [4, 2, 1, 5], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 2, 4], [4, 2, 3, 1], [4, 2, 3, 2], [4, 2, 3, 3], [4, 2, 4, 1], [4, 2, 4, 2], [4, 2, 5, 1], [4, 3, 1, 1], [4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 1, 4]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[4, 3, 2, 1], [4, 3, 2, 2], [4, 3, 2, 3], [4, 3, 3, 1], [4, 3, 3, 2], [4, 3, 4, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 1, 3], [4, 4, 1, 4], [4, 4, 2, 1], [4, 4, 2, 2], [4, 4, 2, 3], [4, 4, 3, 1], [4, 4, 3, 2], [4, 4, 4, 1], [4, 5, 1, 1], [4, 5, 1, 2], [4, 5, 1, 3], [4, 5, 2, 1], [4, 5, 2, 2], [4, 5, 3, 1], [4, 6, 1, 1], [4, 6, 1, 2], [4, 6, 2, 1], [4, 7, 1, 1], [4, 7, 1, 2], [4, 7, 2, 1], [4, 8, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [4, b1, b2, b3])))

private def cover4 : PLift ((allB4).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b1 b2 b3 < 2 * PF 4 b1 b2 b3) (hs : PF 4 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 4 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 7 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 1 7 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 7 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [4, b1, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b1, b2, b3] ∈ liveL2 ++ (liveL3) := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [4, b1, b2, b3] h
  exact LC3 [4, b1, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 5, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 1, 5], [5, 2, 2, 1], [5, 2, 2, 2], [5, 2, 2, 3], [5, 2, 2, 4], [5, 2, 3, 1], [5, 2, 3, 2], [5, 2, 3, 3], [5, 2, 4, 1], [5, 2, 4, 2], [5, 2, 5, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 1, 4], [5, 3, 2, 1], [5, 3, 2, 2], [5, 3, 2, 3], [5, 3, 3, 1], [5, 3, 3, 2], [5, 3, 4, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL5 : List (List ℕ) :=
  [[5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 1, 3], [5, 4, 2, 1], [5, 4, 2, 2], [5, 4, 3, 1], [5, 5, 1, 1], [5, 5, 1, 2], [5, 5, 1, 3], [5, 5, 2, 1], [5, 5, 2, 2], [5, 5, 3, 1], [5, 6, 1, 1], [5, 6, 1, 2], [5, 6, 2, 1], [5, 7, 1, 1], [5, 8, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [5, b1, b2, b3])))

private def cover5 : PLift ((allB5).filter liveP = liveL4 ++ (liveL5)) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b1 b2 b3 < 2 * PF 5 b1 b2 b3) (hs : PF 5 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 5 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 6 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 1 6 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [5, b1, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b1, b2, b3] ∈ liveL4 ++ (liveL5) := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC4 [5, b1, b2, b3] h
  exact LC5 [5, b1, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 5, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 1, 4], [6, 2, 2, 1], [6, 2, 2, 2], [6, 2, 2, 3], [6, 2, 3, 1], [6, 2, 3, 2], [6, 2, 4, 1], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 1, 3], [6, 3, 1, 4], [6, 3, 2, 1], [6, 3, 2, 2], [6, 3, 2, 3], [6, 3, 3, 1], [6, 3, 3, 2], [6, 3, 4, 1], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 1, 3], [6, 4, 2, 1], [6, 4, 2, 2]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[6, 4, 3, 1], [6, 5, 1, 1], [6, 5, 1, 2], [6, 5, 2, 1], [6, 6, 1, 1], [6, 6, 1, 2], [6, 6, 2, 1], [6, 7, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b1, b2, b3])))

private def cover6 : PLift ((allB6).filter liveP = liveL6 ++ (liveL7)) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b1 b2 b3 < 2 * PF 6 b1 b2 b3) (hs : PF 6 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 6 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 1 6 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [6, b1, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b1, b2, b3] ∈ liveL6 ++ (liveL7) := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC6 [6, b1, b2, b3] h
  exact LC7 [6, b1, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 1, 5], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 5, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 1, 4], [7, 2, 2, 1], [7, 2, 2, 2], [7, 2, 2, 3], [7, 2, 3, 1], [7, 2, 3, 2], [7, 2, 4, 1], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 1, 3], [7, 3, 2, 1], [7, 3, 2, 2], [7, 3, 3, 1], [7, 4, 1, 1], [7, 4, 1, 2], [7, 4, 1, 3], [7, 4, 2, 1], [7, 4, 2, 2], [7, 4, 3, 1], [7, 5, 1, 1], [7, 5, 1, 2], [7, 5, 2, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL9 : List (List ℕ) :=
  [[7, 6, 1, 1], [7, 7, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, fun _ h => nomatch h⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [7, b1, b2, b3])))

private def cover7 : PLift ((allB7).filter liveP = liveL8 ++ (liveL9)) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b1 b2 b3 < 2 * PF 7 b1 b2 b3) (hs : PF 7 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 7 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 8 1 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 8 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 1 6 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [7, b1, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b1, b2, b3] ∈ liveL8 ++ (liveL9) := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC8 [7, b1, b2, b3] h
  exact LC9 [7, b1, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 4, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 2, 2, 1], [8, 2, 2, 2], [8, 2, 2, 3], [8, 2, 3, 1], [8, 2, 3, 2], [8, 2, 4, 1], [8, 3, 1, 1], [8, 3, 1, 2], [8, 3, 1, 3], [8, 3, 2, 1], [8, 3, 2, 2], [8, 3, 3, 1], [8, 4, 1, 1], [8, 4, 1, 2], [8, 4, 2, 1], [8, 5, 1, 1], [8, 5, 2, 1], [8, 6, 1, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b1, b2, b3])))

private def cover8 : PLift ((allB8).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b1 b2 b3 < 2 * PF 8 b1 b2 b3) (hs : PF 8 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 8 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 1 5 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [8, b1, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b1, b2, b3] ∈ liveL10 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [8, b1, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 4, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 1, 3], [9, 2, 2, 1], [9, 2, 2, 2], [9, 2, 3, 1], [9, 3, 1, 1], [9, 3, 1, 2], [9, 3, 2, 1], [9, 3, 3, 1], [9, 4, 1, 1], [9, 4, 1, 2], [9, 4, 2, 1], [9, 5, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b1, b2, b3])))

private def cover9 : PLift ((allB9).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b1 b2 b3 < 2 * PF 9 b1 b2 b3) (hs : PF 9 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 9 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 6 1 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 6 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 1 5 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [9, b1, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b1, b2, b3] ∈ liveL11 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [9, b1, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 3, 1], [10, 1, 4, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 1, 3], [10, 2, 2, 1], [10, 2, 2, 2], [10, 2, 3, 1], [10, 3, 1, 1], [10, 3, 1, 2], [10, 3, 2, 1], [10, 4, 1, 1], [10, 5, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b1, b2, b3])))

private def cover10 : PLift ((allB10).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b1 b2 b3 < 2 * PF 10 b1 b2 b3) (hs : PF 10 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 10 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 1 5 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 1 4 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [10, b1, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b1, b2, b3] ∈ liveL12 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [10, b1, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 3, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 2, 2, 1], [11, 3, 1, 1], [11, 3, 1, 2], [11, 3, 2, 1], [11, 4, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [11, b1, b2, b3])))

private def cover11 : PLift ((allB11).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b1 b2 b3 < 2 * PF 11 b1 b2 b3) (hs : PF 11 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 11 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 5 1 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 5 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 4 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 4 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 1 4 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [11, b1, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b1, b2, b3] ∈ liveL13 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [11, b1, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 1, 3], [12, 1, 2, 1], [12, 1, 2, 2], [12, 1, 3, 1], [12, 2, 1, 1], [12, 2, 1, 2], [12, 2, 2, 1], [12, 3, 1, 1], [12, 4, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [12, b1, b2, b3])))

private def cover12 : PLift ((allB12).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b1 b2 b3 < 2 * PF 12 b1 b2 b3) (hs : PF 12 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 12 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 4 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 4 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 1 4 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [12, b1, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b1, b2, b3] ∈ liveL14 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [12, b1, b2, b3] hlv

private def liveL15 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 2, 1], [13, 2, 1, 1], [13, 2, 1, 2], [13, 2, 2, 1], [13, 3, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [13, b1, b2, b3])))

private def cover13 : PLift ((allB13).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b1 b2 b3 < 2 * PF 13 b1 b2 b3) (hs : PF 13 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 13 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 3 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 1 3 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [13, b1, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b1, b2, b3] ∈ liveL15 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [13, b1, b2, b3] hlv

private def liveL16 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 2, 1], [14, 2, 1, 1], [14, 3, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [14, b1, b2, b3])))

private def cover14 : PLift ((allB14).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b1 b2 b3 < 2 * PF 14 b1 b2 b3) (hs : PF 14 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 14 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 4 1 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 4 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 3 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 1 3 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [14, b1, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b1, b2, b3] ∈ liveL16 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [14, b1, b2, b3] hlv

private def liveL17 : List (List ℕ) :=
  [[15, 1, 1, 1], [15, 1, 1, 2], [15, 1, 2, 1], [15, 2, 1, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X404.down, List.forall_mem_cons.mpr ⟨X405.down, List.forall_mem_cons.mpr ⟨X406.down, List.forall_mem_cons.mpr ⟨X407.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [15, b1, b2, b3])))

private def cover15 : PLift ((allB15).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b1 b2 b3 < 2 * PF 15 b1 b2 b3) (hs : PF 15 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 15 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 3 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 1 3 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [15, b1, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b1, b2, b3] ∈ liveL17 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [15, b1, b2, b3] hlv

private def liveL18 : List (List ℕ) :=
  [[16, 1, 1, 1]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X408.down, fun _ h => nomatch h⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [16, b1, b2, b3])))

private def cover16 : PLift ((allB16).filter liveP = liveL18) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b1 b2 b3 < 2 * PF 16 b1 b2 b3) (hs : PF 16 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 16 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 2 1 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 2 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 2 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 2 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 1 2 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 2 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [16, b1, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b1, b2, b3] ∈ liveL18 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC18 [16, b1, b2, b3] hlv

private def liveL19 : List (List ℕ) :=
  [[17, 1, 1, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X409.down, fun _ h => nomatch h⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [17, b1, b2, b3])))

private def cover17 : PLift ((allB17).filter liveP = liveL19) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 17 b1 b2 b3 < 2 * PF 17 b1 b2 b3) (hs : PF 17 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 17 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 2 1 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 2 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 2 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 2 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 1 2 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 2 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [17, b1, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b1, b2, b3] ∈ liveL19 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC19 [17, b1, b2, b3] hlv

private lemma box_all {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK b0 b1 b2 b3 = true := by
  have u0 : b0 ≤ 17 := by
    by_contra hc
    have k1 : PF 18 1 1 1 ≤ PF b0 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2 b3) (2 * PF b0 b1 b2 b3) with hna | hab
  · interval_cases b0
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
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 b3 q e : ℕ} (h : qsOK b0 b1 b2 b3 = true) (hq : q.Prime) (hlo : 29 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 61047 ≤ PF b0 b1 b2 b3) : caseOK b0 b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 498 := by
    by_contra hc
    have k1 : 499 * RQ 499 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 61047 * (q * RQ q) ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := by
      calc 61047 * (q * RQ q) = 61047 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 61047 * (499 * RQ 499) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 61047 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 29 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 61047 * 29 ^ 6 * RQ 29 ≤ PF b0 b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 61047 * 29 ^ 6 * RQ 29 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 29 235 2 := List.mem_range'.mpr ⟨(q - 29) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 q e : ℕ} (h : caseOK b0 b1 b2 b3 q e = true) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 q = false) :
    ((18 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) ∨ SF b0 b1 b2 b3 * tN q 5 ≤ 2 * PF b0 b1 b2 b3 * tD q 5 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 : ℕ} (h : boxOK b0 b1 b2 b3 = true) (hs : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3 ∨ qsOK b0 b1 b2 b3 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 b3 q1 = false)
    (hlt : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 31 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 33 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 35 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 37 ≤ q5 := by omega
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 39 ≤ q6 := by omega
  have hP := P0_le hb0 hb1 hb2 hb3
  have hPd := P0_dvd hb0 hb1 hb2 hb3
  have hPpos : 0 < PF b0 b1 b2 b3 := by omega
  have s0 : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * 1498331835 = PF b0 b1 b2 b3 * (29 * 31 * 33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 29 ≤ q1 ^ f1 by omega)) (show 31 ≤ q2 ^ f2 by omega)) (show 33 ≤ q3 ^ f3 by omega)) (show 35 ≤ q4 ^ f4 by omega)) (show 37 ≤ q5 ^ f5 by omega)) (show 39 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 b3 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ 6 = PF b0 b1 b2 b3 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 5 = PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 61047 * 29 ≤ PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 29 ≤ q1 ^ f1 by omega)
  have M2 : 61047 * 29 * 31 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 31 ≤ q2 ^ f2 by omega)
  have M3 : 61047 * 29 * 31 * 33 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 33 ≤ q3 ^ f3 by omega)
  have M4 : 61047 * 29 * 31 * 33 * 35 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 35 ≤ q4 ^ f4 by omega)
  have M5 : 61047 * 29 * 31 * 33 * 35 * 37 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 37 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 b3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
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
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 504) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 893) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2067) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 8204) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 125603) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 504) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 893) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2067) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 8204) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 125603) sz4 M4 (by norm_num) (by norm_num)) f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b0 b1 b2 b3 * q1 ^ f1) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 504) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 893) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2067) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 8204) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 125603) sz4 M4 (by norm_num) (by norm_num)) f5
    have ht : tailC 5 q1 (PF b0 b1 b2 b3) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A178

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, -, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A178.covB b0 b1 b2 b3 q1 = true
  · simp only [Erdos470S223A178.covB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0
    · subst hx0
      exact prem0 [(3, b0), (7, b1), (17, b2), (19, b3), (29, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem1 [(3, b0), (7, b1), (17, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A178.covB b0 b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A178.PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A178.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A178.mainC hb0 hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
