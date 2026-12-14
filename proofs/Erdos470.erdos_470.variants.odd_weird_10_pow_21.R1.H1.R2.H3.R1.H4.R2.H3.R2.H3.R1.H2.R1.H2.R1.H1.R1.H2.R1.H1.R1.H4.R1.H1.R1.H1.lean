import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 39. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 13, small sums other than 2, 7, 10, 11, 12 come from divisors of 18525) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 30 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A102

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

/- ### Subset sums grow along a coprime prime power (threshold 13) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 13 ≤ t → t + 13 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 10, 11, 12]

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
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | _ => 0

private lemma rep_ok : ∀ b, b < 13 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 18525 % x = 0 ∧ x < 18525 := by decide

private lemma shift_ok : ∀ b, b < 13 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 3 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 18525 ∣ B) (hB : 18525 ≤ B) (hb : b < 13) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 18525 ≤ A) (hP0 : 18525 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 4 * q + 25 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 26 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 13 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 13) q
  have hml := Nat.mod_lt (t - 13) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 13 ≤ a ∧ a ≤ 4 * q + 12 ∧
      (b < 13 → bad b = false) ∧ q * b + 13 ≤ t := by
    by_cases hbad : (t - 13) / q < 13 ∧ bad ((t - 13) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 13) / q) ≤ q * 3 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 13) / q) ≤ q * ((t - 13) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 13) / q - shf ((t - 13) / q)) =
          q * ((t - 13) / q) - q * shf ((t - 13) / q) := Nat.mul_sub _ _ _
      exact ⟨13 + (t - 13) % q + q * shf ((t - 13) / q), (t - 13) / q - shf ((t - 13) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨13 + (t - 13) % q, (t - 13) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 13) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 13 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 13 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 18525 ≤ A) (hP0 : 18525 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 4 * q + 25 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 26 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1874/1000 -/

private lemma grow' {A q : ℕ} (hA : 18525 ≤ A) (hP0 : 18525 ∣ A) (hP : PP A)
    (hr : 1874 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q)
    (h1 : 4 * q + 25 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1874 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 26 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1874 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 39 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 18525 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1874 * A) = 1874 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1874 * (A * q ^ e) = (1874 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 18525 ≤ A) (hP0 : 18525 ∣ A) (hP : PP A)
    (hr : 1874 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q) (hs : 5 * q + 29 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1874 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 29 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 29 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 18525 ≤ A) (hP0 : 18525 ∣ A) (hP : PP A)
    (hr0 : 1874 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 47 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 30 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 30 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 4 * r + 25 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 18525 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 18525 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 13 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 26) ||
    containedB [(13, S - P - 13)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1874 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1874 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  nle (2 * den) (num) || (nle (30) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (4 * min cap ((2 * A - 1) / d) + 25 + A) (S) &&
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
      PP A ∧ 1874 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 18525 ≤ A → 18525 ∣ A → 47 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 30 ≤ g → holesOK g = true →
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
    4 * r + 25 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 4 hmin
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 18525 ≤ A) (hP0 : 18525 ∣ A) (hP : PP A)
    (hr0 : 1874 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 18525 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 18525 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 13 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 18525 ≤ A → 18525 ∣ A → 39 ≤ lo → 47 ≤ lo + 2 * k →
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
    have hAq : 18525 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 5^e * 13^e * 19^e times 5 further primes, the first at least 39. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 b1 * sigmaPE 13 b2 * sigmaPE 19 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 18525 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (18525 : ℕ) = 3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 18525 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (18525 : ℕ) = 3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 q : ℕ) : Bool :=
  (decide (45 ≤ q))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  (decide (30 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) ||
  decide (SF b1 b2 b3 * tN q 4 ≤ 2 * PF b1 b2 b3 * tD q 4)

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 6).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 39 1089

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 145421055 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    qsOK b1 b2 b3

private lemma box_of {b1 b2 b3 : ℕ} (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [boxOK, hq, Bool.or_true]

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

private lemma qs_cutA {b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 39 c = true)
    (hcut : SF b1 b2 b3 * tN (39 + 2 * c) 4 ≤ 2 * PF b1 b2 b3 * tD (39 + 2 * c) 4) : qsOK b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 39 + 2 * c ≤ 39 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 4 _ _ hqq (by omega)
    have hD := tD_pos 4 (39 + 2 * c) (by omega)
    have k1 : SF b1 b2 b3 * tN (39 + 2 * i) 4 ≤ 2 * PF b1 b2 b3 * tD (39 + 2 * i) 4 := by
      have k2 := Nat.mul_le_mul_right (tD (39 + 2 * i) 4) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b1 b2 b3 * tN (39 + 2 * i) 4 * tD (39 + 2 * c) 4
          = SF b1 b2 b3 * (tN (39 + 2 * i) 4 * tD (39 + 2 * c) 4) := by ring
        _ ≤ SF b1 b2 b3 * (tN (39 + 2 * c) 4 * tD (39 + 2 * i) 4) := Nat.mul_le_mul_left _ hm
        _ = SF b1 b2 b3 * tN (39 + 2 * c) 4 * tD (39 + 2 * i) 4 := by ring
        _ ≤ 2 * PF b1 b2 b3 * tD (39 + 2 * c) 4 * tD (39 + 2 * i) 4 := k2
        _ = 2 * PF b1 b2 b3 * tD (39 + 2 * i) 4 * tD (39 + 2 * c) 4 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 13 + 13 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 26 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 13 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 13 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 13 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 13 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 13 + m * q ^ a) = q * ((t - w) / q) + 13 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 13 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private lemma run5 : ∀ s, 55 ≤ s → s ≤ 55 + 5 - 1 → ∃ U ⊆ (741 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [57, 39, 19, 13, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp5 {m a : ℕ} (hqm : ¬ 5 ∣ m) (hm0 : 741 ∣ m) (ha : 1 ≤ a) (hA : 18525 ≤ m * 5 ^ a)
    (hP : PP (m * 5 ^ a)) (hr : 1874 * (m * 5 ^ a) ≤ 1000 * ∑ d ∈ (m * 5 ^ a).divisors, d) :
    PP (m * 5 ^ (a + 1)) ∧ 1874 * (m * 5 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 5 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 5) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 5 k
  have k1 : (∑ d ∈ m.divisors, d) * (5 + 1) ≤ ∑ d ∈ (m * 5 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 5 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 5 * ∑ d ∈ (m * 5 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 5 ^ (k + 1 + 1) = 5 * (m * 5 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 55 ≤ s → s ≤ 55 + 5 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run5 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run13 : ∀ s, 18 ≤ s → s ≤ 18 + 13 - 1 → ∃ U ⊆ (1425 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [25, 19, 15, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp13 {m a : ℕ} (hqm : ¬ 13 ∣ m) (hm0 : 1425 ∣ m) (ha : 1 ≤ a) (hA : 18525 ≤ m * 13 ^ a)
    (hP : PP (m * 13 ^ a)) (hr : 1874 * (m * 13 ^ a) ≤ 1000 * ∑ d ∈ (m * 13 ^ a).divisors, d) :
    PP (m * 13 ^ (a + 1)) ∧ 1874 * (m * 13 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 13 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 18 ≤ s → s ≤ 18 + 13 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run13 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 52 ≤ s → s ≤ 52 + 19 - 1 → ∃ U ⊆ (975 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [65, 39, 25, 15, 13, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 975 ∣ m) (ha : 1 ≤ a) (hA : 18525 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1874 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1874 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 52 ≤ s → s ≤ 52 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 2 1 1) ∧ 1874 * PF 2 1 1 ≤ 1000 * ∑ d ∈ (PF 2 1 1).divisors, d :=
  pp_of_baseOK (sigPF 2 1 1) (fs := [(3, 1), (5, 2), (13, 1), (19, 1)]) (by decide +kernel)

private lemma ppS1 {b1 : ℕ} (hb1 : 2 ≤ b1) : PP (PF b1 1 1) ∧ 1874 * PF b1 1 1 ≤ 1000 * ∑ d ∈ (PF b1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 = (3 ^ 1 * 13 ^ 1 * 19 ^ 1) * 5 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 741 ∣ 3 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    have hA : 18525 ≤ (3 ^ 1 * 13 ^ 1 * 19 ^ 1) * 5 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _)
    exact bp5 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 13 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b1 b2 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b1 b2 1) ∧ 1874 * PF b1 b2 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS1 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 x 1 = (3 ^ 1 * 5 ^ b1 * 19 ^ 1) * 13 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1425 ∣ 3 ^ 1 * 5 ^ b1 * 19 ^ 1 := by
      rw [show (1425 : ℕ) = 3 ^ 1 * 5 ^ 2 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (dvd_refl _))
    have hA : 18525 ≤ (3 ^ 1 * 5 ^ b1 * 19 ^ 1) * 13 ^ n := by rw [← e1]; exact P0_le hb1 hn (le_refl _)
    exact bp13 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 5 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b1 b2 b3) ∧ 1874 * PF b1 b2 b3 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS2 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 x = (3 ^ 1 * 5 ^ b1 * 13 ^ b2) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 975 ∣ 3 ^ 1 * 5 ^ b1 * 13 ^ b2 := by
      rw [show (975 : ℕ) = 3 ^ 1 * 5 ^ 2 * 13 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 13 hb2))
    have hA : 18525 ≤ (3 ^ 1 * 5 ^ b1 * 13 ^ b2) * 19 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hn
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 5 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 13 ^ b2)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def QS2 : PLift (qsR 2 1 1 39 1 = true) := ⟨by decide +kernel⟩
private def C3 : PLift (caseOK 2 1 1 41 1 = true) := ⟨by decide +kernel⟩
private def T4 : PLift (qloop (gBB 2) 3 99973 97 32112496497730 59822560 31140525 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 2) 3 32112496497730 59822560 31140525 25 47 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 2) 3 32112496497730 59822560 31140525 2 43 = true) := ⟨by decide +kernel⟩
private lemma O7 : gBB 3 43 32112496497730 59822560 31140525 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 32112496497730 59822560 31140525 2 99998 43 S6.down (qloop_seg (gBB 2) 3 32112496497730 59822560 31140525 25 99973 47 S5.down T4.down))

private def C8 : PLift (caseOK 2 1 1 41 3 = true) := ⟨by decide +kernel⟩
private def C9 : PLift (caseOK 2 1 1 41 4 = true) := ⟨by decide +kernel⟩
private def C10 : PLift (caseOK 2 1 1 41 5 = true) := ⟨by decide +kernel⟩
private def C11 : PLift (caseOK 2 1 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH12 : qsR 2 1 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C3.down
    · exact (caseOK_of (q := 41) (e := 2) O7)
    · exact C8.down
    · exact C9.down
    · exact C10.down
    · exact C11.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 1 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T13 : PLift (qloop (gBB 2) 3 99976 93 1255374572388036 1527680 796575 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segQ (gBB 2) 3 1255374572388036 1527680 796575 16 61 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segQ (gBB 2) 3 1255374572388036 1527680 796575 8 45 = true) := ⟨by decide +kernel⟩
private lemma O16 : gBB 3 45 1255374572388036 1527680 796575 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 1255374572388036 1527680 796575 8 99992 45 S15.down (qloop_seg (gBB 2) 3 1255374572388036 1527680 796575 16 99976 61 S14.down T13.down))

private def C17 : PLift (caseOK 2 1 1 43 2 = true) := ⟨by decide +kernel⟩
private def C18 : PLift (caseOK 2 1 1 43 3 = true) := ⟨by decide +kernel⟩
private def C19 : PLift (caseOK 2 1 1 43 4 = true) := ⟨by decide +kernel⟩
private def C20 : PLift (caseOK 2 1 1 43 5 = true) := ⟨by decide +kernel⟩
private def C21 : PLift (caseOK 2 1 1 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH22 : qsR 2 1 1 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 1 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O16)
    · exact C17.down
    · exact C18.down
    · exact C19.down
    · exact C20.down
    · exact C21.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 2 1 1 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS23 : PLift (qsR 2 1 1 45 15 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 2 1 1 = true) := ⟨box_of (qs_cutA 18 (qs_split 39 1 17 QS2.down (qs_split 41 1 16 QH12 (qs_split 43 1 15 QH22 QS23.down))) (by decide +kernel))⟩

private def QS25 : PLift (qsR 2 1 2 39 1 = true) := ⟨by decide +kernel⟩
private def T26 : PLift (qloop (gBB 1) 2 99935 197 1611520632077 1222296768 620531925 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segQ (gBB 1) 2 1611520632077 1222296768 620531925 63 71 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segQ (gBB 1) 2 1611520632077 1222296768 620531925 2 67 = true) := ⟨by decide +kernel⟩
private lemma O29 : gBB 2 45 1611520632077 1222296768 620531925 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 1611520632077 1222296768 620531925 2 99998 67 S28.down (qloop_seg (gBB 1) 2 1611520632077 1222296768 620531925 63 99935 71 S27.down T26.down))

private def H30 : PLift ((gtest 52586540496 26682872775 || gBB 2 45 37477224001 52586540496 26682872775) = true) := ⟨by decide +kernel⟩
private def H31 : PLift ((gtest 2261249020800 1147363529325 || gBB 2 45 871563348 2261249020800 1147363529325) = true) := ⟨by decide +kernel⟩
private def H32 : PLift ((gtest 97233735673872 49336631760975 || gBB 2 45 20268915 97233735673872 49336631760975) = true) := ⟨by decide +kernel⟩
private def H33 : PLift ((gtest 4181050661755968 2121475165721925 || gBB 2 45 471370 4181050661755968 2121475165721925) = true) := ⟨by decide +kernel⟩
private def E34 : PLift (eloop (gBB 2) 3 43 69295387179313 27779472 14430975 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T35 : PLift (qloop (gBB 1) 2 99942 175 1474369939985 1333414656 678255825 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 1) 2 1474369939985 1333414656 678255825 57 61 = true) := ⟨by decide +kernel⟩
private def S37 : PLift (segQ (gBB 1) 2 1474369939985 1333414656 678255825 1 59 = true) := ⟨by decide +kernel⟩
private lemma O38 : gBB 2 49 1474369939985 1333414656 678255825 = true :=
  gBB_succ (k := 1) (J := 59) (by decide +kernel) (qloop_seg (gBB 1) 2 1474369939985 1333414656 678255825 1 99999 59 S37.down (qloop_seg (gBB 1) 2 1474369939985 1333414656 678255825 57 99942 61 S36.down T35.down))

private def H39 : PLift ((gtest 62698268304 31878023775 || gBB 2 49 31369573191 62698268304 31878023775) = true) := ⟨by decide +kernel⟩
private def H40 : PLift ((gtest 2946846389760 1498267117425 || gBB 2 49 667437727 2946846389760 1498267117425) = true) := ⟨by decide +kernel⟩
private def H41 : PLift ((gtest 138501808098192 70418554518975 || gBB 2 49 14200802 138501808098192 70418554518975) = true) := ⟨by decide +kernel⟩
private def H42 : PLift ((gtest 6509585008394496 3309672062391825 || gBB 2 49 302144 6509585008394496 3309672062391825) = true) := ⟨by decide +kernel⟩
private def E43 : PLift (eloop (gBB 2) 3 47 69295387179313 27779472 14430975 95 10779215329 11013546097 = true) := ⟨by decide +kernel⟩
private def H44 : PLift ((gtest 1500091488 764841675 || gBB 2 55 1307460135458 1500091488 764841675) = true) := ⟨by decide +kernel⟩
private def H45 : PLift ((gtest 79532628336 40536608775 || gBB 2 55 24669059159 79532628336 40536608775) = true) := ⟨by decide +kernel⟩
private def H46 : PLift ((gtest 4215257081280 2148440265075 || gBB 2 55 465453946 4215257081280 2148440265075) = true) := ⟨by decide +kernel⟩
private def H47 : PLift ((gtest 223408653087312 113867334048975 || gBB 2 55 8782149 223408653087312 113867334048975) = true) := ⟨by decide +kernel⟩
private def H48 : PLift ((gtest 11840658641407008 6034968704595675 || gBB 2 55 165700 11840658641407008 6034968704595675) = true) := ⟨by decide +kernel⟩
private def E49 : PLift (eloop (gBB 2) 3 53 69295387179313 27779472 14430975 95 22164361129 22590598843 = true) := ⟨by decide +kernel⟩
private def T50 : PLift (qloop (gBB 2) 3 99970 103 69295387179313 27779472 14430975 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 2) 3 69295387179313 27779472 14430975 15 73 = true) := ⟨by decide +kernel⟩
private def S52 : PLift (segQ (gBB 2) 3 69295387179313 27779472 14430975 3 67 = true) := ⟨by decide +kernel⟩
private def S53 : PLift (segQ (gBB 2) 3 69295387179313 27779472 14430975 6 55 = true) := ⟨by decide +kernel⟩
private def S54 : PLift (segQ (gBB 2) 3 69295387179313 27779472 14430975 2 49 = true) := ⟨by decide +kernel⟩
private def S55 : PLift (segQ (gBB 2) 3 69295387179313 27779472 14430975 1 45 = true) := ⟨by decide +kernel⟩
private lemma O56 : gBB 3 43 69295387179313 27779472 14430975 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 69295387179313) (num := 27779472) (den := 14430975) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 1222296768 620531925) O29) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 98) (pw := 1849) (s := 1893) H30.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 97) (pw := 79507) (s := 81400) H31.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 96) (pw := 3418801) (s := 3500201) H32.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 95) (pw := 147008443) (s := 150508644) H33.down E34.down)))))) (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 1 99998 45 S55.down (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 69295387179313) (num := 27779472) (den := 14430975) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 1333414656 678255825) O38) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 98) (pw := 2209) (s := 2257) H39.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 97) (pw := 103823) (s := 106080) H40.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 96) (pw := 4879681) (s := 4985761) H41.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 95) (pw := 229345007) (s := 234330768) H42.down E43.down)))))) (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 2 99995 49 S54.down (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 1 99994 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 69295387179313) (num := 27779472) (den := 14430975) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 99) (pw := 53) (s := 54) H44.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 98) (pw := 2809) (s := 2863) H45.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 97) (pw := 148877) (s := 151740) H46.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 96) (pw := 7890481) (s := 8042221) H47.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 69295387179313) (num := 27779472) (den := 14430975) (n := 95) (pw := 418195493) (s := 426237714) H48.down E49.down)))))) (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 6 99988 55 S53.down (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 3 99985 67 S52.down (qloop_seg (gBB 2) 3 69295387179313 27779472 14430975 15 99970 73 S51.down T50.down))))))))

private def H57 : PLift ((gtest 50143269792 25441808925 || gBB 2 45 39305381270 50143269792 25441808925) = true) := ⟨by decide +kernel⟩
private def H58 : PLift ((gtest 2157300220824 1093997783775 || gBB 2 45 914078634 2157300220824 1093997783775) = true) := ⟨by decide +kernel⟩
private def H59 : PLift ((gtest 92765049115200 47041904702325 || gBB 2 45 21257642 92765049115200 47041904702325) = true) := ⟨by decide +kernel⟩
private def H60 : PLift ((gtest 3988898251573368 2022801902199975 || gBB 2 45 494363 3988898251573368 2022801902199975) = true) := ⟨by decide +kernel⟩
private def E61 : PLift (eloop (gBB 2) 3 43 1690131394617 1139619768 591669975 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def H62 : PLift ((gtest 54701748864 27808488825 || gBB 2 49 35960242438 54701748864 27808488825) = true) := ⟨by decide +kernel⟩
private def H63 : PLift ((gtest 2572121816376 1306998974775 || gBB 2 49 765111541 2572121816376 1306998974775) = true) := ⟨by decide +kernel⟩
private def H64 : PLift ((gtest 120890864989440 61428951814425 || gBB 2 49 16278968 120890864989440 61428951814425) = true) := ⟨by decide +kernel⟩
private def H65 : PLift ((gtest 5681871794123448 2887160735277975 || gBB 2 49 346361 5681871794123448 2887160735277975) = true) := ⟨by decide +kernel⟩
private def E66 : PLift (eloop (gBB 2) 3 47 1690131394617 1139619768 591669975 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T67 : PLift (qloop (gBB 2) 3 99969 105 1690131394617 1139619768 591669975 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segQ (gBB 2) 3 1690131394617 1139619768 591669975 19 67 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 2) 3 1690131394617 1139619768 591669975 4 59 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 1690131394617 1139619768 591669975 5 49 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 1690131394617 1139619768 591669975 1 45 = true) := ⟨by decide +kernel⟩
private lemma O72 : gBB 3 43 1690131394617 1139619768 591669975 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 1690131394617 1139619768 591669975 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 99) (pw := 43) (s := 44) H57.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 98) (pw := 1849) (s := 1893) H58.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 97) (pw := 79507) (s := 81400) H59.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 96) (pw := 3418801) (s := 3500201) H60.down E61.down))))) (qloop_seg (gBB 2) 3 1690131394617 1139619768 591669975 1 99998 45 S71.down (qloop_seg (gBB 2) 3 1690131394617 1139619768 591669975 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 99) (pw := 47) (s := 48) H62.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 98) (pw := 2209) (s := 2257) H63.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 97) (pw := 103823) (s := 106080) H64.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1690131394617) (num := 1139619768) (den := 591669975) (n := 96) (pw := 4879681) (s := 4985761) H65.down E66.down))))) (qloop_seg (gBB 2) 3 1690131394617 1139619768 591669975 5 99992 49 S70.down (qloop_seg (gBB 2) 3 1690131394617 1139619768 591669975 4 99988 59 S69.down (qloop_seg (gBB 2) 3 1690131394617 1139619768 591669975 19 99969 67 S68.down T67.down))))))

private def T73 : PLift (qloop (gBB 2) 3 99969 105 41222716941 46725071904 24258468975 = true) := ⟨by decide +kernel⟩
private def S74 : PLift (segQ (gBB 2) 3 41222716941 46725071904 24258468975 19 67 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segQ (gBB 2) 3 41222716941 46725071904 24258468975 7 53 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 2) 3 41222716941 46725071904 24258468975 3 47 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 2) 3 41222716941 46725071904 24258468975 2 43 = true) := ⟨by decide +kernel⟩
private lemma O78 : gBB 3 43 41222716941 46725071904 24258468975 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 41222716941 46725071904 24258468975 2 99998 43 S77.down (qloop_seg (gBB 2) 3 41222716941 46725071904 24258468975 3 99995 47 S76.down (qloop_seg (gBB 2) 3 41222716941 46725071904 24258468975 7 99988 53 S75.down (qloop_seg (gBB 2) 3 41222716941 46725071904 24258468975 19 99969 67 S74.down T73.down))))

private def C79 : PLift (caseOK 2 1 2 41 4 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 2 1 2 41 5 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 2 1 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH82 : qsR 2 1 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O56)
    · exact (caseOK_of (q := 41) (e := 2) O72)
    · exact (caseOK_of (q := 41) (e := 3) O78)
    · exact C79.down
    · exact C80.down
    · exact C81.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 1 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H83 : PLift ((gtest 1396910592 711341475 || gBB 2 49 1405794593939 1396910592 711341475) = true) := ⟨by decide +kernel⟩
private def H84 : PLift ((gtest 65683900128 33433049325 || gBB 2 49 29910523275 65683900128 33433049325) = true) := ⟨by decide +kernel⟩
private def H85 : PLift ((gtest 3087172408320 1571353318275 || gBB 2 49 636394112 3087172408320 1571353318275) = true) := ⟨by decide +kernel⟩
private def H86 : PLift ((gtest 145097132293344 73853605958925 || gBB 2 49 13540300 145097132293344 73853605958925) = true) := ⟨by decide +kernel⟩
private def H87 : PLift ((gtest 6819565246889472 3471119480069475 || gBB 2 49 288091 6819565246889472 3471119480069475) = true) := ⟨by decide +kernel⟩
private def E88 : PLift (eloop (gBB 2) 3 47 66072345915159 29102304 15134925 95 10779215329 11013546097 = true) := ⟨by decide +kernel⟩
private def H89 : PLift ((gtest 1571524416 802151025 || gBB 2 55 1246648036135 1571524416 802151025) = true) := ⟨by decide +kernel⟩
private def H90 : PLift ((gtest 83319896352 42514004325 || gBB 2 55 23521661059 83319896352 42514004325) = true) := ⟨by decide +kernel⟩
private def H91 : PLift ((gtest 4415983608960 2253242229225 || gBB 2 55 443804925 4415983608960 2253242229225) = true) := ⟨by decide +kernel⟩
private def H92 : PLift ((gtest 234047160377184 119421838148925 || gBB 2 55 8373677 234047160377184 119421838148925) = true) := ⟨by decide +kernel⟩
private def H93 : PLift ((gtest 12404499529093056 6329357421893025 || gBB 2 55 157993 12404499529093056 6329357421893025) = true) := ⟨by decide +kernel⟩
private def E94 : PLift (eloop (gBB 2) 3 53 66072345915159 29102304 15134925 95 22164361129 22590598843 = true) := ⟨by decide +kernel⟩
private def T95 : PLift (qloop (gBB 2) 3 99972 101 66072345915159 29102304 15134925 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 2) 3 66072345915159 29102304 15134925 17 67 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 2) 3 66072345915159 29102304 15134925 6 55 = true) := ⟨by decide +kernel⟩
private def S98 : PLift (segQ (gBB 2) 3 66072345915159 29102304 15134925 2 49 = true) := ⟨by decide +kernel⟩
private def S99 : PLift (segQ (gBB 2) 3 66072345915159 29102304 15134925 1 45 = true) := ⟨by decide +kernel⟩
private lemma O100 : gBB 3 45 66072345915159 29102304 15134925 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 66072345915159 29102304 15134925 1 99999 45 S99.down (qloop_seg (gBB 2) 3 66072345915159 29102304 15134925 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 66072345915159) (num := 29102304) (den := 15134925) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 99) (pw := 47) (s := 48) H83.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 98) (pw := 2209) (s := 2257) H84.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 97) (pw := 103823) (s := 106080) H85.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 96) (pw := 4879681) (s := 4985761) H86.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 95) (pw := 229345007) (s := 234330768) H87.down E88.down)))))) (qloop_seg (gBB 2) 3 66072345915159 29102304 15134925 2 99996 49 S98.down (qloop_seg (gBB 2) 3 66072345915159 29102304 15134925 1 99995 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 66072345915159) (num := 29102304) (den := 15134925) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 99) (pw := 53) (s := 54) H89.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 98) (pw := 2809) (s := 2863) H90.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 97) (pw := 148877) (s := 151740) H91.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 96) (pw := 7890481) (s := 8042221) H92.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 66072345915159) (num := 29102304) (den := 15134925) (n := 95) (pw := 418195493) (s := 426237714) H93.down E94.down)))))) (qloop_seg (gBB 2) 3 66072345915159 29102304 15134925 6 99989 55 S97.down (qloop_seg (gBB 2) 3 66072345915159 29102304 15134925 17 99972 67 S96.down T95.down))))))

private def H101 : PLift ((gtest 60098903424 30587683425 || gBB 2 49 32692897533 60098903424 30587683425) = true) := ⟨by decide +kernel⟩
private def H102 : PLift ((gtest 2825900521416 1437621120975 || gBB 2 49 695593564 2825900521416 1437621120975) = true) := ⟨by decide +kernel⟩
private def H103 : PLift ((gtest 132818576567040 67568192685825 || gBB 2 49 14799863 132818576567040 67568192685825) = true) := ⟨by decide +kernel⟩
private def H104 : PLift ((gtest 6242474350711368 3175705056233775 || gBB 2 49 314890 6242474350711368 3175705056233775) = true) := ⟨by decide +kernel⟩
private def E105 : PLift (eloop (gBB 2) 3 47 1536566184073 1252060488 650801775 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T106 : PLift (qloop (gBB 2) 3 99972 101 1536566184073 1252060488 650801775 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 2) 3 1536566184073 1252060488 650801775 20 61 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 2) 3 1536566184073 1252060488 650801775 6 49 = true) := ⟨by decide +kernel⟩
private def S109 : PLift (segQ (gBB 2) 3 1536566184073 1252060488 650801775 1 45 = true) := ⟨by decide +kernel⟩
private lemma O110 : gBB 3 45 1536566184073 1252060488 650801775 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 1536566184073 1252060488 650801775 1 99999 45 S109.down (qloop_seg (gBB 2) 3 1536566184073 1252060488 650801775 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1536566184073) (num := 1252060488) (den := 650801775) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1536566184073) (num := 1252060488) (den := 650801775) (n := 99) (pw := 47) (s := 48) H101.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1536566184073) (num := 1252060488) (den := 650801775) (n := 98) (pw := 2209) (s := 2257) H102.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1536566184073) (num := 1252060488) (den := 650801775) (n := 97) (pw := 103823) (s := 106080) H103.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1536566184073) (num := 1252060488) (den := 650801775) (n := 96) (pw := 4879681) (s := 4985761) H104.down E105.down))))) (qloop_seg (gBB 2) 3 1536566184073 1252060488 650801775 6 99992 49 S108.down (qloop_seg (gBB 2) 3 1536566184073 1252060488 650801775 20 99972 61 S107.down T106.down))))

private def C111 : PLift (caseOK 2 1 2 43 3 = true) := ⟨by decide +kernel⟩
private def C112 : PLift (caseOK 2 1 2 43 4 = true) := ⟨by decide +kernel⟩
private def C113 : PLift (caseOK 2 1 2 43 5 = true) := ⟨by decide +kernel⟩
private def C114 : PLift (caseOK 2 1 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH115 : qsR 2 1 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O100)
    · exact (caseOK_of (q := 43) (e := 2) O110)
    · exact C111.down
    · exact C112.down
    · exact C113.down
    · exact C114.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 2 1 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS116 : PLift (qsR 2 1 2 45 16 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 2 1 2 = true) := ⟨box_of (qs_cutA 19 (qs_split 39 1 18 QS25.down (qs_split 41 1 17 QH82 (qs_split 43 1 16 QH115 QS116.down))) (by decide +kernel))⟩

private def QS118 : PLift (qsR 2 1 3 39 2 = true) := ⟨by decide +kernel⟩
private def QS119 : PLift (qsR 2 1 3 43 18 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 2 1 3 = true) := ⟨box_of (qs_cutA 20 (qs_split 39 2 18 QS118.down QS119.down) (by decide +kernel))⟩

private def QS121 : PLift (qsR 2 1 4 39 1 = true) := ⟨by decide +kernel⟩
private def H122 : PLift ((gtest 441313295808 224012024925 || gBB 2 45 4464046072 441313295808 224012024925) = true) := ⟨by decide +kernel⟩
private def H123 : PLift ((gtest 18986501567376 9632517071775 || gBB 2 45 103815024 18986501567376 9632517071775) = true) := ⟨by decide +kernel⟩
private def H124 : PLift ((gtest 816429597244800 414198234086325 || gBB 2 45 2414302 816429597244800 414198234086325) = true) := ⟨by decide +kernel⟩
private def E125 : PLift (eloop (gBB 2) 3 43 191953981106 10029847632 5209581975 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T126 : PLift (qloop (gBB 2) 3 99970 103 191953981106 10029847632 5209581975 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 2) 3 191953981106 10029847632 5209581975 21 61 = true) := ⟨by decide +kernel⟩
private def S128 : PLift (segQ (gBB 2) 3 191953981106 10029847632 5209581975 4 53 = true) := ⟨by decide +kernel⟩
private def S129 : PLift (segQ (gBB 2) 3 191953981106 10029847632 5209581975 4 45 = true) := ⟨by decide +kernel⟩
private lemma O130 : gBB 3 43 191953981106 10029847632 5209581975 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 191953981106 10029847632 5209581975 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 191953981106) (num := 10029847632) (den := 5209581975) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 191953981106) (num := 10029847632) (den := 5209581975) (n := 99) (pw := 43) (s := 44) H122.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 191953981106) (num := 10029847632) (den := 5209581975) (n := 98) (pw := 1849) (s := 1893) H123.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 191953981106) (num := 10029847632) (den := 5209581975) (n := 97) (pw := 79507) (s := 81400) H124.down E125.down)))) (qloop_seg (gBB 2) 3 191953981106 10029847632 5209581975 4 99995 45 S129.down (qloop_seg (gBB 2) 3 191953981106 10029847632 5209581975 4 99991 53 S128.down (qloop_seg (gBB 2) 3 191953981106 10029847632 5209581975 21 99970 61 S127.down T126.down))))

private def T131 : PLift (qloop (gBB 2) 3 99969 105 4681804417 411462558808 213592860975 = true) := ⟨by decide +kernel⟩
private def S132 : PLift (segQ (gBB 2) 3 4681804417 411462558808 213592860975 22 61 = true) := ⟨by decide +kernel⟩
private def S133 : PLift (segQ (gBB 2) 3 4681804417 411462558808 213592860975 9 43 = true) := ⟨by decide +kernel⟩
private lemma O134 : gBB 3 43 4681804417 411462558808 213592860975 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 4681804417 411462558808 213592860975 9 99991 43 S133.down (qloop_seg (gBB 2) 3 4681804417 411462558808 213592860975 22 99969 61 S132.down T131.down))

private def C135 : PLift (caseOK 2 1 4 41 3 = true) := ⟨by decide +kernel⟩
private def C136 : PLift (caseOK 2 1 4 41 4 = true) := ⟨by decide +kernel⟩
private def C137 : PLift (caseOK 2 1 4 41 5 = true) := ⟨by decide +kernel⟩
private def C138 : PLift (caseOK 2 1 4 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH139 : qsR 2 1 4 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 4 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O130)
    · exact (caseOK_of (q := 41) (e := 2) O134)
    · exact C135.down
    · exact C136.down
    · exact C137.down
    · exact C138.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 1 4 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T140 : PLift (qloop (gBB 2) 3 99972 101 183025888961 10507459424 5463707925 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 2) 3 183025888961 10507459424 5463707925 17 67 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 2) 3 183025888961 10507459424 5463707925 7 53 = true) := ⟨by decide +kernel⟩
private def S143 : PLift (segQ (gBB 2) 3 183025888961 10507459424 5463707925 4 45 = true) := ⟨by decide +kernel⟩
private lemma O144 : gBB 3 45 183025888961 10507459424 5463707925 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 183025888961 10507459424 5463707925 4 99996 45 S143.down (qloop_seg (gBB 2) 3 183025888961 10507459424 5463707925 7 99989 53 S142.down (qloop_seg (gBB 2) 3 183025888961 10507459424 5463707925 17 99972 67 S141.down T140.down)))

private def C145 : PLift (caseOK 2 1 4 43 2 = true) := ⟨by decide +kernel⟩
private def C146 : PLift (caseOK 2 1 4 43 3 = true) := ⟨by decide +kernel⟩
private def C147 : PLift (caseOK 2 1 4 43 4 = true) := ⟨by decide +kernel⟩
private def C148 : PLift (caseOK 2 1 4 43 5 = true) := ⟨by decide +kernel⟩
private def C149 : PLift (caseOK 2 1 4 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH150 : qsR 2 1 4 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 4 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O144)
    · exact C145.down
    · exact C146.down
    · exact C147.down
    · exact C148.down
    · exact C149.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 2 1 4 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS151 : PLift (qsR 2 1 4 45 17 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 2 1 4 = true) := ⟨box_of (qs_cutA 20 (qs_split 39 1 19 QS121.down (qs_split 41 1 18 QH139 (qs_split 43 1 17 QH150 QS151.down))) (by decide +kernel))⟩

private def X4 : PLift (boxOK 2 1 5 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def QS153 : PLift (qsR 2 1 6 39 2 = true) := ⟨by decide +kernel⟩
private def QS154 : PLift (qsR 2 1 6 43 18 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 2 1 6 = true) := ⟨box_of (qs_cutA 20 (qs_split 39 2 18 QS153.down QS154.down) (by decide +kernel))⟩

private def X6 : PLift (boxOK 2 1 7 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 2 2 1 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def QS156 : PLift (qsR 2 2 2 39 1 = true) := ⟨by decide +kernel⟩
private def T157 : PLift (qloop (gBB 1) 2 99898 307 123963125544 15977164896 8066915025 = true) := ⟨by decide +kernel⟩
private def S158 : PLift (segQ (gBB 1) 2 123963125544 15977164896 8066915025 57 193 = true) := ⟨by decide +kernel⟩
private def S159 : PLift (segQ (gBB 1) 2 123963125544 15977164896 8066915025 45 103 = true) := ⟨by decide +kernel⟩
private lemma O160 : gBB 2 45 123963125544 15977164896 8066915025 = true :=
  gBB_succ (k := 1) (J := 103) (by decide +kernel) (qloop_seg (gBB 1) 2 123963125544 15977164896 8066915025 45 99955 103 S159.down (qloop_seg (gBB 1) 2 123963125544 15977164896 8066915025 57 99898 193 S158.down T157.down))

private def H161 : PLift ((gtest 687381207912 346877346075 || gBB 2 45 2882863384 687381207912 346877346075) = true) := ⟨by decide +kernel⟩
private def H162 : PLift ((gtest 29557755057600 14915725881225 || gBB 2 45 67043334 29557755057600 14915725881225) = true) := ⟨by decide +kernel⟩
private def H163 : PLift ((gtest 1270983830594184 641376212892675 || gBB 2 45 1559147 1270983830594184 641376212892675) = true) := ⟨by decide +kernel⟩
private def E164 : PLift (eloop (gBB 2) 3 43 5330414398408 363117384 187602675 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T165 : PLift (qloop (gBB 1) 2 99915 257 113413072306 17429634432 8817325725 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 1) 2 113413072306 17429634432 8817325725 32 193 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 1) 2 113413072306 17429634432 8817325725 53 87 = true) := ⟨by decide +kernel⟩
private lemma O168 : gBB 2 49 113413072306 17429634432 8817325725 = true :=
  gBB_succ (k := 1) (J := 87) (by decide +kernel) (qloop_seg (gBB 1) 2 113413072306 17429634432 8817325725 53 99947 87 S167.down (qloop_seg (gBB 1) 2 113413072306 17429634432 8817325725 32 99915 193 S166.down T165.down))

private def H169 : PLift ((gtest 819555935688 414414309075 || gBB 2 49 2413044091 819555935688 414414309075) = true) := ⟨by decide +kernel⟩
private def H170 : PLift ((gtest 38519492094720 19477472526525 || gBB 2 49 51341363 38519492094720 19477472526525) = true) := ⟨by decide +kernel⟩
private def H171 : PLift ((gtest 1810416491569224 915441208746675 || gBB 2 49 1092369 1810416491569224 915441208746675) = true) := ⟨by decide +kernel⟩
private def E172 : PLift (eloop (gBB 2) 3 47 5330414398408 363117384 187602675 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T173 : PLift (qloop (gBB 0) 1 92748 29009 1416533191 1411800388992 705948866025 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 0) 1 1416533191 1411800388992 705948866025 592 27825 = true) := ⟨by decide +kernel⟩
private def S175 : PLift (segQ (gBB 0) 1 1416533191 1411800388992 705948866025 6660 14505 = true) := ⟨by decide +kernel⟩
private lemma O176 : gBB 1 73 1416533191 1411800388992 705948866025 = true :=
  gBB_succ (k := 0) (J := 14505) (by decide +kernel) (qloop_seg (gBB 0) 1 1416533191 1411800388992 705948866025 6660 93340 14505 S175.down (qloop_seg (gBB 0) 1 1416533191 1411800388992 705948866025 592 92748 27825 S174.down T173.down))

private def H177 : PLift ((gtest 100257435957168 50122369487775 || gBB 1 73 19951171 100257435957168 50122369487775) = true) := ⟨by decide +kernel⟩
private def H178 : PLift ((gtest 7118297561297664 3558688233632025 || gBB 1 73 281002 7118297561297664 3558688233632025) = true) := ⟨by decide +kernel⟩
private def E179 : PLift (eloop (gBB 1) 2 71 100573856573 19608338736 9942941775 97 25411681 25774705 = true) := ⟨by decide +kernel⟩
private def T180 : PLift (qloop (gBB 1) 2 99929 213 100573856573 19608338736 9942941775 = true) := ⟨by decide +kernel⟩
private def S181 : PLift (segQ (gBB 1) 2 100573856573 19608338736 9942941775 70 73 = true) := ⟨by decide +kernel⟩
private lemma O182 : gBB 2 55 100573856573 19608338736 9942941775 = true :=
  gBB_succ (k := 1) (J := 71) (by decide +kernel) (qloop_seg (gBB 1) 2 100573856573 19608338736 9942941775 1 99999 71 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 100573856573) (num := 19608338736) (den := 9942941775) (q := 71) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 71) (cap := 100573856573) (num := 19608338736) (den := 9942941775) (n := 99) (pw := 71) (s := 72) (rec_ok (a := gtest 1411800388992 705948866025) O176) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 71) (cap := 100573856573) (num := 19608338736) (den := 9942941775) (n := 98) (pw := 5041) (s := 5113) H177.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 71) (cap := 100573856573) (num := 19608338736) (den := 9942941775) (n := 97) (pw := 357911) (s := 363024) H178.down E179.down)))) (qloop_seg (gBB 1) 2 100573856573 19608338736 9942941775 70 99929 73 S181.down T180.down))

private def H183 : PLift ((gtest 1039605070392 526975914075 || gBB 2 55 1897619935 1039605070392 526975914075) = true) := ⟨by decide +kernel⟩
private def H184 : PLift ((gtest 55099431848160 27929723445975 || gBB 2 55 35804149 55099431848160 27929723445975) = true) := ⟨by decide +kernel⟩
private def H185 : PLift ((gtest 2920270251069864 1480275342636675 || gBB 2 55 675549 2920270251069864 1480275342636675) = true) := ⟨by decide +kernel⟩
private def E186 : PLift (eloop (gBB 2) 3 53 5330414398408 363117384 187602675 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T187 : PLift (qloop (gBB 2) 3 99961 121 5330414398408 363117384 187602675 = true) := ⟨by decide +kernel⟩
private def S188 : PLift (segQ (gBB 2) 3 5330414398408 363117384 187602675 24 73 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 2) 3 5330414398408 363117384 187602675 1 71 = true) := ⟨by decide +kernel⟩
private def S190 : PLift (segQ (gBB 2) 3 5330414398408 363117384 187602675 2 67 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 2) 3 5330414398408 363117384 187602675 6 55 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 2) 3 5330414398408 363117384 187602675 2 49 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 2) 3 5330414398408 363117384 187602675 1 45 = true) := ⟨by decide +kernel⟩
private lemma O194 : gBB 3 43 5330414398408 363117384 187602675 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5330414398408) (num := 363117384) (den := 187602675) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 15977164896 8066915025) O160) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 98) (pw := 1849) (s := 1893) H161.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 97) (pw := 79507) (s := 81400) H162.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 96) (pw := 3418801) (s := 3500201) H163.down E164.down))))) (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 1 99998 45 S193.down (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5330414398408) (num := 363117384) (den := 187602675) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 17429634432 8817325725) O168) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 98) (pw := 2209) (s := 2257) H169.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 97) (pw := 103823) (s := 106080) H170.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 96) (pw := 4879681) (s := 4985761) H171.down E172.down))))) (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 2 99995 49 S192.down (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 1 99994 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5330414398408) (num := 363117384) (den := 187602675) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 19608338736 9942941775) O182) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 98) (pw := 2809) (s := 2863) H183.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 97) (pw := 148877) (s := 151740) H184.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5330414398408) (num := 363117384) (den := 187602675) (n := 96) (pw := 7890481) (s := 8042221) H185.down E186.down))))) (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 6 99988 55 S191.down (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 2 99986 67 S190.down (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 1 99985 71 S189.down (qloop_seg (gBB 2) 3 5330414398408 363117384 187602675 24 99961 73 S188.down T187.down)))))))))

private def T195 : PLift (qloop (gBB 2) 3 99960 123 130010107278 14896458396 7691709675 = true) := ⟨by decide +kernel⟩
private def S196 : PLift (segQ (gBB 2) 3 130010107278 14896458396 7691709675 25 73 = true) := ⟨by decide +kernel⟩
private def S197 : PLift (segQ (gBB 2) 3 130010107278 14896458396 7691709675 3 67 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 2) 3 130010107278 14896458396 7691709675 7 53 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 2) 3 130010107278 14896458396 7691709675 3 47 = true) := ⟨by decide +kernel⟩
private def S200 : PLift (segQ (gBB 2) 3 130010107278 14896458396 7691709675 2 43 = true) := ⟨by decide +kernel⟩
private lemma O201 : gBB 3 43 130010107278 14896458396 7691709675 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 130010107278 14896458396 7691709675 2 99998 43 S200.down (qloop_seg (gBB 2) 3 130010107278 14896458396 7691709675 3 99995 47 S199.down (qloop_seg (gBB 2) 3 130010107278 14896458396 7691709675 7 99988 53 S198.down (qloop_seg (gBB 2) 3 130010107278 14896458396 7691709675 3 99985 67 S197.down (qloop_seg (gBB 2) 3 130010107278 14896458396 7691709675 25 99960 73 S196.down T195.down)))))

private def T202 : PLift (qloop (gBB 2) 3 99960 123 3170978226 610763439888 315360096675 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 2) 3 3170978226 610763439888 315360096675 28 67 = true) := ⟨by decide +kernel⟩
private def S204 : PLift (segQ (gBB 2) 3 3170978226 610763439888 315360096675 12 43 = true) := ⟨by decide +kernel⟩
private lemma O205 : gBB 3 43 3170978226 610763439888 315360096675 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 3170978226 610763439888 315360096675 12 99988 43 S204.down (qloop_seg (gBB 2) 3 3170978226 610763439888 315360096675 28 99960 67 S203.down T202.down))

private def C206 : PLift (caseOK 2 2 2 41 4 = true) := ⟨by decide +kernel⟩
private def C207 : PLift (caseOK 2 2 2 41 5 = true) := ⟨by decide +kernel⟩
private def C208 : PLift (caseOK 2 2 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH209 : qsR 2 2 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 2 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O194)
    · exact (caseOK_of (q := 41) (e := 2) O201)
    · exact (caseOK_of (q := 41) (e := 3) O205)
    · exact C206.down
    · exact C207.down
    · exact C208.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 2 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H210 : PLift ((gtest 18259617024 9247439175 || gBB 2 49 108138045687 18259617024 9247439175) = true) := ⟨by decide +kernel⟩
private def H211 : PLift ((gtest 858582408816 434629641225 || gBB 2 49 2300809482 858582408816 434629641225) = true) := ⟨by decide +kernel⟩
private def H212 : PLift ((gtest 40353753623040 20427593137575 || gBB 2 49 48953393 40353753623040 20427593137575) = true) := ⟨by decide +kernel⟩
private def H213 : PLift ((gtest 1896626800691568 960096877466025 || gBB 2 49 1041561 1896626800691568 960096877466025) = true) := ⟨by decide +kernel⟩
private def E214 : PLift (eloop (gBB 2) 3 47 5082488147319 380408688 196754025 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T215 : PLift (qloop (gBB 1) 2 99935 197 95896002779 20542069152 10427963325 = true) := ⟨by decide +kernel⟩
private def S216 : PLift (segQ (gBB 1) 2 95896002779 20542069152 10427963325 30 137 = true) := ⟨by decide +kernel⟩
private def S217 : PLift (segQ (gBB 1) 2 95896002779 20542069152 10427963325 35 67 = true) := ⟨by decide +kernel⟩
private lemma O218 : gBB 2 55 95896002779 20542069152 10427963325 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 95896002779 20542069152 10427963325 35 99965 67 S217.down (qloop_seg (gBB 1) 2 95896002779 20542069152 10427963325 30 99935 137 S216.down T215.down))

private def H219 : PLift ((gtest 1089110073744 552682056225 || gBB 2 55 1809358543 1089110073744 552682056225) = true) := ⟨by decide +kernel⟩
private def H220 : PLift ((gtest 57723214317120 29292148979925 || gBB 2 55 34138840 57723214317120 29292148979925) = true) := ⟨by decide +kernel⟩
private def H221 : PLift ((gtest 3059330739216048 1552483895936025 || gBB 2 55 644129 3059330739216048 1552483895936025) = true) := ⟨by decide +kernel⟩
private def E222 : PLift (eloop (gBB 2) 3 53 5082488147319 380408688 196754025 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T223 : PLift (qloop (gBB 2) 3 99964 117 5082488147319 380408688 196754025 = true) := ⟨by decide +kernel⟩
private def S224 : PLift (segQ (gBB 2) 3 5082488147319 380408688 196754025 14 89 = true) := ⟨by decide +kernel⟩
private def S225 : PLift (segQ (gBB 2) 3 5082488147319 380408688 196754025 9 71 = true) := ⟨by decide +kernel⟩
private def S226 : PLift (segQ (gBB 2) 3 5082488147319 380408688 196754025 2 67 = true) := ⟨by decide +kernel⟩
private def S227 : PLift (segQ (gBB 2) 3 5082488147319 380408688 196754025 6 55 = true) := ⟨by decide +kernel⟩
private def S228 : PLift (segQ (gBB 2) 3 5082488147319 380408688 196754025 2 49 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 2) 3 5082488147319 380408688 196754025 1 45 = true) := ⟨by decide +kernel⟩
private lemma O230 : gBB 3 45 5082488147319 380408688 196754025 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 1 99999 45 S229.down (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5082488147319) (num := 380408688) (den := 196754025) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 99) (pw := 47) (s := 48) H210.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 98) (pw := 2209) (s := 2257) H211.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 97) (pw := 103823) (s := 106080) H212.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 96) (pw := 4879681) (s := 4985761) H213.down E214.down))))) (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 2 99996 49 S228.down (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 1 99995 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5082488147319) (num := 380408688) (den := 196754025) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 20542069152 10427963325) O218) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 98) (pw := 2809) (s := 2863) H219.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 97) (pw := 148877) (s := 151740) H220.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 5082488147319) (num := 380408688) (den := 196754025) (n := 96) (pw := 7890481) (s := 8042221) H221.down E222.down))))) (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 6 99989 55 S227.down (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 2 99987 67 S226.down (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 9 99978 71 S225.down (qloop_seg (gBB 2) 3 5082488147319 380408688 196754025 14 99964 89 S224.down T223.down))))))))

private def H231 : PLift ((gtest 785578523328 397639884525 || gBB 2 49 2514838271 785578523328 397639884525) = true) := ⟨by decide +kernel⟩
private def H232 : PLift ((gtest 36938556815652 18689074572675 || gBB 2 49 53507197 36938556815652 18689074572675) = true) := ⟨by decide +kernel⟩
private def H233 : PLift ((gtest 1736128536554880 878386504915725 || gBB 2 49 1138451 1736128536554880 878386504915725) = true) := ⟨by decide +kernel⟩
private def E234 : PLift (eloop (gBB 2) 3 47 118197398774 16366219236 8460423075 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T235 : PLift (qloop (gBB 2) 3 99963 119 118197398774 16366219236 8460423075 = true) := ⟨by decide +kernel⟩
private def S236 : PLift (segQ (gBB 2) 3 118197398774 16366219236 8460423075 23 73 = true) := ⟨by decide +kernel⟩
private def S237 : PLift (segQ (gBB 2) 3 118197398774 16366219236 8460423075 7 59 = true) := ⟨by decide +kernel⟩
private def S238 : PLift (segQ (gBB 2) 3 118197398774 16366219236 8460423075 5 49 = true) := ⟨by decide +kernel⟩
private def S239 : PLift (segQ (gBB 2) 3 118197398774 16366219236 8460423075 1 45 = true) := ⟨by decide +kernel⟩
private lemma O240 : gBB 3 45 118197398774 16366219236 8460423075 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 118197398774 16366219236 8460423075 1 99999 45 S239.down (qloop_seg (gBB 2) 3 118197398774 16366219236 8460423075 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 118197398774) (num := 16366219236) (den := 8460423075) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 118197398774) (num := 16366219236) (den := 8460423075) (n := 99) (pw := 47) (s := 48) H231.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 118197398774) (num := 16366219236) (den := 8460423075) (n := 98) (pw := 2209) (s := 2257) H232.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 118197398774) (num := 16366219236) (den := 8460423075) (n := 97) (pw := 103823) (s := 106080) H233.down E234.down)))) (qloop_seg (gBB 2) 3 118197398774 16366219236 8460423075 5 99993 49 S238.down (qloop_seg (gBB 2) 3 118197398774 16366219236 8460423075 7 99986 59 S237.down (qloop_seg (gBB 2) 3 118197398774 16366219236 8460423075 23 99963 73 S236.down T235.down)))))

private def C241 : PLift (caseOK 2 2 2 43 3 = true) := ⟨by decide +kernel⟩
private def C242 : PLift (caseOK 2 2 2 43 4 = true) := ⟨by decide +kernel⟩
private def C243 : PLift (caseOK 2 2 2 43 5 = true) := ⟨by decide +kernel⟩
private def C244 : PLift (caseOK 2 2 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH245 : qsR 2 2 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 2 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O230)
    · exact (caseOK_of (q := 43) (e := 2) O240)
    · exact C241.down
    · exact C242.down
    · exact C243.down
    · exact C244.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 2 2 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS246 : PLift (qsR 2 2 2 45 20 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 2 2 = true) := ⟨box_of (qs_cutA 23 (qs_split 39 1 22 QS156.down (qs_split 41 1 21 QH209 (qs_split 43 1 20 QH245 QS246.down))) (by decide +kernel))⟩

private def X9 : PLift (boxOK 2 2 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def QS248 : PLift (qsR 2 2 4 39 1 = true) := ⟨by decide +kernel⟩
private def T249 : PLift (qloop (gBB 2) 3 99961 121 14765690854 131104436904 67724565675 = true) := ⟨by decide +kernel⟩
private def S250 : PLift (segQ (gBB 2) 3 14765690854 131104436904 67724565675 10 101 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 2) 3 14765690854 131104436904 67724565675 24 53 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 2) 3 14765690854 131104436904 67724565675 5 43 = true) := ⟨by decide +kernel⟩
private lemma O253 : gBB 3 43 14765690854 131104436904 67724565675 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 14765690854 131104436904 67724565675 5 99995 43 S252.down (qloop_seg (gBB 2) 3 14765690854 131104436904 67724565675 24 99971 53 S251.down (qloop_seg (gBB 2) 3 14765690854 131104436904 67724565675 10 99961 101 S250.down T249.down)))

private def C254 : PLift (caseOK 2 2 4 41 2 = true) := ⟨by decide +kernel⟩
private def C255 : PLift (caseOK 2 2 4 41 3 = true) := ⟨by decide +kernel⟩
private def C256 : PLift (caseOK 2 2 4 41 4 = true) := ⟨by decide +kernel⟩
private def C257 : PLift (caseOK 2 2 4 41 5 = true) := ⟨by decide +kernel⟩
private def C258 : PLift (caseOK 2 2 4 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH259 : qsR 2 2 4 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 2 4 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O253)
    · exact C254.down
    · exact C255.down
    · exact C256.down
    · exact C257.down
    · exact C258.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 2 4 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T260 : PLift (qloop (gBB 2) 3 99964 117 14078914535 137347505328 71028203025 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 2) 3 14078914535 137347505328 71028203025 25 67 = true) := ⟨by decide +kernel⟩
private def S262 : PLift (segQ (gBB 2) 3 14078914535 137347505328 71028203025 11 45 = true) := ⟨by decide +kernel⟩
private lemma O263 : gBB 3 45 14078914535 137347505328 71028203025 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 14078914535 137347505328 71028203025 11 99989 45 S262.down (qloop_seg (gBB 2) 3 14078914535 137347505328 71028203025 25 99964 67 S261.down T260.down))

private def C264 : PLift (caseOK 2 2 4 43 2 = true) := ⟨by decide +kernel⟩
private def C265 : PLift (caseOK 2 2 4 43 3 = true) := ⟨by decide +kernel⟩
private def C266 : PLift (caseOK 2 2 4 43 4 = true) := ⟨by decide +kernel⟩
private def C267 : PLift (caseOK 2 2 4 43 5 = true) := ⟨by decide +kernel⟩
private def C268 : PLift (caseOK 2 2 4 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH269 : qsR 2 2 4 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 2 4 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O263)
    · exact C264.down
    · exact C265.down
    · exact C266.down
    · exact C267.down
    · exact C268.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 2 2 4 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS270 : PLift (qsR 2 2 4 45 20 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 2 2 4 = true) := ⟨box_of (qs_cutA 23 (qs_split 39 1 22 QS248.down (qs_split 41 1 21 QH259 (qs_split 43 1 20 QH269 QS270.down))) (by decide +kernel))⟩

private def X11 : PLift (boxOK 2 2 5 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 2 2 6 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 2 3 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 2 3 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 2 3 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 2 3 4 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 2 3 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def QS272 : PLift (qsR 2 4 1 39 2 = true) := ⟨by decide +kernel⟩
private def QS273 : PLift (qsR 2 4 1 43 20 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 2 4 1 = true) := ⟨box_of (qs_cutA 22 (qs_split 39 2 20 QS272.down QS273.down) (by decide +kernel))⟩

private def QS275 : PLift (qsR 2 4 2 39 1 = true) := ⟨by decide +kernel⟩
private def T276 : PLift (qloop (gBB 2) 3 99960 123 31540913600 61394617368 31704852075 = true) := ⟨by decide +kernel⟩
private def S277 : PLift (segQ (gBB 2) 3 31540913600 61394617368 31704852075 26 71 = true) := ⟨by decide +kernel⟩
private def S278 : PLift (segQ (gBB 2) 3 31540913600 61394617368 31704852075 6 59 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 2) 3 31540913600 61394617368 31704852075 6 47 = true) := ⟨by decide +kernel⟩
private def S280 : PLift (segQ (gBB 2) 3 31540913600 61394617368 31704852075 2 43 = true) := ⟨by decide +kernel⟩
private lemma O281 : gBB 3 43 31540913600 61394617368 31704852075 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 31540913600 61394617368 31704852075 2 99998 43 S280.down (qloop_seg (gBB 2) 3 31540913600 61394617368 31704852075 6 99992 47 S279.down (qloop_seg (gBB 2) 3 31540913600 61394617368 31704852075 6 99986 59 S278.down (qloop_seg (gBB 2) 3 31540913600 61394617368 31704852075 26 99960 71 S277.down T276.down))))

private def C282 : PLift (caseOK 2 4 2 41 2 = true) := ⟨by decide +kernel⟩
private def C283 : PLift (caseOK 2 4 2 41 3 = true) := ⟨by decide +kernel⟩
private def C284 : PLift (caseOK 2 4 2 41 4 = true) := ⟨by decide +kernel⟩
private def C285 : PLift (caseOK 2 4 2 41 5 = true) := ⟨by decide +kernel⟩
private def C286 : PLift (caseOK 2 4 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH287 : qsR 2 4 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 4 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O281)
    · exact C282.down
    · exact C283.down
    · exact C284.down
    · exact C285.down
    · exact C286.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 4 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T288 : PLift (qloop (gBB 2) 3 99963 119 30073894362 64318170576 33251430225 = true) := ⟨by decide +kernel⟩
private def S289 : PLift (segQ (gBB 2) 3 30073894362 64318170576 33251430225 23 73 = true) := ⟨by decide +kernel⟩
private def S290 : PLift (segQ (gBB 2) 3 30073894362 64318170576 33251430225 6 61 = true) := ⟨by decide +kernel⟩
private def S291 : PLift (segQ (gBB 2) 3 30073894362 64318170576 33251430225 4 53 = true) := ⟨by decide +kernel⟩
private def S292 : PLift (segQ (gBB 2) 3 30073894362 64318170576 33251430225 4 45 = true) := ⟨by decide +kernel⟩
private lemma O293 : gBB 3 45 30073894362 64318170576 33251430225 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 30073894362 64318170576 33251430225 4 99996 45 S292.down (qloop_seg (gBB 2) 3 30073894362 64318170576 33251430225 4 99992 53 S291.down (qloop_seg (gBB 2) 3 30073894362 64318170576 33251430225 6 99986 61 S290.down (qloop_seg (gBB 2) 3 30073894362 64318170576 33251430225 23 99963 73 S289.down T288.down))))

private def C294 : PLift (caseOK 2 4 2 43 2 = true) := ⟨by decide +kernel⟩
private def C295 : PLift (caseOK 2 4 2 43 3 = true) := ⟨by decide +kernel⟩
private def C296 : PLift (caseOK 2 4 2 43 4 = true) := ⟨by decide +kernel⟩
private def C297 : PLift (caseOK 2 4 2 43 5 = true) := ⟨by decide +kernel⟩
private def C298 : PLift (caseOK 2 4 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH299 : qsR 2 4 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 4 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O293)
    · exact C294.down
    · exact C295.down
    · exact C296.down
    · exact C297.down
    · exact C298.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 2 4 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS300 : PLift (qsR 2 4 2 45 21 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 2 4 2 = true) := ⟨box_of (qs_cutA 24 (qs_split 39 1 23 QS275.down (qs_split 41 1 22 QH287 (qs_split 43 1 21 QH299 QS300.down))) (by decide +kernel))⟩

private def X20 : PLift (boxOK 2 4 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 2 4 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 2 4 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 2 5 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def QS302 : PLift (qsR 2 5 2 39 1 = true) := ⟨by decide +kernel⟩
private def T303 : PLift (qloop (gBB 2) 3 99960 123 2426224123 798132010032 412163076975 = true) := ⟨by decide +kernel⟩
private def S304 : PLift (segQ (gBB 2) 3 2426224123 798132010032 412163076975 26 71 = true) := ⟨by decide +kernel⟩
private def S305 : PLift (segQ (gBB 2) 3 2426224123 798132010032 412163076975 14 43 = true) := ⟨by decide +kernel⟩
private lemma O306 : gBB 3 43 2426224123 798132010032 412163076975 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 2426224123 798132010032 412163076975 14 99986 43 S305.down (qloop_seg (gBB 2) 3 2426224123 798132010032 412163076975 26 99960 71 S304.down T303.down))

private def C307 : PLift (caseOK 2 5 2 41 2 = true) := ⟨by decide +kernel⟩
private def C308 : PLift (caseOK 2 5 2 41 3 = true) := ⟨by decide +kernel⟩
private def C309 : PLift (caseOK 2 5 2 41 4 = true) := ⟨by decide +kernel⟩
private def C310 : PLift (caseOK 2 5 2 41 5 = true) := ⟨by decide +kernel⟩
private def C311 : PLift (caseOK 2 5 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH312 : qsR 2 5 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 5 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O306)
    · exact C307.down
    · exact C308.down
    · exact C309.down
    · exact C310.down
    · exact C311.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 2 5 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS313 : PLift (qsR 2 5 2 43 22 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 2 5 2 = true) := ⟨box_of (qs_cutA 24 (qs_split 39 1 23 QS302.down (qs_split 41 1 22 QH312 QS313.down)) (by decide +kernel))⟩

private def X25 : PLift (boxOK 2 5 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 2 5 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 2 6 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 2 6 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 2 6 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 2 7 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 2 7 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 2 8 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 1 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 3 1 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 3 1 4 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 3 1 5 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 3 1 6 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 3 1 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 3 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 3 2 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 3 2 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 3 2 4 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 3 2 5 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 3 2 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 3 3 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 3 3 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 3 3 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 3 3 4 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 3 3 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 3 4 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 3 4 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 3 4 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 3 4 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 3 5 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 3 5 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 3 5 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 3 6 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 3 6 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 3 7 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 3 8 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS315 : PLift (qsR 4 1 1 39 1 = true) := ⟨by decide +kernel⟩
private def C316 : PLift (caseOK 4 1 1 41 1 = true) := ⟨by decide +kernel⟩
private def T317 : PLift (qloop (gBB 2) 3 99961 121 1284499859909 1507142560 778513125 = true) := ⟨by decide +kernel⟩
private def S318 : PLift (segQ (gBB 2) 3 1284499859909 1507142560 778513125 31 59 = true) := ⟨by decide +kernel⟩
private def S319 : PLift (segQ (gBB 2) 3 1284499859909 1507142560 778513125 8 43 = true) := ⟨by decide +kernel⟩
private lemma O320 : gBB 3 43 1284499859909 1507142560 778513125 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 1284499859909 1507142560 778513125 8 99992 43 S319.down (qloop_seg (gBB 2) 3 1284499859909 1507142560 778513125 31 99961 59 S318.down T317.down))

private def C321 : PLift (caseOK 4 1 1 41 3 = true) := ⟨by decide +kernel⟩
private def C322 : PLift (caseOK 4 1 1 41 4 = true) := ⟨by decide +kernel⟩
private def C323 : PLift (caseOK 4 1 1 41 5 = true) := ⟨by decide +kernel⟩
private def C324 : PLift (caseOK 4 1 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH325 : qsR 4 1 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C316.down
    · exact (caseOK_of (q := 41) (e := 2) O320)
    · exact C321.down
    · exact C322.down
    · exact C323.down
    · exact C324.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 1 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T326 : PLift (qloop (gBB 2) 3 99965 115 50214982895521 38487680 19914375 = true) := ⟨by decide +kernel⟩
private def S327 : PLift (segQ (gBB 2) 3 50214982895521 38487680 19914375 28 59 = true) := ⟨by decide +kernel⟩
private def S328 : PLift (segQ (gBB 2) 3 50214982895521 38487680 19914375 7 45 = true) := ⟨by decide +kernel⟩
private lemma O329 : gBB 3 45 50214982895521 38487680 19914375 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 50214982895521 38487680 19914375 7 99993 45 S328.down (qloop_seg (gBB 2) 3 50214982895521 38487680 19914375 28 99965 59 S327.down T326.down))

private def C330 : PLift (caseOK 4 1 1 43 2 = true) := ⟨by decide +kernel⟩
private def C331 : PLift (caseOK 4 1 1 43 3 = true) := ⟨by decide +kernel⟩
private def C332 : PLift (caseOK 4 1 1 43 4 = true) := ⟨by decide +kernel⟩
private def C333 : PLift (caseOK 4 1 1 43 5 = true) := ⟨by decide +kernel⟩
private def C334 : PLift (caseOK 4 1 1 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH335 : qsR 4 1 1 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 1 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O329)
    · exact C330.down
    · exact C331.down
    · exact C332.down
    · exact C333.down
    · exact C334.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 4 1 1 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS336 : PLift (qsR 4 1 1 45 20 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 4 1 1 = true) := ⟨box_of (qs_cutA 23 (qs_split 39 1 22 QS315.down (qs_split 41 1 21 QH325 (qs_split 43 1 20 QH335 QS336.down))) (by decide +kernel))⟩

private def QS338 : PLift (qsR 4 1 2 39 1 = true) := ⟨by decide +kernel⟩
private def T339 : PLift (qloop (gBB 1) 2 99867 399 64460825283 30793992768 15513298125 = true) := ⟨by decide +kernel⟩
private def S340 : PLift (segQ (gBB 1) 2 64460825283 30793992768 15513298125 58 283 = true) := ⟨by decide +kernel⟩
private def S341 : PLift (segQ (gBB 1) 2 64460825283 30793992768 15513298125 52 179 = true) := ⟨by decide +kernel⟩
private def S342 : PLift (segQ (gBB 1) 2 64460825283 30793992768 15513298125 23 133 = true) := ⟨by decide +kernel⟩
private lemma O343 : gBB 2 45 64460825283 30793992768 15513298125 = true :=
  gBB_succ (k := 1) (J := 133) (by decide +kernel) (qloop_seg (gBB 1) 2 64460825283 30793992768 15513298125 23 99977 133 S342.down (qloop_seg (gBB 1) 2 64460825283 30793992768 15513298125 52 99925 179 S341.down (qloop_seg (gBB 1) 2 64460825283 30793992768 15513298125 58 99867 283 S340.down T339.down)))

private def T344 : PLift (qloop (gBB 1) 2 99857 429 1499088960 1324841552496 667071819375 = true) := ⟨by decide +kernel⟩
private def S345 : PLift (segQ (gBB 1) 2 1499088960 1324841552496 667071819375 49 331 = true) := ⟨by decide +kernel⟩
private def S346 : PLift (segQ (gBB 1) 2 1499088960 1324841552496 667071819375 94 143 = true) := ⟨by decide +kernel⟩
private lemma O347 : gBB 2 45 1499088960 1324841552496 667071819375 = true :=
  gBB_succ (k := 1) (J := 143) (by decide +kernel) (qloop_seg (gBB 1) 2 1499088960 1324841552496 667071819375 94 99906 143 S346.down (qloop_seg (gBB 1) 2 1499088960 1324841552496 667071819375 49 99857 331 S345.down T344.down))

private def H348 : PLift ((gtest 56968886620800 28684088233125 || gBB 2 45 34862533 56968886620800 28684088233125) = true) := ⟨by decide +kernel⟩
private def H349 : PLift ((gtest 2449662824557872 1233415794024375 || gBB 2 45 810756 2449662824557872 1233415794024375) = true) := ⟨by decide +kernel⟩
private def E350 : PLift (eloop (gBB 2) 3 43 2771815487172 699863472 360774375 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T351 : PLift (qloop (gBB 1) 2 99895 317 58974797599 33593446656 16956395625 = true) := ⟨by decide +kernel⟩
private def S352 : PLift (segQ (gBB 1) 2 58974797599 33593446656 16956395625 80 157 = true) := ⟨by decide +kernel⟩
private def S353 : PLift (segQ (gBB 1) 2 58974797599 33593446656 16956395625 25 107 = true) := ⟨by decide +kernel⟩
private lemma O354 : gBB 2 49 58974797599 33593446656 16956395625 = true :=
  gBB_succ (k := 1) (J := 107) (by decide +kernel) (qloop_seg (gBB 1) 2 58974797599 33593446656 16956395625 25 99975 107 S353.down (qloop_seg (gBB 1) 2 58974797599 33593446656 16956395625 80 99895 157 S352.down T351.down))

private def H355 : PLift ((gtest 1579591856304 796950594375 || gBB 2 49 1254782927 1579591856304 796950594375) = true) := ⟨by decide +kernel⟩
private def H356 : PLift ((gtest 74241517109760 37456677935625 || gBB 2 49 26697509 74241517109760 37456677935625) = true) := ⟨by decide +kernel⟩
private def H357 : PLift ((gtest 3489352004022192 1760463862974375 || gBB 2 49 568032 3489352004022192 1760463862974375) = true) := ⟨by decide +kernel⟩
private def E358 : PLift (eloop (gBB 2) 3 47 2771815487172 699863472 360774375 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def H359 : PLift ((gtest 37792627488 19121041875 || gBB 2 55 52298405418 37792627488 19121041875) = true) := ⟨by decide +kernel⟩
private def H360 : PLift ((gtest 2003709120336 1013415219375 || gBB 2 55 986762366 2003709120336 1013415219375) = true) := ⟨by decide +kernel⟩
private def H361 : PLift ((gtest 106197283241280 53711006626875 || gBB 2 55 18618157 106197283241280 53711006626875) = true) := ⟨by decide +kernel⟩
private def H362 : PLift ((gtest 5628456711651312 2846683351224375 || gBB 2 55 351285 5628456711651312 2846683351224375) = true) := ⟨by decide +kernel⟩
private def E363 : PLift (eloop (gBB 2) 3 53 2771815487172 699863472 360774375 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T364 : PLift (qloop (gBB 2) 3 99957 129 2771815487172 699863472 360774375 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 16 97 = true) := ⟨by decide +kernel⟩
private def S366 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 12 73 = true) := ⟨by decide +kernel⟩
private def S367 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 3 67 = true) := ⟨by decide +kernel⟩
private def S368 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 3 61 = true) := ⟨by decide +kernel⟩
private def S369 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 3 55 = true) := ⟨by decide +kernel⟩
private def S370 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 2 49 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 2) 3 2771815487172 699863472 360774375 1 45 = true) := ⟨by decide +kernel⟩
private lemma O372 : gBB 3 43 2771815487172 699863472 360774375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2771815487172) (num := 699863472) (den := 360774375) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 30793992768 15513298125) O343) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 98) (pw := 1849) (s := 1893) (rec_ok (a := gtest 1324841552496 667071819375) O347) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 97) (pw := 79507) (s := 81400) H348.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 96) (pw := 3418801) (s := 3500201) H349.down E350.down))))) (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 1 99998 45 S371.down (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2771815487172) (num := 699863472) (den := 360774375) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 33593446656 16956395625) O354) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 98) (pw := 2209) (s := 2257) H355.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 97) (pw := 103823) (s := 106080) H356.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 96) (pw := 4879681) (s := 4985761) H357.down E358.down))))) (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 2 99995 49 S370.down (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 1 99994 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2771815487172) (num := 699863472) (den := 360774375) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 99) (pw := 53) (s := 54) H359.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 98) (pw := 2809) (s := 2863) H360.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 97) (pw := 148877) (s := 151740) H361.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2771815487172) (num := 699863472) (den := 360774375) (n := 96) (pw := 7890481) (s := 8042221) H362.down E363.down))))) (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 3 99991 55 S369.down (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 3 99988 61 S368.down (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 3 99985 67 S367.down (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 12 99973 73 S366.down (qloop_seg (gBB 2) 3 2771815487172 699863472 360774375 16 99957 97 S365.down T364.down))))))))))

private def T373 : PLift (qloop (gBB 1) 2 99857 431 1572215250 1263286893792 636045223125 = true) := ⟨by decide +kernel⟩
private def S374 : PLift (segQ (gBB 1) 2 1572215250 1263286893792 636045223125 57 317 = true) := ⟨by decide +kernel⟩
private def S375 : PLift (segQ (gBB 1) 2 1572215250 1263286893792 636045223125 86 145 = true) := ⟨by decide +kernel⟩
private lemma O376 : gBB 2 45 1572215250 1263286893792 636045223125 = true :=
  gBB_succ (k := 1) (J := 145) (by decide +kernel) (qloop_seg (gBB 1) 2 1572215250 1263286893792 636045223125 86 99914 145 S375.down (qloop_seg (gBB 1) 2 1572215250 1263286893792 636045223125 57 99857 317 S374.down T373.down))

private def H377 : PLift ((gtest 54350047498824 27349944594375 || gBB 2 45 36563145 54350047498824 27349944594375) = true) := ⟨by decide +kernel⟩
private def H378 : PLift ((gtest 2337080753515200 1176047617558125 || gBB 2 45 850305 2337080753515200 1176047617558125) = true) := ⟨by decide +kernel⟩
private def E379 : PLift (eloop (gBB 2) 3 43 67605255784 28711065768 14791749375 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T380 : PLift (qloop (gBB 2) 3 99955 133 67605255784 28711065768 14791749375 = true) := ⟨by decide +kernel⟩
private def S381 : PLift (segQ (gBB 2) 3 67605255784 28711065768 14791749375 30 73 = true) := ⟨by decide +kernel⟩
private def S382 : PLift (segQ (gBB 2) 3 67605255784 28711065768 14791749375 6 61 = true) := ⟨by decide +kernel⟩
private def S383 : PLift (segQ (gBB 2) 3 67605255784 28711065768 14791749375 4 53 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 2) 3 67605255784 28711065768 14791749375 4 45 = true) := ⟨by decide +kernel⟩
private lemma O385 : gBB 3 43 67605255784 28711065768 14791749375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 67605255784 28711065768 14791749375 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 67605255784) (num := 28711065768) (den := 14791749375) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 67605255784) (num := 28711065768) (den := 14791749375) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 1263286893792 636045223125) O376) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 67605255784) (num := 28711065768) (den := 14791749375) (n := 98) (pw := 1849) (s := 1893) H377.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 67605255784) (num := 28711065768) (den := 14791749375) (n := 97) (pw := 79507) (s := 81400) H378.down E379.down)))) (qloop_seg (gBB 2) 3 67605255784 28711065768 14791749375 4 99995 45 S384.down (qloop_seg (gBB 2) 3 67605255784 28711065768 14791749375 4 99991 53 S383.down (qloop_seg (gBB 2) 3 67605255784 28711065768 14791749375 6 99985 61 S382.down (qloop_seg (gBB 2) 3 67605255784 28711065768 14791749375 30 99955 73 S381.down T380.down)))))

private def T386 : PLift (qloop (gBB 2) 3 99955 133 1648908677 1177170359904 606461724375 = true) := ⟨by decide +kernel⟩
private def S387 : PLift (segQ (gBB 2) 3 1648908677 1177170359904 606461724375 30 73 = true) := ⟨by decide +kernel⟩
private def S388 : PLift (segQ (gBB 2) 3 1648908677 1177170359904 606461724375 15 43 = true) := ⟨by decide +kernel⟩
private lemma O389 : gBB 3 43 1648908677 1177170359904 606461724375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 1648908677 1177170359904 606461724375 15 99985 43 S388.down (qloop_seg (gBB 2) 3 1648908677 1177170359904 606461724375 30 99955 73 S387.down T386.down))

private def C390 : PLift (caseOK 4 1 2 41 4 = true) := ⟨by decide +kernel⟩
private def C391 : PLift (caseOK 4 1 2 41 5 = true) := ⟨by decide +kernel⟩
private def C392 : PLift (caseOK 4 1 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH393 : qsR 4 1 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O372)
    · exact (caseOK_of (q := 41) (e := 2) O385)
    · exact (caseOK_of (q := 41) (e := 3) O389)
    · exact C390.down
    · exact C391.down
    · exact C392.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 1 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T394 : PLift (qloop (gBB 1) 2 99906 283 56231783757 35193134592 17783536875 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 1) 2 56231783757 35193134592 17783536875 73 137 = true) := ⟨by decide +kernel⟩
private def S396 : PLift (segQ (gBB 1) 2 56231783757 35193134592 17783536875 21 95 = true) := ⟨by decide +kernel⟩
private lemma O397 : gBB 2 49 56231783757 35193134592 17783536875 = true :=
  gBB_succ (k := 1) (J := 95) (by decide +kernel) (qloop_seg (gBB 1) 2 56231783757 35193134592 17783536875 21 99979 95 S396.down (qloop_seg (gBB 1) 2 56231783757 35193134592 17783536875 73 99906 137 S395.down T394.down))

private def H398 : PLift ((gtest 1654810516128 835826233125 || gBB 2 49 1196420931 1654810516128 835826233125) = true) := ⟨by decide +kernel⟩
private def H399 : PLift ((gtest 77776827448320 39283832956875 || gBB 2 49 25455764 77776827448320 39283832956875) = true) := ⟨by decide +kernel⟩
private def H400 : PLift ((gtest 3655511623261344 1846340148973125 || gBB 2 49 541612 3655511623261344 1846340148973125) = true) := ⟨by decide +kernel⟩
private def E401 : PLift (eloop (gBB 2) 3 47 2642893836606 733190304 378373125 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def H402 : PLift ((gtest 39592276416 20053775625 || gBB 2 55 49865921445 39592276416 20053775625) = true) := ⟨by decide +kernel⟩
private def H403 : PLift ((gtest 2099123840352 1062850108125 || gBB 2 55 940866442 2099123840352 1062850108125) = true) := ⟨by decide +kernel⟩
private def H404 : PLift ((gtest 111254296728960 56331055730625 || gBB 2 55 17752197 111254296728960 56331055730625) = true) := ⟨by decide +kernel⟩
private def H405 : PLift ((gtest 5896478459825184 2985545953723125 || gBB 2 55 334947 5896478459825184 2985545953723125) = true) := ⟨by decide +kernel⟩
private def E406 : PLift (eloop (gBB 2) 3 53 2642893836606 733190304 378373125 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T407 : PLift (qloop (gBB 2) 3 99960 125 2642893836606 733190304 378373125 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 2) 3 2642893836606 733190304 378373125 26 73 = true) := ⟨by decide +kernel⟩
private def S409 : PLift (segQ (gBB 2) 3 2642893836606 733190304 378373125 3 67 = true) := ⟨by decide +kernel⟩
private def S410 : PLift (segQ (gBB 2) 3 2642893836606 733190304 378373125 3 61 = true) := ⟨by decide +kernel⟩
private def S411 : PLift (segQ (gBB 2) 3 2642893836606 733190304 378373125 3 55 = true) := ⟨by decide +kernel⟩
private def S412 : PLift (segQ (gBB 2) 3 2642893836606 733190304 378373125 2 49 = true) := ⟨by decide +kernel⟩
private def S413 : PLift (segQ (gBB 2) 3 2642893836606 733190304 378373125 1 45 = true) := ⟨by decide +kernel⟩
private lemma O414 : gBB 3 45 2642893836606 733190304 378373125 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 1 99999 45 S413.down (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2642893836606) (num := 733190304) (den := 378373125) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 35193134592 17783536875) O397) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 98) (pw := 2209) (s := 2257) H398.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 97) (pw := 103823) (s := 106080) H399.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 96) (pw := 4879681) (s := 4985761) H400.down E401.down))))) (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 2 99996 49 S412.down (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 1 99995 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2642893836606) (num := 733190304) (den := 378373125) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 99) (pw := 53) (s := 54) H402.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 98) (pw := 2809) (s := 2863) H403.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 97) (pw := 148877) (s := 151740) H404.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2642893836606) (num := 733190304) (den := 378373125) (n := 96) (pw := 7890481) (s := 8042221) H405.down E406.down))))) (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 3 99992 55 S411.down (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 3 99989 61 S410.down (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 3 99986 67 S409.down (qloop_seg (gBB 2) 3 2642893836606 733190304 378373125 26 99960 73 S408.down T407.down))))))))

private def T415 : PLift (qloop (gBB 2) 3 99959 127 61462647362 31543846488 16270044375 = true) := ⟨by decide +kernel⟩
private def S416 : PLift (segQ (gBB 2) 3 61462647362 31543846488 16270044375 27 73 = true) := ⟨by decide +kernel⟩
private def S417 : PLift (segQ (gBB 2) 3 61462647362 31543846488 16270044375 6 61 = true) := ⟨by decide +kernel⟩
private def S418 : PLift (segQ (gBB 2) 3 61462647362 31543846488 16270044375 4 53 = true) := ⟨by decide +kernel⟩
private def S419 : PLift (segQ (gBB 2) 3 61462647362 31543846488 16270044375 4 45 = true) := ⟨by decide +kernel⟩
private lemma O420 : gBB 3 45 61462647362 31543846488 16270044375 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 61462647362 31543846488 16270044375 4 99996 45 S419.down (qloop_seg (gBB 2) 3 61462647362 31543846488 16270044375 4 99992 53 S418.down (qloop_seg (gBB 2) 3 61462647362 31543846488 16270044375 6 99986 61 S417.down (qloop_seg (gBB 2) 3 61462647362 31543846488 16270044375 27 99959 73 S416.down T415.down))))

private def C421 : PLift (caseOK 4 1 2 43 3 = true) := ⟨by decide +kernel⟩
private def C422 : PLift (caseOK 4 1 2 43 4 = true) := ⟨by decide +kernel⟩
private def C423 : PLift (caseOK 4 1 2 43 5 = true) := ⟨by decide +kernel⟩
private def C424 : PLift (caseOK 4 1 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH425 : qsR 4 1 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O414)
    · exact (caseOK_of (q := 43) (e := 2) O420)
    · exact C421.down
    · exact C422.down
    · exact C423.down
    · exact C424.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 4 1 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS426 : PLift (qsR 4 1 2 45 22 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 4 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 1 24 QS338.down (qs_split 41 1 23 QH393 (qs_split 43 1 22 QH425 QS426.down))) (by decide +kernel))⟩

private def QS428 : PLift (qsR 4 1 3 39 2 = true) := ⟨by decide +kernel⟩
private def T429 : PLift (qloop (gBB 2) 3 99960 125 139099675610 13932540160 7189089375 = true) := ⟨by decide +kernel⟩
private def S430 : PLift (segQ (gBB 2) 3 139099675610 13932540160 7189089375 29 67 = true) := ⟨by decide +kernel⟩
private def S431 : PLift (segQ (gBB 2) 3 139099675610 13932540160 7189089375 11 45 = true) := ⟨by decide +kernel⟩
private lemma O432 : gBB 3 45 139099675610 13932540160 7189089375 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 139099675610 13932540160 7189089375 11 99989 45 S431.down (qloop_seg (gBB 2) 3 139099675610 13932540160 7189089375 29 99960 67 S430.down T429.down))

private def C433 : PLift (caseOK 4 1 3 43 2 = true) := ⟨by decide +kernel⟩
private def C434 : PLift (caseOK 4 1 3 43 3 = true) := ⟨by decide +kernel⟩
private def C435 : PLift (caseOK 4 1 3 43 4 = true) := ⟨by decide +kernel⟩
private def C436 : PLift (caseOK 4 1 3 43 5 = true) := ⟨by decide +kernel⟩
private def C437 : PLift (caseOK 4 1 3 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH438 : qsR 4 1 3 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 3 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O432)
    · exact C433.down
    · exact C434.down
    · exact C435.down
    · exact C436.down
    · exact C437.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 4 1 3 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS439 : PLift (qsR 4 1 3 45 22 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 4 1 3 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 2 23 QS428.down (qs_split 43 1 22 QH438 QS439.down)) (by decide +kernel))⟩

private def QS441 : PLift (qsR 4 1 4 39 1 = true) := ⟨by decide +kernel⟩
private def T442 : PLift (qloop (gBB 2) 3 99956 131 7678159244 252687451632 130239549375 = true) := ⟨by decide +kernel⟩
private def S443 : PLift (segQ (gBB 2) 3 7678159244 252687451632 130239549375 35 61 = true) := ⟨by decide +kernel⟩
private def S444 : PLift (segQ (gBB 2) 3 7678159244 252687451632 130239549375 7 47 = true) := ⟨by decide +kernel⟩
private def S445 : PLift (segQ (gBB 2) 3 7678159244 252687451632 130239549375 2 43 = true) := ⟨by decide +kernel⟩
private lemma O446 : gBB 3 43 7678159244 252687451632 130239549375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 7678159244 252687451632 130239549375 2 99998 43 S445.down (qloop_seg (gBB 2) 3 7678159244 252687451632 130239549375 7 99991 47 S444.down (qloop_seg (gBB 2) 3 7678159244 252687451632 130239549375 35 99956 61 S443.down T442.down)))

private def C447 : PLift (caseOK 4 1 4 41 2 = true) := ⟨by decide +kernel⟩
private def C448 : PLift (caseOK 4 1 4 41 3 = true) := ⟨by decide +kernel⟩
private def C449 : PLift (caseOK 4 1 4 41 4 = true) := ⟨by decide +kernel⟩
private def C450 : PLift (caseOK 4 1 4 41 5 = true) := ⟨by decide +kernel⟩
private def C451 : PLift (caseOK 4 1 4 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH452 : qsR 4 1 4 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 4 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O446)
    · exact C447.down
    · exact C448.down
    · exact C449.down
    · exact C450.down
    · exact C451.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 1 4 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T453 : PLift (qloop (gBB 2) 3 99960 125 7321035558 264720187424 136592698125 = true) := ⟨by decide +kernel⟩
private def S454 : PLift (segQ (gBB 2) 3 7321035558 264720187424 136592698125 32 61 = true) := ⟨by decide +kernel⟩
private def S455 : PLift (segQ (gBB 2) 3 7321035558 264720187424 136592698125 8 45 = true) := ⟨by decide +kernel⟩
private lemma O456 : gBB 3 45 7321035558 264720187424 136592698125 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 7321035558 264720187424 136592698125 8 99992 45 S455.down (qloop_seg (gBB 2) 3 7321035558 264720187424 136592698125 32 99960 61 S454.down T453.down))

private def C457 : PLift (caseOK 4 1 4 43 2 = true) := ⟨by decide +kernel⟩
private def C458 : PLift (caseOK 4 1 4 43 3 = true) := ⟨by decide +kernel⟩
private def C459 : PLift (caseOK 4 1 4 43 4 = true) := ⟨by decide +kernel⟩
private def C460 : PLift (caseOK 4 1 4 43 5 = true) := ⟨by decide +kernel⟩
private def C461 : PLift (caseOK 4 1 4 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH462 : qsR 4 1 4 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 4 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O456)
    · exact C457.down
    · exact C458.down
    · exact C459.down
    · exact C460.down
    · exact C461.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 4 1 4 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS463 : PLift (qsR 4 1 4 45 22 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 4 1 4 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 1 24 QS441.down (qs_split 41 1 23 QH452 (qs_split 43 1 22 QH462 QS463.down))) (by decide +kernel))⟩

private def X66 : PLift (boxOK 4 1 5 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 4 1 6 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 4 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def QS465 : PLift (qsR 4 2 2 39 1 = true) := ⟨by decide +kernel⟩
private def T466 : PLift (qloop (gBB 1) 2 99511 1467 4958525021 402521476896 201672875625 = true) := ⟨by decide +kernel⟩
private def S467 : PLift (segQ (gBB 1) 2 4958525021 402521476896 201672875625 148 1171 = true) := ⟨by decide +kernel⟩
private def S468 : PLift (segQ (gBB 1) 2 4958525021 402521476896 201672875625 87 997 = true) := ⟨by decide +kernel⟩
private def S469 : PLift (segQ (gBB 1) 2 4958525021 402521476896 201672875625 45 907 = true) := ⟨by decide +kernel⟩
private def S470 : PLift (segQ (gBB 1) 2 4958525021 402521476896 201672875625 43 821 = true) := ⟨by decide +kernel⟩
private def S471 : PLift (segQ (gBB 1) 2 4958525021 402521476896 201672875625 44 733 = true) := ⟨by decide +kernel⟩
private def S472 : PLift (segQ (gBB 1) 2 4958525021 402521476896 201672875625 122 489 = true) := ⟨by decide +kernel⟩
private lemma O473 : gBB 2 45 4958525021 402521476896 201672875625 = true :=
  gBB_succ (k := 1) (J := 489) (by decide +kernel) (qloop_seg (gBB 1) 2 4958525021 402521476896 201672875625 122 99878 489 S472.down (qloop_seg (gBB 1) 2 4958525021 402521476896 201672875625 44 99834 733 S471.down (qloop_seg (gBB 1) 2 4958525021 402521476896 201672875625 43 99791 821 S470.down (qloop_seg (gBB 1) 2 4958525021 402521476896 201672875625 45 99746 907 S469.down (qloop_seg (gBB 1) 2 4958525021 402521476896 201672875625 87 99659 997 S468.down (qloop_seg (gBB 1) 2 4958525021 402521476896 201672875625 148 99511 1171 S467.down T466.down))))))

private def H474 : PLift ((gtest 17317571721912 8671933651875 || gBB 2 45 115314535 17317571721912 8671933651875) = true) := ⟨by decide +kernel⟩
private def H475 : PLift ((gtest 744664732257600 372893147030625 || gBB 2 45 2681733 744664732257600 372893147030625) = true) := ⟨by decide +kernel⟩
private def E476 : PLift (eloop (gBB 2) 3 43 213216575936 9148215384 4690066875 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T477 : PLift (qloop (gBB 1) 2 99749 753 4536522892 439114338432 220433143125 = true) := ⟨by decide +kernel⟩
private def S478 : PLift (segQ (gBB 1) 2 4536522892 439114338432 220433143125 148 457 = true) := ⟨by decide +kernel⟩
private def S479 : PLift (segQ (gBB 1) 2 4536522892 439114338432 220433143125 63 331 = true) := ⟨by decide +kernel⟩
private def S480 : PLift (segQ (gBB 1) 2 4536522892 439114338432 220433143125 40 251 = true) := ⟨by decide +kernel⟩
private lemma O481 : gBB 2 49 4536522892 439114338432 220433143125 = true :=
  gBB_succ (k := 1) (J := 251) (by decide +kernel) (qloop_seg (gBB 1) 2 4536522892 439114338432 220433143125 40 99960 251 S480.down (qloop_seg (gBB 1) 2 4536522892 439114338432 220433143125 63 99897 331 S479.down (qloop_seg (gBB 1) 2 4536522892 439114338432 220433143125 148 99749 457 S478.down T477.down)))

private def H482 : PLift ((gtest 20647522121688 10360357726875 || gBB 2 49 96521763 20647522121688 10360357726875) = true) := ⟨by decide +kernel⟩
private def H483 : PLift ((gtest 970442687934720 486936813163125 || gBB 2 49 2053654 970442687934720 486936813163125) = true) := ⟨by decide +kernel⟩
private def E484 : PLift (eloop (gBB 2) 3 47 213216575936 9148215384 4690066875 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T485 : PLift (qloop (gBB 1) 2 99843 473 4022954262 494003630736 248573544375 = true) := ⟨by decide +kernel⟩
private def S486 : PLift (segQ (gBB 1) 2 4022954262 494003630736 248573544375 98 277 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 1) 2 4022954262 494003630736 248573544375 59 159 = true) := ⟨by decide +kernel⟩
private lemma O488 : gBB 2 55 4022954262 494003630736 248573544375 = true :=
  gBB_succ (k := 1) (J := 159) (by decide +kernel) (qloop_seg (gBB 1) 2 4022954262 494003630736 248573544375 59 99941 159 S487.down (qloop_seg (gBB 1) 2 4022954262 494003630736 248573544375 98 99843 277 S486.down T485.down))

private def H489 : PLift ((gtest 26191340644392 13174397851875 || gBB 2 55 75904797 26191340644392 13174397851875) = true) := ⟨by decide +kernel⟩
private def H490 : PLift ((gtest 1388150202368160 698243086149375 || gBB 2 55 1432165 1388150202368160 698243086149375) = true) := ⟨by decide +kernel⟩
private def E491 : PLift (eloop (gBB 2) 3 53 213216575936 9148215384 4690066875 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def H492 : PLift ((gtest 622078646112 314234480625 || gBB 2 69 3182336954 622078646112 314234480625) = true) := ⟨by decide +kernel⟩
private def H493 : PLift ((gtest 41688417504888 21053710201875 || gBB 2 69 47497566 41688417504888 21053710201875) = true) := ⟨by decide +kernel⟩
private def H494 : PLift ((gtest 2793133121042880 1410598583525625 || gBB 2 69 708918 2793133121042880 1410598583525625) = true) := ⟨by decide +kernel⟩
private def E495 : PLift (eloop (gBB 2) 3 67 213216575936 9148215384 4690066875 97 20151121 20456441 = true) := ⟨by decide +kernel⟩
private def T496 : PLift (qloop (gBB 2) 3 99942 159 213216575936 9148215384 4690066875 = true) := ⟨by decide +kernel⟩
private def S497 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 14 131 = true) := ⟨by decide +kernel⟩
private def S498 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 17 97 = true) := ⟨by decide +kernel⟩
private def S499 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 9 79 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 5 69 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 6 55 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 2 49 = true) := ⟨by decide +kernel⟩
private def S503 : PLift (segQ (gBB 2) 3 213216575936 9148215384 4690066875 1 45 = true) := ⟨by decide +kernel⟩
private lemma O504 : gBB 3 43 213216575936 9148215384 4690066875 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 402521476896 201672875625) O473) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 98) (pw := 1849) (s := 1893) H474.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 97) (pw := 79507) (s := 81400) H475.down E476.down)))) (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 1 99998 45 S503.down (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 439114338432 220433143125) O481) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 98) (pw := 2209) (s := 2257) H482.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 97) (pw := 103823) (s := 106080) H483.down E484.down)))) (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 2 99995 49 S502.down (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 1 99994 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 494003630736 248573544375) O488) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 98) (pw := 2809) (s := 2863) H489.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 97) (pw := 148877) (s := 151740) H490.down E491.down)))) (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 6 99988 55 S501.down (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 1 99987 67 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (q := 67) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 99) (pw := 67) (s := 68) H492.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 98) (pw := 4489) (s := 4557) H493.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 213216575936) (num := 9148215384) (den := 4690066875) (n := 97) (pw := 300763) (s := 305320) H494.down E495.down)))) (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 5 99982 69 S500.down (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 9 99973 79 S499.down (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 17 99956 97 S498.down (qloop_seg (gBB 2) 3 213216575936 9148215384 4690066875 14 99942 131 S497.down T496.down)))))))))))

private def T505 : PLift (qloop (gBB 2) 3 99940 163 5200404291 375294645396 192292741875 = true) := ⟨by decide +kernel⟩
private def S506 : PLift (segQ (gBB 2) 3 5200404291 375294645396 192292741875 45 73 = true) := ⟨by decide +kernel⟩
private def S507 : PLift (segQ (gBB 2) 3 5200404291 375294645396 192292741875 15 43 = true) := ⟨by decide +kernel⟩
private lemma O508 : gBB 3 43 5200404291 375294645396 192292741875 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 5200404291 375294645396 192292741875 15 99985 43 S507.down (qloop_seg (gBB 2) 3 5200404291 375294645396 192292741875 45 99940 73 S506.down T505.down))

private def C509 : PLift (caseOK 4 2 2 41 3 = true) := ⟨by decide +kernel⟩
private def C510 : PLift (caseOK 4 2 2 41 4 = true) := ⟨by decide +kernel⟩
private def C511 : PLift (caseOK 4 2 2 41 5 = true) := ⟨by decide +kernel⟩
private def C512 : PLift (caseOK 4 2 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH513 : qsR 4 2 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O504)
    · exact (caseOK_of (q := 41) (e := 2) O508)
    · exact C509.down
    · exact C510.down
    · exact C511.down
    · exact C512.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 2 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T514 : PLift (qloop (gBB 1) 2 99804 589 4325521827 460024545024 231185979375 = true) := ⟨by decide +kernel⟩
private def S515 : PLift (segQ (gBB 1) 2 4325521827 460024545024 231185979375 138 313 = true) := ⟨by decide +kernel⟩
private def S516 : PLift (segQ (gBB 1) 2 4325521827 460024545024 231185979375 58 197 = true) := ⟨by decide +kernel⟩
private lemma O517 : gBB 2 49 4325521827 460024545024 231185979375 = true :=
  gBB_succ (k := 1) (J := 197) (by decide +kernel) (qloop_seg (gBB 1) 2 4325521827 460024545024 231185979375 58 99942 197 S516.down (qloop_seg (gBB 1) 2 4325521827 460024545024 231185979375 138 99804 313 S515.down T514.down))

private def H518 : PLift ((gtest 21630737460816 10865741030625 || gBB 2 49 92032379 21630737460816 10865741030625) = true) := ⟨by decide +kernel⟩
private def H519 : PLift ((gtest 1016654244503040 510689828439375 || gBB 2 49 1958135 1016654244503040 510689828439375) = true) := ⟨by decide +kernel⟩
private def E520 : PLift (eloop (gBB 2) 3 47 203299525892 9583844688 4918850625 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def H521 : PLift ((gtest 517527613152 260699083125 || gBB 2 55 3835840111 517527613152 260699083125) = true) := ⟨by decide +kernel⟩
private def H522 : PLift ((gtest 27438547341744 13817051405625 || gBB 2 55 72374341 27438547341744 13817051405625) = true) := ⟨by decide +kernel⟩
private def H523 : PLift ((gtest 1454252592957120 732303724498125 || gBB 2 55 1365553 1454252592957120 732303724498125) = true) := ⟨by decide +kernel⟩
private def E524 : PLift (eloop (gBB 2) 3 53 203299525892 9583844688 4918850625 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T525 : PLift (qloop (gBB 2) 3 99947 151 203299525892 9583844688 4918850625 = true) := ⟨by decide +kernel⟩
private def S526 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 25 101 = true) := ⟨by decide +kernel⟩
private def S527 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 9 83 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 5 73 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 3 67 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 6 55 = true) := ⟨by decide +kernel⟩
private def S531 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 2 49 = true) := ⟨by decide +kernel⟩
private def S532 : PLift (segQ (gBB 2) 3 203299525892 9583844688 4918850625 1 45 = true) := ⟨by decide +kernel⟩
private lemma O533 : gBB 3 45 203299525892 9583844688 4918850625 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 1 99999 45 S532.down (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 460024545024 231185979375) O517) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (n := 98) (pw := 2209) (s := 2257) H518.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (n := 97) (pw := 103823) (s := 106080) H519.down E520.down)))) (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 2 99996 49 S531.down (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 1 99995 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (n := 99) (pw := 53) (s := 54) H521.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (n := 98) (pw := 2809) (s := 2863) H522.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 203299525892) (num := 9583844688) (den := 4918850625) (n := 97) (pw := 148877) (s := 151740) H523.down E524.down)))) (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 6 99989 55 S530.down (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 3 99986 67 S529.down (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 5 99981 73 S528.down (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 9 99972 83 S527.down (qloop_seg (gBB 2) 3 203299525892 9583844688 4918850625 25 99947 101 S526.down T525.down)))))))))

private def T534 : PLift (qloop (gBB 2) 3 99945 155 4727895950 412323136236 211510576875 = true) := ⟨by decide +kernel⟩
private def S535 : PLift (segQ (gBB 2) 3 4727895950 412323136236 211510576875 41 73 = true) := ⟨by decide +kernel⟩
private def S536 : PLift (segQ (gBB 2) 3 4727895950 412323136236 211510576875 14 45 = true) := ⟨by decide +kernel⟩
private lemma O537 : gBB 3 45 4727895950 412323136236 211510576875 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 4727895950 412323136236 211510576875 14 99986 45 S536.down (qloop_seg (gBB 2) 3 4727895950 412323136236 211510576875 41 99945 73 S535.down T534.down))

private def C538 : PLift (caseOK 4 2 2 43 3 = true) := ⟨by decide +kernel⟩
private def C539 : PLift (caseOK 4 2 2 43 4 = true) := ⟨by decide +kernel⟩
private def C540 : PLift (caseOK 4 2 2 43 5 = true) := ⟨by decide +kernel⟩
private def C541 : PLift (caseOK 4 2 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH542 : qsR 4 2 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O533)
    · exact (caseOK_of (q := 43) (e := 2) O537)
    · exact C538.down
    · exact C539.down
    · exact C540.down
    · exact C541.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 4 2 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS543 : PLift (qsR 4 2 2 45 27 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 4 2 2 = true) := ⟨box_of (qs_cutA 30 (qs_split 39 1 29 QS465.down (qs_split 41 1 28 QH513 (qs_split 43 1 27 QH542 QS543.down))) (by decide +kernel))⟩

private def X70 : PLift (boxOK 4 2 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 4 2 4 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 4 2 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 4 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 4 3 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 4 3 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 4 3 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 4 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def QS545 : PLift (qsR 4 4 2 39 2 = true) := ⟨by decide +kernel⟩
private def QS546 : PLift (qsR 4 4 2 43 29 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 4 4 2 = true) := ⟨box_of (qs_cutA 31 (qs_split 39 2 29 QS545.down QS546.down) (by decide +kernel))⟩

private def X79 : PLift (boxOK 4 4 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 4 5 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 4 5 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 4 5 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 4 6 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 4 6 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 4 7 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 5 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def QS548 : PLift (qsR 5 1 2 39 1 = true) := ⟨by decide +kernel⟩
private def T549 : PLift (qloop (gBB 1) 2 99863 413 12892165056 154009392768 77566490625 = true) := ⟨by decide +kernel⟩
private def S550 : PLift (segQ (gBB 1) 2 12892165056 154009392768 77566490625 53 307 = true) := ⟨by decide +kernel⟩
private def S551 : PLift (segQ (gBB 1) 2 12892165056 154009392768 77566490625 84 139 = true) := ⟨by decide +kernel⟩
private lemma O552 : gBB 2 45 12892165056 154009392768 77566490625 = true :=
  gBB_succ (k := 1) (J := 139) (by decide +kernel) (qloop_seg (gBB 1) 2 12892165056 154009392768 77566490625 84 99916 139 S551.down (qloop_seg (gBB 1) 2 12892165056 154009392768 77566490625 53 99863 307 S550.down T549.down))

private def H553 : PLift ((gtest 6625904102496 3335359096875 || gBB 2 45 299817792 6625904102496 3335359096875) = true) := ⟨by decide +kernel⟩
private def H554 : PLift ((gtest 284917376620800 143420441165625 || gBB 2 45 6972506 284917376620800 143420441165625) = true) := ⟨by decide +kernel⟩
private def H555 : PLift ((gtest 12251450694907872 6167078970121875 || gBB 2 45 162151 12251450694907872 6167078970121875) = true) := ⟨by decide +kernel⟩
private def E556 : PLift (eloop (gBB 2) 3 43 554363097434 3500213472 1803871875 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T557 : PLift (qloop (gBB 1) 2 99892 325 11794959519 168010246656 84781978125 = true) := ⟨by decide +kernel⟩
private def S558 : PLift (segQ (gBB 1) 2 11794959519 168010246656 84781978125 27 271 = true) := ⟨by decide +kernel⟩
private def S559 : PLift (segQ (gBB 1) 2 11794959519 168010246656 84781978125 81 109 = true) := ⟨by decide +kernel⟩
private lemma O560 : gBB 2 49 11794959519 168010246656 84781978125 = true :=
  gBB_succ (k := 1) (J := 109) (by decide +kernel) (qloop_seg (gBB 1) 2 11794959519 168010246656 84781978125 81 99919 109 S559.down (qloop_seg (gBB 1) 2 11794959519 168010246656 84781978125 27 99892 271 S558.down T557.down))

private def H561 : PLift ((gtest 7899981806304 3984752971875 || gBB 2 49 250956585 7899981806304 3984752971875) = true) := ⟨by decide +kernel⟩
private def H562 : PLift ((gtest 371302645109760 187283389678125 || gBB 2 49 5339501 371302645109760 187283389678125) = true) := ⟨by decide +kernel⟩
private def H563 : PLift ((gtest 17451227820372192 8802319314871875 || gBB 2 49 113606 17451227820372192 8802319314871875) = true) := ⟨by decide +kernel⟩
private def E564 : PLift (eloop (gBB 2) 3 47 554363097434 3500213472 1803871875 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def H565 : PLift ((gtest 189011527488 95605209375 || gBB 2 55 10459681083 189011527488 95605209375) = true) := ⟨by decide +kernel⟩
private def H566 : PLift ((gtest 10021111170336 5067076096875 || gBB 2 55 197352473 10021111170336 5067076096875) = true) := ⟨by decide +kernel⟩
private def H567 : PLift ((gtest 531122392241280 268555033134375 || gBB 2 55 3723631 531122392241280 268555033134375) = true) := ⟨by decide +kernel⟩
private def E568 : PLift (eloop (gBB 2) 3 53 554363097434 3500213472 1803871875 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T569 : PLift (qloop (gBB 2) 3 99956 131 554363097434 3500213472 1803871875 = true) := ⟨by decide +kernel⟩
private def S570 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 29 73 = true) := ⟨by decide +kernel⟩
private def S571 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 1 71 = true) := ⟨by decide +kernel⟩
private def S572 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 2 67 = true) := ⟨by decide +kernel⟩
private def S573 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 3 61 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 3 55 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 2 49 = true) := ⟨by decide +kernel⟩
private def S576 : PLift (segQ (gBB 2) 3 554363097434 3500213472 1803871875 1 45 = true) := ⟨by decide +kernel⟩
private lemma O577 : gBB 3 43 554363097434 3500213472 1803871875 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 154009392768 77566490625) O552) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 98) (pw := 1849) (s := 1893) H553.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 97) (pw := 79507) (s := 81400) H554.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 96) (pw := 3418801) (s := 3500201) H555.down E556.down))))) (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 1 99998 45 S576.down (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 168010246656 84781978125) O560) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 98) (pw := 2209) (s := 2257) H561.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 97) (pw := 103823) (s := 106080) H562.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 96) (pw := 4879681) (s := 4985761) H563.down E564.down))))) (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 2 99995 49 S575.down (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 1 99994 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 99) (pw := 53) (s := 54) H565.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 98) (pw := 2809) (s := 2863) H566.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 554363097434) (num := 3500213472) (den := 1803871875) (n := 97) (pw := 148877) (s := 151740) H567.down E568.down)))) (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 3 99991 55 S574.down (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 3 99988 61 S573.down (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 2 99986 67 S572.down (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 1 99985 71 S571.down (qloop_seg (gBB 2) 3 554363097434 3500213472 1803871875 29 99956 73 S570.down T569.down))))))))))

private def T578 : PLift (qloop (gBB 2) 3 99955 133 13521051156 143592090768 73958746875 = true) := ⟨by decide +kernel⟩
private def S579 : PLift (segQ (gBB 2) 3 13521051156 143592090768 73958746875 33 67 = true) := ⟨by decide +kernel⟩
private def S580 : PLift (segQ (gBB 2) 3 13521051156 143592090768 73958746875 7 53 = true) := ⟨by decide +kernel⟩
private def S581 : PLift (segQ (gBB 2) 3 13521051156 143592090768 73958746875 3 47 = true) := ⟨by decide +kernel⟩
private def S582 : PLift (segQ (gBB 2) 3 13521051156 143592090768 73958746875 2 43 = true) := ⟨by decide +kernel⟩
private lemma O583 : gBB 3 43 13521051156 143592090768 73958746875 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 13521051156 143592090768 73958746875 2 99998 43 S582.down (qloop_seg (gBB 2) 3 13521051156 143592090768 73958746875 3 99995 47 S581.down (qloop_seg (gBB 2) 3 13521051156 143592090768 73958746875 7 99988 53 S580.down (qloop_seg (gBB 2) 3 13521051156 143592090768 73958746875 33 99955 67 S579.down T578.down))))

private def C584 : PLift (caseOK 5 1 2 41 3 = true) := ⟨by decide +kernel⟩
private def C585 : PLift (caseOK 5 1 2 41 4 = true) := ⟨by decide +kernel⟩
private def C586 : PLift (caseOK 5 1 2 41 5 = true) := ⟨by decide +kernel⟩
private def C587 : PLift (caseOK 5 1 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH588 : qsR 5 1 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 5 1 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O577)
    · exact (caseOK_of (q := 41) (e := 2) O583)
    · exact C584.down
    · exact C585.down
    · exact C586.down
    · exact C587.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 5 1 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T589 : PLift (qloop (gBB 1) 2 99903 291 11246356751 176010734592 88917684375 = true) := ⟨by decide +kernel⟩
private def S590 : PLift (segQ (gBB 1) 2 11246356751 176010734592 88917684375 34 223 = true) := ⟨by decide +kernel⟩
private def S591 : PLift (segQ (gBB 1) 2 11246356751 176010734592 88917684375 63 97 = true) := ⟨by decide +kernel⟩
private lemma O592 : gBB 2 49 11246356751 176010734592 88917684375 = true :=
  gBB_succ (k := 1) (J := 97) (by decide +kernel) (qloop_seg (gBB 1) 2 11246356751 176010734592 88917684375 63 99937 97 S591.down (qloop_seg (gBB 1) 2 11246356751 176010734592 88917684375 34 99903 223 S590.down T589.down))

private def H593 : PLift ((gtest 8276171416128 4179131165625 || gBB 2 49 239284186 8276171416128 4179131165625) = true) := ⟨by decide +kernel⟩
private def H594 : PLift ((gtest 388983723448320 196419164784375 || gBB 2 49 5091152 388983723448320 196419164784375) = true) := ⟨by decide +kernel⟩
private def H595 : PLift ((gtest 18282238668961344 9231700744865625 || gBB 2 49 108322 18282238668961344 9231700744865625) = true) := ⟨by decide +kernel⟩
private def E596 : PLift (eloop (gBB 2) 3 47 528578767321 3666890304 1891865625 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def H597 : PLift ((gtest 198012076416 100268878125 || gBB 2 55 9973184289 198012076416 100268878125) = true) := ⟨by decide +kernel⟩
private def H598 : PLift ((gtest 10498306940352 5314250540625 || gBB 2 55 188173288 10498306940352 5314250540625) = true) := ⟨by decide +kernel⟩
private def H599 : PLift ((gtest 556413934728960 281655278653125 || gBB 2 55 3550439 556413934728960 281655278653125) = true) := ⟨by decide +kernel⟩
private def E600 : PLift (eloop (gBB 2) 3 53 528578767321 3666890304 1891865625 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T601 : PLift (qloop (gBB 1) 2 99934 199 8665225693 227347198848 115403803125 = true) := ⟨by decide +kernel⟩
private def S602 : PLift (segQ (gBB 1) 2 8665225693 227347198848 115403803125 10 179 = true) := ⟨by decide +kernel⟩
private def S603 : PLift (segQ (gBB 1) 2 8665225693 227347198848 115403803125 56 67 = true) := ⟨by decide +kernel⟩
private lemma O604 : gBB 2 63 8665225693 227347198848 115403803125 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 8665225693 227347198848 115403803125 56 99944 67 S603.down (qloop_seg (gBB 1) 2 8665225693 227347198848 115403803125 10 99934 179 S602.down T601.down))

private def H605 : PLift ((gtest 13871846020032 7039631990625 || gBB 2 63 142052880 13871846020032 7039631990625) = true) := ⟨by decide +kernel⟩
private def H606 : PLift ((gtest 846186274112256 429417551428125 || gBB 2 63 2328735 846186274112256 429417551428125) = true) := ⟨by decide +kernel⟩
private def E607 : PLift (eloop (gBB 2) 3 61 528578767321 3666890304 1891865625 97 13845841 14076605 = true) := ⟨by decide +kernel⟩
private def T608 : PLift (qloop (gBB 2) 3 99959 127 528578767321 3666890304 1891865625 = true) := ⟨by decide +kernel⟩
private def S609 : PLift (segQ (gBB 2) 3 528578767321 3666890304 1891865625 15 97 = true) := ⟨by decide +kernel⟩
private def S610 : PLift (segQ (gBB 2) 3 528578767321 3666890304 1891865625 13 71 = true) := ⟨by decide +kernel⟩
private def S611 : PLift (segQ (gBB 2) 3 528578767321 3666890304 1891865625 4 63 = true) := ⟨by decide +kernel⟩
private def S612 : PLift (segQ (gBB 2) 3 528578767321 3666890304 1891865625 3 55 = true) := ⟨by decide +kernel⟩
private def S613 : PLift (segQ (gBB 2) 3 528578767321 3666890304 1891865625 2 49 = true) := ⟨by decide +kernel⟩
private def S614 : PLift (segQ (gBB 2) 3 528578767321 3666890304 1891865625 1 45 = true) := ⟨by decide +kernel⟩
private lemma O615 : gBB 3 45 528578767321 3666890304 1891865625 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 1 99999 45 S614.down (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 176010734592 88917684375) O592) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 98) (pw := 2209) (s := 2257) H593.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 97) (pw := 103823) (s := 106080) H594.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 96) (pw := 4879681) (s := 4985761) H595.down E596.down))))) (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 2 99996 49 S613.down (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 1 99995 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 99) (pw := 53) (s := 54) H597.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 98) (pw := 2809) (s := 2863) H598.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 97) (pw := 148877) (s := 151740) H599.down E600.down)))) (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 3 99992 55 S612.down (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 1 99991 61 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (q := 61) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 99) (pw := 61) (s := 62) (rec_ok (a := gtest 227347198848 115403803125) O604) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 98) (pw := 3721) (s := 3783) H605.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 528578767321) (num := 3666890304) (den := 1891865625) (n := 97) (pw := 226981) (s := 230764) H606.down E607.down)))) (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 4 99987 63 S611.down (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 13 99974 71 S610.down (qloop_seg (gBB 2) 3 528578767321 3666890304 1891865625 15 99959 97 S609.down T608.down)))))))))

private def T616 : PLift (qloop (gBB 2) 3 99958 129 12292529472 157759621488 81350221875 = true) := ⟨by decide +kernel⟩
private def S617 : PLift (segQ (gBB 2) 3 12292529472 157759621488 81350221875 34 61 = true) := ⟨by decide +kernel⟩
private def S618 : PLift (segQ (gBB 2) 3 12292529472 157759621488 81350221875 8 45 = true) := ⟨by decide +kernel⟩
private lemma O619 : gBB 3 45 12292529472 157759621488 81350221875 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 12292529472 157759621488 81350221875 8 99992 45 S618.down (qloop_seg (gBB 2) 3 12292529472 157759621488 81350221875 34 99958 61 S617.down T616.down))

private def C620 : PLift (caseOK 5 1 2 43 3 = true) := ⟨by decide +kernel⟩
private def C621 : PLift (caseOK 5 1 2 43 4 = true) := ⟨by decide +kernel⟩
private def C622 : PLift (caseOK 5 1 2 43 5 = true) := ⟨by decide +kernel⟩
private def C623 : PLift (caseOK 5 1 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH624 : qsR 5 1 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 5 1 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O615)
    · exact (caseOK_of (q := 43) (e := 2) O619)
    · exact C620.down
    · exact C621.down
    · exact C622.down
    · exact C623.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 5 1 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS625 : PLift (qsR 5 1 2 45 22 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 5 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 1 24 QS548.down (qs_split 41 1 23 QH588 (qs_split 43 1 22 QH624 QS625.down))) (by decide +kernel))⟩

private def X88 : PLift (boxOK 5 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def QS627 : PLift (qsR 5 1 4 39 1 = true) := ⟨by decide +kernel⟩
private def T628 : PLift (qloop (gBB 2) 3 99956 131 1535631848 1263760801632 651197746875 = true) := ⟨by decide +kernel⟩
private def S629 : PLift (segQ (gBB 2) 3 1535631848 1263760801632 651197746875 30 71 = true) := ⟨by decide +kernel⟩
private def S630 : PLift (segQ (gBB 2) 3 1535631848 1263760801632 651197746875 14 43 = true) := ⟨by decide +kernel⟩
private lemma O631 : gBB 3 43 1535631848 1263760801632 651197746875 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 1535631848 1263760801632 651197746875 14 99986 43 S630.down (qloop_seg (gBB 2) 3 1535631848 1263760801632 651197746875 30 99956 71 S629.down T628.down))

private def C632 : PLift (caseOK 5 1 4 41 2 = true) := ⟨by decide +kernel⟩
private def C633 : PLift (caseOK 5 1 4 41 3 = true) := ⟨by decide +kernel⟩
private def C634 : PLift (caseOK 5 1 4 41 4 = true) := ⟨by decide +kernel⟩
private def C635 : PLift (caseOK 5 1 4 41 5 = true) := ⟨by decide +kernel⟩
private def C636 : PLift (caseOK 5 1 4 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH637 : qsR 5 1 4 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 5 1 4 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O631)
    · exact C632.down
    · exact C633.down
    · exact C634.down
    · exact C635.down
    · exact C636.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 5 1 4 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T638 : PLift (qloop (gBB 2) 3 99959 127 1464207111 1323939887424 682963490625 = true) := ⟨by decide +kernel⟩
private def S639 : PLift (segQ (gBB 2) 3 1464207111 1323939887424 682963490625 28 71 = true) := ⟨by decide +kernel⟩
private def S640 : PLift (segQ (gBB 2) 3 1464207111 1323939887424 682963490625 13 45 = true) := ⟨by decide +kernel⟩
private lemma O641 : gBB 3 45 1464207111 1323939887424 682963490625 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 1464207111 1323939887424 682963490625 13 99987 45 S640.down (qloop_seg (gBB 2) 3 1464207111 1323939887424 682963490625 28 99959 71 S639.down T638.down))

private def C642 : PLift (caseOK 5 1 4 43 2 = true) := ⟨by decide +kernel⟩
private def C643 : PLift (caseOK 5 1 4 43 3 = true) := ⟨by decide +kernel⟩
private def C644 : PLift (caseOK 5 1 4 43 4 = true) := ⟨by decide +kernel⟩
private def C645 : PLift (caseOK 5 1 4 43 5 = true) := ⟨by decide +kernel⟩
private def C646 : PLift (caseOK 5 1 4 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH647 : qsR 5 1 4 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 5 1 4 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O641)
    · exact C642.down
    · exact C643.down
    · exact C644.down
    · exact C645.down
    · exact C646.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 5 1 4 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS648 : PLift (qsR 5 1 4 45 22 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 5 1 4 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 1 24 QS627.down (qs_split 41 1 23 QH637 (qs_split 43 1 22 QH647 QS648.down))) (by decide +kernel))⟩

private def X90 : PLift (boxOK 5 1 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 5 1 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 5 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def QS650 : PLift (qsR 5 2 2 39 1 = true) := ⟨by decide +kernel⟩
private def T651 : PLift (qloop (gBB 1) 2 99732 805 907304578 2196133938432 1102165715625 = true) := ⟨by decide +kernel⟩
private def S652 : PLift (segQ (gBB 1) 2 907304578 2196133938432 1102165715625 36 733 = true) := ⟨by decide +kernel⟩
private def S653 : PLift (segQ (gBB 1) 2 907304578 2196133938432 1102165715625 135 463 = true) := ⟨by decide +kernel⟩
private def S654 : PLift (segQ (gBB 1) 2 907304578 2196133938432 1102165715625 97 269 = true) := ⟨by decide +kernel⟩
private lemma O655 : gBB 2 49 907304578 2196133938432 1102165715625 = true :=
  gBB_succ (k := 1) (J := 269) (by decide +kernel) (qloop_seg (gBB 1) 2 907304578 2196133938432 1102165715625 97 99903 269 S654.down (qloop_seg (gBB 1) 2 907304578 2196133938432 1102165715625 135 99768 463 S653.down (qloop_seg (gBB 1) 2 907304578 2196133938432 1102165715625 36 99732 733 S652.down T651.down)))

private def H656 : PLift ((gtest 103264047896688 51801788634375 || gBB 2 49 19304352 103264047896688 51801788634375) = true) := ⟨by decide +kernel⟩
private def H657 : PLift ((gtest 4853456003934720 2434684065815625 || gBB 2 49 410730 4853456003934720 2434684065815625) = true) := ⟨by decide +kernel⟩
private def E658 : PLift (eloop (gBB 2) 3 47 42643315187 45752790384 23450334375 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T659 : PLift (qloop (gBB 1) 2 99836 493 804590852 2470650680736 1242867721875 = true) := ⟨by decide +kernel⟩
private def S660 : PLift (segQ (gBB 1) 2 804590852 2470650680736 1242867721875 63 367 = true) := ⟨by decide +kernel⟩
private def S661 : PLift (segQ (gBB 1) 2 804590852 2470650680736 1242867721875 101 165 = true) := ⟨by decide +kernel⟩
private lemma O662 : gBB 2 55 804590852 2470650680736 1242867721875 = true :=
  gBB_succ (k := 1) (J := 165) (by decide +kernel) (qloop_seg (gBB 1) 2 804590852 2470650680736 1242867721875 101 99899 165 S661.down (qloop_seg (gBB 1) 2 804590852 2470650680736 1242867721875 63 99836 367 S660.down T659.down))

private def H663 : PLift ((gtest 130990238869392 65871989259375 || gBB 2 55 15180959 130990238869392 65871989259375) = true) := ⟨by decide +kernel⟩
private def H664 : PLift ((gtest 6942528412868160 3491215430746875 || gBB 2 55 286433 6942528412868160 3491215430746875) = true) := ⟨by decide +kernel⟩
private def E665 : PLift (eloop (gBB 2) 3 53 42643315187 45752790384 23450334375 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T666 : PLift (qloop (gBB 2) 3 99942 159 42643315187 45752790384 23450334375 = true) := ⟨by decide +kernel⟩
private def S667 : PLift (segQ (gBB 2) 3 42643315187 45752790384 23450334375 29 101 = true) := ⟨by decide +kernel⟩
private def S668 : PLift (segQ (gBB 2) 3 42643315187 45752790384 23450334375 14 73 = true) := ⟨by decide +kernel⟩
private def S669 : PLift (segQ (gBB 2) 3 42643315187 45752790384 23450334375 1 71 = true) := ⟨by decide +kernel⟩
private def S670 : PLift (segQ (gBB 2) 3 42643315187 45752790384 23450334375 8 55 = true) := ⟨by decide +kernel⟩
private def S671 : PLift (segQ (gBB 2) 3 42643315187 45752790384 23450334375 2 49 = true) := ⟨by decide +kernel⟩
private def S672 : PLift (segQ (gBB 2) 3 42643315187 45752790384 23450334375 2 43 = true) := ⟨by decide +kernel⟩
private lemma O673 : gBB 3 43 42643315187 45752790384 23450334375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 2 99998 43 S672.down (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 1 99997 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 2196133938432 1102165715625) O655) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (n := 98) (pw := 2209) (s := 2257) H656.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (n := 97) (pw := 103823) (s := 106080) H657.down E658.down)))) (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 2 99995 49 S671.down (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 1 99994 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 2470650680736 1242867721875) O662) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (n := 98) (pw := 2809) (s := 2863) H663.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 42643315187) (num := 45752790384) (den := 23450334375) (n := 97) (pw := 148877) (s := 151740) H664.down E665.down)))) (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 8 99986 55 S670.down (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 1 99985 71 S669.down (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 14 99971 73 S668.down (qloop_seg (gBB 2) 3 42643315187 45752790384 23450334375 29 99942 101 S667.down T666.down))))))))

private def C674 : PLift (caseOK 5 2 2 41 2 = true) := ⟨by decide +kernel⟩
private def C675 : PLift (caseOK 5 2 2 41 3 = true) := ⟨by decide +kernel⟩
private def C676 : PLift (caseOK 5 2 2 41 4 = true) := ⟨by decide +kernel⟩
private def C677 : PLift (caseOK 5 2 2 41 5 = true) := ⟨by decide +kernel⟩
private def C678 : PLift (caseOK 5 2 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH679 : qsR 5 2 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 5 2 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O673)
    · exact C674.down
    · exact C675.down
    · exact C676.down
    · exact C677.down
    · exact C678.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 5 2 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T680 : PLift (qloop (gBB 1) 2 99793 621 865104365 2300711745024 1155929896875 = true) := ⟨by decide +kernel⟩
private def S681 : PLift (segQ (gBB 1) 2 865104365 2300711745024 1155929896875 124 373 = true) := ⟨by decide +kernel⟩
private def S682 : PLift (segQ (gBB 1) 2 865104365 2300711745024 1155929896875 83 207 = true) := ⟨by decide +kernel⟩
private lemma O683 : gBB 2 49 865104365 2300711745024 1155929896875 = true :=
  gBB_succ (k := 1) (J := 207) (by decide +kernel) (qloop_seg (gBB 1) 2 865104365 2300711745024 1155929896875 83 99917 207 S682.down (qloop_seg (gBB 1) 2 865104365 2300711745024 1155929896875 124 99793 373 S681.down T680.down))

private def H684 : PLift ((gtest 108181383510816 54328705153125 || gBB 2 49 18406475 108181383510816 54328705153125) = true) := ⟨by decide +kernel⟩
private def H685 : PLift ((gtest 5084572956503040 2553449142196875 || gBB 2 49 391627 5084572956503040 2553449142196875) = true) := ⟨by decide +kernel⟩
private def E686 : PLift (eloop (gBB 2) 3 47 40659905178 47931494688 24594253125 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T687 : PLift (qloop (gBB 2) 3 99946 153 40659905178 47931494688 24594253125 = true) := ⟨by decide +kernel⟩
private def S688 : PLift (segQ (gBB 2) 3 40659905178 47931494688 24594253125 32 89 = true) := ⟨by decide +kernel⟩
private def S689 : PLift (segQ (gBB 2) 3 40659905178 47931494688 24594253125 9 71 = true) := ⟨by decide +kernel⟩
private def S690 : PLift (segQ (gBB 2) 3 40659905178 47931494688 24594253125 6 59 = true) := ⟨by decide +kernel⟩
private def S691 : PLift (segQ (gBB 2) 3 40659905178 47931494688 24594253125 5 49 = true) := ⟨by decide +kernel⟩
private def S692 : PLift (segQ (gBB 2) 3 40659905178 47931494688 24594253125 1 45 = true) := ⟨by decide +kernel⟩
private lemma O693 : gBB 3 45 40659905178 47931494688 24594253125 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 40659905178 47931494688 24594253125 1 99999 45 S692.down (qloop_seg (gBB 2) 3 40659905178 47931494688 24594253125 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 40659905178) (num := 47931494688) (den := 24594253125) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40659905178) (num := 47931494688) (den := 24594253125) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 2300711745024 1155929896875) O683) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40659905178) (num := 47931494688) (den := 24594253125) (n := 98) (pw := 2209) (s := 2257) H684.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40659905178) (num := 47931494688) (den := 24594253125) (n := 97) (pw := 103823) (s := 106080) H685.down E686.down)))) (qloop_seg (gBB 2) 3 40659905178 47931494688 24594253125 5 99993 49 S691.down (qloop_seg (gBB 2) 3 40659905178 47931494688 24594253125 6 99987 59 S690.down (qloop_seg (gBB 2) 3 40659905178 47931494688 24594253125 9 99978 71 S689.down (qloop_seg (gBB 2) 3 40659905178 47931494688 24594253125 32 99946 89 S688.down T687.down))))))

private def C694 : PLift (caseOK 5 2 2 43 2 = true) := ⟨by decide +kernel⟩
private def C695 : PLift (caseOK 5 2 2 43 3 = true) := ⟨by decide +kernel⟩
private def C696 : PLift (caseOK 5 2 2 43 4 = true) := ⟨by decide +kernel⟩
private def C697 : PLift (caseOK 5 2 2 43 5 = true) := ⟨by decide +kernel⟩
private def C698 : PLift (caseOK 5 2 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH699 : qsR 5 2 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 5 2 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O693)
    · exact C694.down
    · exact C695.down
    · exact C696.down
    · exact C697.down
    · exact C698.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 5 2 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS700 : PLift (qsR 5 2 2 45 27 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 5 2 2 = true) := ⟨box_of (qs_cutA 30 (qs_split 39 1 29 QS650.down (qs_split 41 1 28 QH679 (qs_split 43 1 27 QH699 QS700.down))) (by decide +kernel))⟩

private def X94 : PLift (boxOK 5 2 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 5 2 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 5 2 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 5 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 5 3 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 5 3 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 5 3 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 5 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 5 4 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 5 4 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 5 5 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 5 5 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 5 6 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def QS702 : PLift (qsR 6 1 1 39 1 = true) := ⟨by decide +kernel⟩
private def C703 : PLift (caseOK 6 1 1 41 1 = true) := ⟨by decide +kernel⟩
private def T704 : PLift (qloop (gBB 2) 3 99960 123 51379994396 37690142560 19462828125 = true) := ⟨by decide +kernel⟩
private def S705 : PLift (segQ (gBB 2) 3 51379994396 37690142560 19462828125 17 89 = true) := ⟨by decide +kernel⟩
private def S706 : PLift (segQ (gBB 2) 3 51379994396 37690142560 19462828125 23 43 = true) := ⟨by decide +kernel⟩
private lemma O707 : gBB 3 43 51379994396 37690142560 19462828125 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 51379994396 37690142560 19462828125 23 99977 43 S706.down (qloop_seg (gBB 2) 3 51379994396 37690142560 19462828125 17 99960 89 S705.down T704.down))

private def C708 : PLift (caseOK 6 1 1 41 3 = true) := ⟨by decide +kernel⟩
private def C709 : PLift (caseOK 6 1 1 41 4 = true) := ⟨by decide +kernel⟩
private def C710 : PLift (caseOK 6 1 1 41 5 = true) := ⟨by decide +kernel⟩
private def C711 : PLift (caseOK 6 1 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH712 : qsR 6 1 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 1 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C703.down
    · exact (caseOK_of (q := 41) (e := 2) O707)
    · exact C708.down
    · exact C709.down
    · exact C710.down
    · exact C711.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 6 1 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T713 : PLift (qloop (gBB 2) 3 99964 117 2008599315820 962487680 497859375 = true) := ⟨by decide +kernel⟩
private def S714 : PLift (segQ (gBB 2) 3 2008599315820 962487680 497859375 25 67 = true) := ⟨by decide +kernel⟩
private def S715 : PLift (segQ (gBB 2) 3 2008599315820 962487680 497859375 11 45 = true) := ⟨by decide +kernel⟩
private lemma O716 : gBB 3 45 2008599315820 962487680 497859375 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 2008599315820 962487680 497859375 11 99989 45 S715.down (qloop_seg (gBB 2) 3 2008599315820 962487680 497859375 25 99964 67 S714.down T713.down))

private def C717 : PLift (caseOK 6 1 1 43 2 = true) := ⟨by decide +kernel⟩
private def C718 : PLift (caseOK 6 1 1 43 3 = true) := ⟨by decide +kernel⟩
private def C719 : PLift (caseOK 6 1 1 43 4 = true) := ⟨by decide +kernel⟩
private def C720 : PLift (caseOK 6 1 1 43 5 = true) := ⟨by decide +kernel⟩
private def C721 : PLift (caseOK 6 1 1 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH722 : qsR 6 1 1 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 1 1 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O716)
    · exact C717.down
    · exact C718.down
    · exact C719.down
    · exact C720.down
    · exact C721.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 6 1 1 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS723 : PLift (qsR 6 1 1 45 20 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 6 1 1 = true) := ⟨box_of (qs_cutA 23 (qs_split 39 1 22 QS702.down (qs_split 41 1 21 QH712 (qs_split 43 1 20 QH722 QS723.down))) (by decide +kernel))⟩

private def QS725 : PLift (qsR 6 1 2 39 1 = true) := ⟨by decide +kernel⟩
private def H726 : PLift ((gtest 770086392768 387832453125 || gBB 2 45 2578433011 770086392768 387832453125) = true) := ⟨by decide +kernel⟩
private def H727 : PLift ((gtest 33131216852496 16676795484375 || gBB 2 45 59963558 33131216852496 16676795484375) = true) := ⟨by decide +kernel⟩
private def H728 : PLift ((gtest 1424659826620800 717102205828125 || gBB 2 45 1394501 1424659826620800 717102205828125) = true) := ⟨by decide +kernel⟩
private def E729 : PLift (eloop (gBB 2) 3 43 110872619486 17501963472 9019359375 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T730 : PLift (qloop (gBB 2) 3 99956 131 110872619486 17501963472 9019359375 = true) := ⟨by decide +kernel⟩
private def S731 : PLift (segQ (gBB 2) 3 110872619486 17501963472 9019359375 26 79 = true) := ⟨by decide +kernel⟩
private def S732 : PLift (segQ (gBB 2) 3 110872619486 17501963472 9019359375 4 71 = true) := ⟨by decide +kernel⟩
private def S733 : PLift (segQ (gBB 2) 3 110872619486 17501963472 9019359375 2 67 = true) := ⟨by decide +kernel⟩
private def S734 : PLift (segQ (gBB 2) 3 110872619486 17501963472 9019359375 3 61 = true) := ⟨by decide +kernel⟩
private def S735 : PLift (segQ (gBB 2) 3 110872619486 17501963472 9019359375 4 53 = true) := ⟨by decide +kernel⟩
private def S736 : PLift (segQ (gBB 2) 3 110872619486 17501963472 9019359375 4 45 = true) := ⟨by decide +kernel⟩
private lemma O737 : gBB 3 43 110872619486 17501963472 9019359375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 1 99999 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 110872619486) (num := 17501963472) (den := 9019359375) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 110872619486) (num := 17501963472) (den := 9019359375) (n := 99) (pw := 43) (s := 44) H726.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 110872619486) (num := 17501963472) (den := 9019359375) (n := 98) (pw := 1849) (s := 1893) H727.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 110872619486) (num := 17501963472) (den := 9019359375) (n := 97) (pw := 79507) (s := 81400) H728.down E729.down)))) (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 4 99995 45 S736.down (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 4 99991 53 S735.down (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 3 99988 61 S734.down (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 2 99986 67 S733.down (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 4 99982 71 S732.down (qloop_seg (gBB 2) 3 110872619486 17501963472 9019359375 26 99956 79 S731.down T730.down)))))))

private def T738 : PLift (qloop (gBB 2) 3 99955 133 2704210231 717997215768 369793734375 = true) := ⟨by decide +kernel⟩
private def S739 : PLift (segQ (gBB 2) 3 2704210231 717997215768 369793734375 36 61 = true) := ⟨by decide +kernel⟩
private def S740 : PLift (segQ (gBB 2) 3 2704210231 717997215768 369793734375 9 43 = true) := ⟨by decide +kernel⟩
private lemma O741 : gBB 3 43 2704210231 717997215768 369793734375 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 2704210231 717997215768 369793734375 9 99991 43 S740.down (qloop_seg (gBB 2) 3 2704210231 717997215768 369793734375 36 99955 61 S739.down T738.down))

private def C742 : PLift (caseOK 6 1 2 41 3 = true) := ⟨by decide +kernel⟩
private def C743 : PLift (caseOK 6 1 2 41 4 = true) := ⟨by decide +kernel⟩
private def C744 : PLift (caseOK 6 1 2 41 5 = true) := ⟨by decide +kernel⟩
private def C745 : PLift (caseOK 6 1 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH746 : qsR 6 1 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 1 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O737)
    · exact (caseOK_of (q := 41) (e := 2) O741)
    · exact C742.down
    · exact C743.down
    · exact C744.down
    · exact C745.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 6 1 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H747 : PLift ((gtest 880098734592 444588421875 || gBB 2 49 2249271350 880098734592 444588421875) = true) := ⟨by decide +kernel⟩
private def H748 : PLift ((gtest 41382975916128 20895655828125 || gBB 2 49 47856837 41382975916128 20895655828125) = true) := ⟨by decide +kernel⟩
private def H749 : PLift ((gtest 1945018203448320 982095823921875 || gBB 2 49 1018230 1945018203448320 982095823921875) = true) := ⟨by decide +kernel⟩
private def E750 : PLift (eloop (gBB 2) 3 47 105715753464 18335390304 9459328125 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T751 : PLift (qloop (gBB 2) 3 99959 127 105715753464 18335390304 9459328125 = true) := ⟨by decide +kernel⟩
private def S752 : PLift (segQ (gBB 2) 3 105715753464 18335390304 9459328125 15 97 = true) := ⟨by decide +kernel⟩
private def S753 : PLift (segQ (gBB 2) 3 105715753464 18335390304 9459328125 13 71 = true) := ⟨by decide +kernel⟩
private def S754 : PLift (segQ (gBB 2) 3 105715753464 18335390304 9459328125 2 67 = true) := ⟨by decide +kernel⟩
private def S755 : PLift (segQ (gBB 2) 3 105715753464 18335390304 9459328125 4 59 = true) := ⟨by decide +kernel⟩
private def S756 : PLift (segQ (gBB 2) 3 105715753464 18335390304 9459328125 5 49 = true) := ⟨by decide +kernel⟩
private def S757 : PLift (segQ (gBB 2) 3 105715753464 18335390304 9459328125 1 45 = true) := ⟨by decide +kernel⟩
private lemma O758 : gBB 3 45 105715753464 18335390304 9459328125 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 1 99999 45 S757.down (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 105715753464) (num := 18335390304) (den := 9459328125) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 105715753464) (num := 18335390304) (den := 9459328125) (n := 99) (pw := 47) (s := 48) H747.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 105715753464) (num := 18335390304) (den := 9459328125) (n := 98) (pw := 2209) (s := 2257) H748.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 105715753464) (num := 18335390304) (den := 9459328125) (n := 97) (pw := 103823) (s := 106080) H749.down E750.down)))) (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 5 99993 49 S756.down (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 4 99989 59 S755.down (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 2 99987 67 S754.down (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 13 99974 71 S753.down (qloop_seg (gBB 2) 3 105715753464 18335390304 9459328125 15 99959 97 S752.down T751.down)))))))

private def T759 : PLift (qloop (gBB 2) 3 99958 129 2458505894 788838496488 406751109375 = true) := ⟨by decide +kernel⟩
private def S760 : PLift (segQ (gBB 2) 3 2458505894 788838496488 406751109375 31 67 = true) := ⟨by decide +kernel⟩
private def S761 : PLift (segQ (gBB 2) 3 2458505894 788838496488 406751109375 11 45 = true) := ⟨by decide +kernel⟩
private lemma O762 : gBB 3 45 2458505894 788838496488 406751109375 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 2458505894 788838496488 406751109375 11 99989 45 S761.down (qloop_seg (gBB 2) 3 2458505894 788838496488 406751109375 31 99958 67 S760.down T759.down))

private def C763 : PLift (caseOK 6 1 2 43 3 = true) := ⟨by decide +kernel⟩
private def C764 : PLift (caseOK 6 1 2 43 4 = true) := ⟨by decide +kernel⟩
private def C765 : PLift (caseOK 6 1 2 43 5 = true) := ⟨by decide +kernel⟩
private def C766 : PLift (caseOK 6 1 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH767 : qsR 6 1 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 1 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O758)
    · exact (caseOK_of (q := 43) (e := 2) O762)
    · exact C763.down
    · exact C764.down
    · exact C765.down
    · exact C766.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 6 1 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS768 : PLift (qsR 6 1 2 45 22 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 6 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 1 24 QS725.down (qs_split 41 1 23 QH746 (qs_split 43 1 22 QH767 QS768.down))) (by decide +kernel))⟩

private def X109 : PLift (boxOK 6 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 6 1 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 6 1 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 6 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def QS770 : PLift (qsR 6 2 2 39 1 = true) := ⟨by decide +kernel⟩
private def T771 : PLift (qloop (gBB 2) 3 99941 161 8528663037 228775665384 117251671875 = true) := ⟨by decide +kernel⟩
private def S772 : PLift (segQ (gBB 2) 3 8528663037 228775665384 117251671875 44 73 = true) := ⟨by decide +kernel⟩
private def S773 : PLift (segQ (gBB 2) 3 8528663037 228775665384 117251671875 3 67 = true) := ⟨by decide +kernel⟩
private def S774 : PLift (segQ (gBB 2) 3 8528663037 228775665384 117251671875 12 43 = true) := ⟨by decide +kernel⟩
private lemma O775 : gBB 3 43 8528663037 228775665384 117251671875 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 8528663037 228775665384 117251671875 12 99988 43 S774.down (qloop_seg (gBB 2) 3 8528663037 228775665384 117251671875 3 99985 67 S773.down (qloop_seg (gBB 2) 3 8528663037 228775665384 117251671875 44 99941 73 S772.down T771.down)))

private def C776 : PLift (caseOK 6 2 2 41 2 = true) := ⟨by decide +kernel⟩
private def C777 : PLift (caseOK 6 2 2 41 3 = true) := ⟨by decide +kernel⟩
private def C778 : PLift (caseOK 6 2 2 41 4 = true) := ⟨by decide +kernel⟩
private def C779 : PLift (caseOK 6 2 2 41 5 = true) := ⟨by decide +kernel⟩
private def C780 : PLift (caseOK 6 2 2 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH781 : qsR 6 2 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 41) (e := 1) O775)
    · exact C776.down
    · exact C777.down
    · exact C778.down
    · exact C779.down
    · exact C780.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 6 2 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T782 : PLift (qloop (gBB 2) 3 99946 153 8131981035 239669744688 122971265625 = true) := ⟨by decide +kernel⟩
private def S783 : PLift (segQ (gBB 2) 3 8131981035 239669744688 122971265625 26 101 = true) := ⟨by decide +kernel⟩
private def S784 : PLift (segQ (gBB 2) 3 8131981035 239669744688 122971265625 15 71 = true) := ⟨by decide +kernel⟩
private def S785 : PLift (segQ (gBB 2) 3 8131981035 239669744688 122971265625 9 53 = true) := ⟨by decide +kernel⟩
private def S786 : PLift (segQ (gBB 2) 3 8131981035 239669744688 122971265625 4 45 = true) := ⟨by decide +kernel⟩
private lemma O787 : gBB 3 45 8131981035 239669744688 122971265625 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 8131981035 239669744688 122971265625 4 99996 45 S786.down (qloop_seg (gBB 2) 3 8131981035 239669744688 122971265625 9 99987 53 S785.down (qloop_seg (gBB 2) 3 8131981035 239669744688 122971265625 15 99972 71 S784.down (qloop_seg (gBB 2) 3 8131981035 239669744688 122971265625 26 99946 101 S783.down T782.down))))

private def C788 : PLift (caseOK 6 2 2 43 2 = true) := ⟨by decide +kernel⟩
private def C789 : PLift (caseOK 6 2 2 43 3 = true) := ⟨by decide +kernel⟩
private def C790 : PLift (caseOK 6 2 2 43 4 = true) := ⟨by decide +kernel⟩
private def C791 : PLift (caseOK 6 2 2 43 5 = true) := ⟨by decide +kernel⟩
private def C792 : PLift (caseOK 6 2 2 43 6 = true) := ⟨by decide +kernel⟩
private lemma QH793 : qsR 6 2 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) O787)
    · exact C788.down
    · exact C789.down
    · exact C790.down
    · exact C791.down
    · exact C792.down
  show (smallDiv 43 || (List.range' 1 6).all (fun e => caseOK 6 2 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS794 : PLift (qsR 6 2 2 45 27 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 6 2 2 = true) := ⟨box_of (qs_cutA 30 (qs_split 39 1 29 QS770.down (qs_split 41 1 28 QH781 (qs_split 43 1 27 QH793 QS794.down))) (by decide +kernel))⟩

private def X114 : PLift (boxOK 6 2 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 6 2 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 6 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 6 3 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 6 3 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 6 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 6 4 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 6 5 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 6 5 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 6 6 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 7 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 7 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 7 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 7 1 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 7 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 7 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 7 2 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 7 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 7 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 7 3 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 7 3 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 7 4 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 7 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 7 5 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 8 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 8 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 8 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 8 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 8 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 8 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 8 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 8 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 8 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 8 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 9 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def QS796 : PLift (qsR 9 1 2 39 2 = true) := ⟨by decide +kernel⟩
private def QS797 : PLift (qsR 9 1 2 43 23 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 9 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 39 2 23 QS796.down QS797.down) (by decide +kernel))⟩

private def X150 : PLift (boxOK 9 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 9 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 9 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 9 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 9 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 9 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 9 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 10 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 10 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 10 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 10 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 10 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 10 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 11 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 11 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 11 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 11 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 12 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 12 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 12 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 13 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 14 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 145421055 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 7, 1], [2, 7, 2], [2, 8, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 145421055 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 9 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 9 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 1 8 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 8 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL0 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [2, b2, b3] hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 6, 1], [3, 6, 2], [3, 7, 1], [3, 8, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 145421055 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL1 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [3, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 6, 1], [4, 6, 2], [4, 7, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 145421055 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 8 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 8 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 7 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 7 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL2 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [4, b2, b3] hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 5, 1], [5, 5, 2], [5, 6, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 145421055 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 7 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 7 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL3 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [5, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 4, 1], [6, 4, 2], [6, 5, 1], [6, 5, 2], [6, 6, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 145421055 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL4 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [6, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 145421055 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 5 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 5 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL5 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [7, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 4, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 145421055 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL6 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [8, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 4, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 145421055 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 4 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL7 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [9, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 2, 1], [10, 2, 2], [10, 3, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 145421055 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL8 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [10, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 2, 1], [11, 3, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 145421055 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 4 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 4 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 3 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL9 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [11, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 2, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, fun _ h => nomatch h⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 145421055 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 3 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 3 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 3 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 3 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL10 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [12, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[13, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X170.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 145421055 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 1 2 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 2 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL11 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [13, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[14, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X171.down, fun _ h => nomatch h⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [14, b2, b3]))

private def cover14 : PLift ((allB14).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv14 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b2 b3 < 2 * PF 14 b2 b3) (hs : PF 14 b2 b3 * 145421055 < 10 ^ 21) : boxOK 14 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 2 1 ≤ PF 14 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 2 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 1 2 ≤ PF 14 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 2 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
    omega
  have hm : [14, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [14, b2, b3] ∈ liveL12 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [14, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 145421055 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 14 := by
    by_contra hc
    have k1 : PF 15 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 * 145421055 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 145421055 k1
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
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 39 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 18525 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 2216 := by
    by_contra hc
    have k1 : 2217 * RQ 2217 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 18525 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 18525 * (q * RQ q) = 18525 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 18525 * (2217 * RQ 2217) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 18525 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 39 ^ 7 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 18525 * 39 ^ 7 * RQ 39 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 18525 * 39 ^ 7 * RQ 39 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 39 1089 2 := List.mem_range'.mpr ⟨(q - 39) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    ((30 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) ∨ SF b1 b2 b3 * tN q 4 ≤ 2 * PF b1 b2 b3 * tD q 4 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 145421055 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ qsOK b1 b2 b3 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 39 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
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
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 47 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 145421055 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 145421055 = PF b1 b2 b3 * (39 * 41 * 43 * 45 * 47) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 39 ≤ q1 ^ f1 by omega)) (show 41 ≤ q2 ^ f2 by omega)) (show 43 ≤ q3 ^ f3 by omega)) (show 45 ≤ q4 ^ f4 by omega)) (show 47 ≤ q5 ^ f5 by omega))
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
  have M1 : 18525 * 39 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 39 ≤ q1 ^ f1 by omega)
  have M2 : 18525 * 39 * 41 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 41 ≤ q2 ^ f2 by omega)
  have M3 : 18525 * 39 * 41 * 43 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 43 ≤ q3 ^ f3 by omega)
  have M4 : 18525 * 39 * 41 * 43 * 45 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 45 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS3 hb1 hb2 hb3
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2221) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6100) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 32320) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 886059) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2221) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6100) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 32320) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 886059) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2221) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6100) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 32320) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 886059) sz3 M3 (by norm_num) (by norm_num)) f4
    have ht : tailC 4 q1 (PF b1 b2 b3) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A102

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A102.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S223A102.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, 1), (5, b1), (13, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A102.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A102.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A102.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A102.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
