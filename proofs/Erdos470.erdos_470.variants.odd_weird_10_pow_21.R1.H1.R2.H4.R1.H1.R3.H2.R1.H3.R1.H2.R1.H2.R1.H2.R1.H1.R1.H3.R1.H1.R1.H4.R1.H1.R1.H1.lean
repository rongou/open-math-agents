import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1.R1.H1 (s193, extending the s185 and s188 general gap method). The link fixes the prefix and leaves 5 more primes, the first at least 85. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 23, small sums other than 2, 7, 11, 22 come from divisors of 9123525) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 6 and no hole a multiple of g, or a bounded search showing that n1 times the next primes would have a non-deficient proper divisor. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S193L3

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

/- ### Subset sums grow along a coprime prime power (threshold 23) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t + 23 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 11, 22]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [9]
  | 10 => [1, 9]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [5, 9]
  | 15 => [15]
  | 16 => [1, 15]
  | 17 => [3, 5, 9]
  | 18 => [3, 15]
  | 19 => [1, 3, 15]
  | 20 => [5, 15]
  | 21 => [1, 5, 15]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 11 => 1
  | 22 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 23 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 9123525 % x = 0 ∧ x < 9123525 := by decide

private lemma shift_ok : ∀ b, b < 23 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 9123525 ∣ B) (hB : 9123525 ≤ B) (hb : b < 23) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 9123525 ≤ A) (hP0 : 9123525 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 23 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 23) q
  have hml := Nat.mod_lt (t - 23) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 23 ≤ a ∧ a ≤ 2 * q + 22 ∧
      (b < 23 → bad b = false) ∧ q * b + 23 ≤ t := by
    by_cases hbad : (t - 23) / q < 23 ∧ bad ((t - 23) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 23) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 23) / q) ≤ q * ((t - 23) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 23) / q - shf ((t - 23) / q)) =
          q * ((t - 23) / q) - q * shf ((t - 23) / q) := Nat.mul_sub _ _ _
      exact ⟨23 + (t - 23) % q + q * shf ((t - 23) / q), (t - 23) / q - shf ((t - 23) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨23 + (t - 23) % q, (t - 23) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 23) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 23 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 23 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 9123525 ≤ A) (hP0 : 9123525 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1959/1000 -/

private lemma grow' {A q : ℕ} (hA : 9123525 ≤ A) (hP0 : 9123525 ∣ A) (hP : PP A)
    (hr : 1959 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 85 ≤ q)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1959 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1959 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 85 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 9123525 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1959 * A) = 1959 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1959 * (A * q ^ e) = (1959 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 9123525 ≤ A) (hP0 : 9123525 ∣ A) (hP : PP A)
    (hr : 1959 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 85 ≤ q) (hs : 3 * q + 47 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1959 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 47 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 47 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 9123525 ≤ A) (hP0 : 9123525 ∣ A) (hP : PP A)
    (hr0 : 1959 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 93 ≤ r) (he : 0 < e)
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
  have h1 : 2 * r + 45 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 9123525 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 9123525 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 23 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 46) ||
    containedB [(23, S - P - 23)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1959 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1959 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23].any (fun d => q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) (h : 23 < q) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d hd hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero (by simpa using hc)
  have hd2 : 2 ≤ d ∧ d ≤ 23 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

/- ### A non-deficient proper divisor A1 * q2 * ... (for the few cases with a small gcd) -/

private def loopBB (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, cap, num, den =>
    decide (cap < q ^ k) ||
      (rec (q + 2) (cap / q) (num * (q + 1)) (den * q) && loopBB rec k f (q + 1) cap num den)

private def okBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => decide (2 * den ≤ num) || decide (cap < lo)
  | m + 1, lo, cap, num, den =>
    decide (2 * den ≤ num) || loopBB (okBB m) (m + 2) 100000 lo cap num den

private def segBB (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n + 1, q, cap, num, den =>
    decide (cap < q ^ k) ||
      (rec (q + 2) (cap / q) (num * (q + 1)) (den * q) && segBB rec k n (q + 1) cap num den)

private lemma loop_of_seg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {k cap num den : ℕ} (f : ℕ) : ∀ (n q : ℕ),
    segBB rec k n q cap num den = true → loopBB rec k f (q + n) cap num den = true →
    loopBB rec k (f + n) q cap num den = true
  | 0, _, _, h => h
  | n + 1, q, hs, hl => by
    simp only [segBB, Bool.or_eq_true, Bool.and_eq_true] at hs
    show loopBB rec k ((f + n) + 1) q cap num den = true
    simp only [loopBB, Bool.or_eq_true, Bool.and_eq_true]
    rcases hs with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, loop_of_seg f n (q + 1) h2 ?_⟩
      rw [show q + 1 + n = q + (n + 1) by omega]
      exact hl

private lemma seg_one (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k q cap num den : ℕ)
    (h : rec (q + 2) (cap / q) (num * (q + 1)) (den * q) = true) : segBB rec k 1 q cap num den = true := by
  simp only [segBB, h, Bool.and_self, Bool.or_true]

private lemma okBB_of_loop (m lo cap num den : ℕ)
    (h : loopBB (okBB m) (m + 2) 100000 lo cap num den = true) : okBB (m + 1) lo cap num den = true := by
  simp only [okBB, h, Bool.or_true]

private def chainC : ℕ → List ℕ → ℕ → Prop
  | lo, [], z => lo ≤ z
  | lo, y :: ys, z => lo ≤ y ∧ chainC (y + 2) ys z

private lemma chain_pow : ∀ (ys : List ℕ) (lo z : ℕ), chainC lo ys z → lo ^ (ys.length + 1) ≤ ys.prod * z
  | [], lo, z, h => by
    simp only [chainC] at h
    simpa using h
  | y :: ys, lo, z, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := chain_pow ys (y + 2) z h2
    have k1 : lo ^ (ys.length + 1) ≤ (y + 2) ^ (ys.length + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo * lo ^ (ys.length + 1) ≤ y * (ys.prod * z) := Nat.mul_le_mul h1 (k1.trans ih)
    have e1 : lo ^ ((y :: ys).length + 1) = lo * lo ^ (ys.length + 1) := by
      rw [List.length_cons, pow_succ' lo (ys.length + 1)]
    have e2 : (y :: ys).prod * z = y * (ys.prod * z) := by rw [List.prod_cons]; ring
    rw [e1, e2]; exact k2

private lemma prod_le_succ : ∀ ys : List ℕ, ys.prod ≤ (ys.map (· + 1)).prod
  | [] => le_refl _
  | y :: ys => by
    simp only [List.prod_cons, List.map_cons]
    exact Nat.mul_le_mul (by omega) (prod_le_succ ys)

private lemma okBB_sound : ∀ (m lo cap num den : ℕ) (ys : List ℕ) (z : ℕ), 0 < lo →
    okBB m lo cap num den = true → ys.length = m → chainC lo ys z → ys.prod * z ≤ cap →
    2 * (den * ys.prod) ≤ num * (ys.map (· + 1)).prod := by
  intro m
  induction m with
  | zero =>
    intro lo cap num den ys z hlo h hl hc hcap
    cases ys with
    | nil =>
      simp only [okBB, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [chainC] at hc
      simp only [List.prod_nil, List.map_nil, mul_one, one_mul] at hcap ⊢
      omega
    | cons y ys => simp at hl
  | succ m ih =>
    intro lo cap num den ys z hlo h hl hc hcap
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hl' : ys.length = m := by simpa using hl
      obtain ⟨hy, hc'⟩ := hc
      simp only [okBB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have k1 := prod_le_succ (y :: ys)
        have k2 := Nat.mul_le_mul h k1
        calc 2 * (den * (y :: ys).prod) = 2 * den * (y :: ys).prod := by ring
          _ ≤ num * ((y :: ys).map (· + 1)).prod := k2
      · have key : ∀ f q, 0 < q → q ≤ y → loopBB (okBB m) (m + 2) f q cap num den = true →
            2 * (den * (y :: ys).prod) ≤ num * ((y :: ys).map (· + 1)).prod := by
          intro f
          induction f with
          | zero => intro q _ _ h; simp [loopBB] at h
          | succ f ihf =>
            intro q hq0 hqy h
            simp only [loopBB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with h | ⟨h1, h2⟩
            · exfalso
              have cp := chain_pow ys (y + 2) z hc'
              have k1 : q ^ (m + 2) ≤ y ^ (m + 2) := Nat.pow_le_pow_left hqy _
              have k2 : y ^ (ys.length + 1) ≤ (y + 2) ^ (ys.length + 1) := Nat.pow_le_pow_left (by omega) _
              have k3 : y ^ (m + 2) = y * y ^ (ys.length + 1) := by rw [hl', pow_succ' y (m + 1)]
              have k4 : y * y ^ (ys.length + 1) ≤ y * (ys.prod * z) := Nat.mul_le_mul_left y (k2.trans cp)
              have k5 : (y :: ys).prod * z = y * (ys.prod * z) := by rw [List.prod_cons]; ring
              omega
            · by_cases hqe : q = y
              · subst hqe
                have hcap' : ys.prod * z ≤ cap / q := by
                  rw [Nat.le_div_iff_mul_le hq0]
                  have k5 : (q :: ys).prod * z = q * (ys.prod * z) := by rw [List.prod_cons]; ring
                  rw [k5] at hcap
                  calc ys.prod * z * q = q * (ys.prod * z) := by ring
                    _ ≤ cap := hcap
                have := ih (q + 2) (cap / q) (num * (q + 1)) (den * q) ys z (by omega) h1 hl' hc' hcap'
                simp only [List.prod_cons, List.map_cons]
                calc 2 * (den * (q * ys.prod)) = 2 * (den * q * ys.prod) := by ring
                  _ ≤ num * (q + 1) * (ys.map (· + 1)).prod := this
                  _ = num * ((q + 1) * (ys.map (· + 1)).prod) := by ring
              · exact ihf (q + 1) (by omega) (by omega) h2
        exact key 100000 lo hlo hy h

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- The link: n = 3^2 * 5^e * 23^e * 41^e * 43^e times 5 further primes, the first at least 85. -/

private def PF (b1 b2 b3 b4 : ℕ) : ℕ := 3 ^ 2 * 5 ^ b1 * 23 ^ b2 * 41 ^ b3 * 43 ^ b4

private def SF (b1 b2 b3 b4 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 5 b1 * sigmaPE 23 b2 * sigmaPE 41 b3 * sigmaPE 43 b4

private lemma sigPF (b1 b2 b3 b4 : ℕ) : ∑ d ∈ (PF b1 b2 b3 b4).divisors, d = SF b1 b2 b3 b4 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 5 ^ b1 * 23 ^ b2 * 41 ^ b3) (q := 43) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ 2 * 5 ^ b1 * 23 ^ b2) (q := 41) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 5 ^ b1) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 b4 q : ℕ} (hq : q.Prime) (h : 43 < q) : ¬ q ∣ PF b1 b2 b3 b4 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 9123525 ≤ PF b1 b2 b3 b4 := by
  unfold PF
  calc (9123525 : ℕ) = 3 ^ 2 * 5 ^ 2 * 23 ^ 1 * 41 ^ 1 * 43 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 5 ^ b1 * 23 ^ b2 * 41 ^ b3 * 43 ^ b4 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 9123525 ∣ PF b1 b2 b3 b4 := by
  unfold PF
  rw [show (9123525 : ℕ) = 3 ^ 2 * 5 ^ 2 * 23 ^ 1 * 41 ^ 1 * 43 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 23 hb2)) (pow_dvd_pow 41 hb3)) (pow_dvd_pow 43 hb4))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 _b4 q : ℕ) : Bool :=
  (decide (115 ≤ q))

private def caseOK (b1 b2 b3 b4 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 b4 q ||
  (decide (6 ≤ Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e)))) ||
  okBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e)

private def qsR (b1 b2 b3 b4 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 3).all (fun e => caseOK b1 b2 b3 b4 q e))

private def qsOK (b1 b2 b3 b4 : ℕ) : Bool := qsR b1 b2 b3 b4 85 277

private def boxOK (b1 b2 b3 b4 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 * 5569965765 < 10 ^ 21) || decide (2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4) ||
    (baseOK (PF b1 b2 b3 b4) (SF b1 b2 b3 b4) [(3, 2), (5, b1), (23, b2), (41, b3), (43, b4)] && qsOK b1 b2 b3 b4)

private def baseB (b1 b2 b3 b4 : ℕ) : Bool := baseOK (PF b1 b2 b3 b4) (SF b1 b2 b3 b4) [(3, 2), (5, b1), (23, b2), (41, b3), (43, b4)]

private lemma box_of {b1 b2 b3 b4 : ℕ} (hb : baseB b1 b2 b3 b4 = true) (hq : qsOK b1 b2 b3 b4 = true) : boxOK b1 b2 b3 b4 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 b4 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 b4 lo a = true) (h2 : qsR b1 b2 b3 b4 (lo + 2 * a) c = true) : qsR b1 b2 b3 b4 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 b4 q e : ℕ} (h : okBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) = true) : caseOK b1 b2 b3 b4 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true]

private def X0 : PLift (boxOK 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 2 1 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 2 1 1 3 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 2 1 2 1 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 2 1 2 2 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 2 1 3 1 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 2 2 1 1 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 2 2 1 2 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 2 2 1 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 2 3 1 1 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 2 4 1 1 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 3 1 1 2 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 3 1 1 3 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 3 1 2 1 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 1 2 2 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 3 1 3 1 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 3 2 1 1 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 3 2 1 2 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 2 2 1 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 3 1 1 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 4 1 1 1 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 4 1 1 2 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 4 1 2 1 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 4 2 1 1 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 4 3 1 1 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 5 1 1 1 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 5 1 1 2 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 5 1 2 1 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 5 2 1 1 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 6 1 1 1 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 6 2 1 1 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 7 1 1 1 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 8 1 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3, b4] => boxOK b1 b2 b3 b4
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3, b4] => decide (PF b1 b2 b3 b4 * 5569965765 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 1, 3], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 3, 1], [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 2, 1], [2, 3, 1, 1], [2, 4, 1, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [2, b2, b3, b4])))

private lemma cover2 : (allB2).filter liveP = liveL0 := by decide +kernel

private lemma boxv2 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 2 b2 b3 b4 < 2 * PF 2 b2 b3 b4) (hs : PF 2 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 2 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 2 5 1 1 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 5 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 2 1 4 1 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 1 4 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 2 1 1 4 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 4 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [2, b2, b3, b4] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [2, b2, b3, b4] ∈ liveL0 := by
    rw [← cover2]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 _ hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 3, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 2, 1], [3, 3, 1, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [3, b2, b3, b4])))

private lemma cover3 : (allB3).filter liveP = liveL1 := by decide +kernel

private lemma boxv3 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 3 b2 b3 b4 < 2 * PF 3 b2 b3 b4) (hs : PF 3 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 3 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 3 4 1 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 4 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 3 1 4 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 4 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 3 1 1 4 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 4 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [3, b2, b3, b4] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b2, b3, b4] ∈ liveL1 := by
    rw [← cover3]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 _ hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 2, 1], [4, 2, 1, 1], [4, 3, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [4, b2, b3, b4])))

private lemma cover4 : (allB4).filter liveP = liveL2 := by decide +kernel

private lemma boxv4 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 4 b2 b3 b4 < 2 * PF 4 b2 b3 b4) (hs : PF 4 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 4 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 4 1 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 4 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 4 1 3 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 3 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 4 1 1 3 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 3 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [4, b2, b3, b4] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b2, b3, b4] ∈ liveL2 := by
    rw [← cover4]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 2, 1], [5, 2, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [5, b2, b3, b4])))

private lemma cover5 : (allB5).filter liveP = liveL3 := by decide +kernel

private lemma boxv5 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 5 b2 b3 b4 < 2 * PF 5 b2 b3 b4) (hs : PF 5 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 5 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 3 1 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 3 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 1 3 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 3 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 1 1 3 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 3 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [5, b2, b3, b4] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b2, b3, b4] ∈ liveL3 := by
    rw [← cover5]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 _ hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 2, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, fun _ h => nomatch h⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [6, b2, b3, b4])))

private lemma cover6 : (allB6).filter liveP = liveL4 := by decide +kernel

private lemma boxv6 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 6 b2 b3 b4 < 2 * PF 6 b2 b3 b4) (hs : PF 6 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 6 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 6 3 1 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 3 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 6 1 2 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 2 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 6 1 1 2 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 2 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [6, b2, b3, b4] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b2, b3, b4] ∈ liveL4 := by
    rw [← cover6]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X32.down, fun _ h => nomatch h⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [7, b2, b3, b4])))

private lemma cover7 : (allB7).filter liveP = liveL5 := by decide +kernel

private lemma boxv7 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 7 b2 b3 b4 < 2 * PF 7 b2 b3 b4) (hs : PF 7 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 7 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 2 1 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 2 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 1 2 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 2 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 1 1 2 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 2 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [7, b2, b3, b4] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b2, b3, b4] ∈ liveL5 := by
    rw [← cover7]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X33.down, fun _ h => nomatch h⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [8, b2, b3, b4])))

private lemma cover8 : (allB8).filter liveP = liveL6 := by decide +kernel

private lemma boxv8 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 8 b2 b3 b4 < 2 * PF 8 b2 b3 b4) (hs : PF 8 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK 8 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 8 2 1 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 2 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 8 1 2 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 2 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 8 1 1 2 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 2 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  have hm : [8, b2, b3, b4] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b2, b3, b4] ∈ liveL6 := by
    rw [← cover8]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 _ hlv

private lemma box_all {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hs : PF b1 b2 b3 b4 * 5569965765 < 10 ^ 21) : boxOK b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 9 1 1 1 ≤ PF b1 b2 b3 b4 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 1 * 5569965765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 5569965765 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3 b4) (2 * PF b1 b2 b3 b4) with hna | hab
  · interval_cases b1
    · exact boxv2 hb2 hb3 hb4 hna hs
    · exact boxv3 hb2 hb3 hb4 hna hs
    · exact boxv4 hb2 hb3 hb4 hna hs
    · exact boxv5 hb2 hb3 hb4 hna hs
    · exact boxv6 hb2 hb3 hb4 hna hs
    · exact boxv7 hb2 hb3 hb4 hna hs
    · exact boxv8 hb2 hb3 hb4 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 b4 q e : ℕ} (h : qsOK b1 b2 b3 b4 = true) (hq : q.Prime) (hlo : 85 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) (hP : 9123525 ≤ PF b1 b2 b3 b4) : caseOK b1 b2 b3 b4 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 638 := by
    by_contra hc
    have k1 : 639 * RQ 639 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 9123525 * (q * RQ q) ≤ PF b1 b2 b3 b4 * q ^ e * RQ q := by
      calc 9123525 * (q * RQ q) = 9123525 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 b4 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 9123525 * (639 * RQ 639) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 9123525 k1
    omega
  have heq : e ≤ 3 := by
    by_contra hc
    have k1 : 85 ^ 4 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 9123525 * 85 ^ 4 * RQ 85 ≤ PF b1 b2 b3 b4 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 9123525 * 85 ^ 4 * RQ 85 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 85 277 2 := List.mem_range'.mpr ⟨(q - 85) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq (by omega)
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 b4 q e : ℕ} (h : caseOK b1 b2 b3 b4 q e = true) (hs : PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 b4 q = false) :
    (6 ≤ Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e))) = true) ∨
    okBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 b4 : ℕ} (h : boxOK b1 b2 b3 b4 = true) (hs : PF b1 b2 b3 b4 * 5569965765 < 10 ^ 21) :
    2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4 ∨ (baseOK (PF b1 b2 b3 b4) (SF b1 b2 b3 b4) [(3, 2), (5, b1), (23, b2), (41, b3), (43, b4)] = true ∧ qsOK b1 b2 b3 b4 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 b4 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 85 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 b4 q1 = false)
    (hlt : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 87 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 89 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 91 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 93 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3 hb4
  have hPd := P0_dvd hb1 hb2 hb3 hb4
  have hPpos : 0 < PF b1 b2 b3 b4 := by omega
  have s0 : PF b1 b2 b3 b4 * 5569965765 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * 5569965765 = PF b1 b2 b3 b4 * (85 * 87 * 89 * 91 * 93) := by norm_num
      _ ≤ PF b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 85 ≤ q1 ^ f1 by omega)) (show 87 ≤ q2 ^ f2 by omega)) (show 89 ≤ q3 ^ f3 by omega)) (show 91 ≤ q4 ^ f4 by omega)) (show 93 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 b4 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 b4 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 b4 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ 5 = PF b1 b2 b3 b4 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 = PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 9123525 * 85 ≤ PF b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (show 85 ≤ q1 ^ f1 by omega)
  have M2 : 9123525 * 85 * 87 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 87 ≤ q2 ^ f2 by omega)
  have M3 : 9123525 * 85 * 87 * 89 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 89 ≤ q3 ^ f3 by omega)
  have M4 : 9123525 * 85 * 87 * 89 * 91 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 91 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 b4 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 b4 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 b4 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 hb4 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3 b4) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1).divisors, d = SF b1 b2 b3 b4 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 b4 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 643) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1066) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2457) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 12905) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have hpos1 : 0 < PF b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_pos hPpos (pow_pos z1 _)
    have hcap : ([q2, q3, q4]).prod * q5 ≤ (10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q1 ^ f1) := by
      rw [Nat.le_div_iff_mul_le hpos1]
      have : PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * q3 * q4 * q5) ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        calc PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * q3 * q4 * q5) ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q3 ≤ q3 ^ f3 by omega)) (show q4 ≤ q4 ^ f4 by omega)) (show q5 ≤ q5 ^ f5 by omega))
          _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      have e : ([q2, q3, q4]).prod * q5 * (PF b1 b2 b3 b4 * q1 ^ f1) = PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * q3 * q4 * q5) := by simp only [List.prod_cons, List.prod_nil]; ring
      omega
    have bb := okBB_sound 3 (q1 + 2) _ _ _ [q2, q3, q4] q5 (by omega) hbb rfl
      (by simp only [chainC]; exact ⟨by omega, by omega, by omega, by omega⟩) hcap
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil] at bb
    have hσd : ∑ x ∈ (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1).divisors, x = SF b1 b2 b3 b4 * sigmaPE q1 f1 * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      rw [sig_mul_pow (A := PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1) hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))) 1,
        sig_mul_pow (A := PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 1) hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))) 1,
        sig_mul_pow (A := PF b1 b2 b3 b4 * q1 ^ f1) hp2 (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))) 1,
        hσ1]
      simp only [sigmaPE_one]
    have hdd : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow q2 hf2)) (pow_dvd_pow q3 hf3)) (pow_dvd_pow q4 hf4)
    have hle := Nat.le_of_dvd hApos hdd
    refine nd_contra hdef (d := PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1) (Dvd.dvd.mul_right hdd _) (by omega) ?_
    rw [hσd]
    calc 2 * (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1) = 2 * (PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * (q3 * (q4 * 1)))) := by ring
      _ ≤ _ := bb
      _ = _ := by ring

end Erdos470S193L3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  have prem0 := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S193L3.covB b1 b2 b3 b4 q1 = true
  · simp only [Erdos470S193L3.covB, decide_eq_true_eq] at hcv
    obtain hx0 := hcv
    exact prem0 [(3, 2), (5, b1), (23, b2), (41, b3), (43, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S193L3.covB b1 b2 b3 b4 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S193L3.PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S193L3.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S193L3.mainC hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
