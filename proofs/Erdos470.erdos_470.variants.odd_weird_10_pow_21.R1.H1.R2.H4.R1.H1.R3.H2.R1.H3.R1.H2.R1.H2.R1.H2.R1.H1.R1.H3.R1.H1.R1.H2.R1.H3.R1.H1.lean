import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 23, small sums other than 2, 7, 11, 22 come from divisors of 150075) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 10 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S199A157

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
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 150075 % x = 0 ∧ x < 150075 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 150075 ∣ B) (hB : 150075 ≤ B) (hb : b < 23) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 150075 ≤ A) (hP0 : 150075 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 150075 ≤ A) (hP0 : 150075 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1933/1000 -/

private lemma grow' {A q : ℕ} (hA : 150075 ≤ A) (hP0 : 150075 ∣ A) (hP : PP A)
    (hr : 1933 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1933 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1933 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 150075 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1933 * A) = 1933 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1933 * (A * q ^ e) = (1933 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 150075 ≤ A) (hP0 : 150075 ∣ A) (hP : PP A)
    (hr : 1933 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 3 * q + 49 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1933 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 49 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 49 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 150075 ≤ A) (hP0 : 150075 ∣ A) (hP : PP A)
    (hr0 : 1933 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 41 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 10 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 10 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 45 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 150075 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 150075 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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
  decide (1933 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1933 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  decide (2 * den ≤ num) || (decide (10 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (2 * min cap ((2 * A - 1) / d) + 45 + A ≤ S) &&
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

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) ||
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
      PP A ∧ 1933 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 150075 ≤ A → 150075 ∣ A → 41 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 10 ≤ g → holesOK g = true →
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
    2 * r + 45 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 150075 ≤ A) (hP0 : 150075 ∣ A) (hP : PP A)
    (hr0 : 1933 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 150075 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 150075 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 23 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 150075 ≤ A → 150075 ∣ A → 31 ≤ lo → 41 ≤ lo + 2 * k →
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
    have hAq : 150075 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd hqlo h

/- The link: n = 3^2 * 5^e * 23^e * 29^e times 6 further primes, the first at least 31. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 5 ^ b1 * 23 ^ b2 * 29 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 5 b1 * sigmaPE 23 b2 * sigmaPE 29 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 5 ^ b1 * 23 ^ b2) (q := 29) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 5 ^ b1) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 29 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 150075 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (150075 : ℕ) = 3 ^ 2 * 5 ^ 2 * 23 ^ 1 * 29 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 5 ^ b1 * 23 ^ b2 * 29 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 150075 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (150075 : ℕ) = 3 ^ 2 * 5 ^ 2 * 23 ^ 1 * 29 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 23 hb2)) (pow_dvd_pow 29 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 b3 q : ℕ) : Bool :=
  (b3 == 2 && decide (75 ≤ q))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  (decide (10 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 31 199

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 2118331215 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 2), (5, b1), (23, b2), (29, b3)] && qsOK b1 b2 b3)

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 2), (5, b1), (23, b2), (29, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true]

private def X0 : PLift (boxOK 2 1 1 = true) := ⟨by decide +kernel⟩
private def XB1 : PLift (baseB 2 1 2 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 2 1 2 31 15 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 2) 3 99857 415 29659245176 66855340032 33716299725 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 2) 3 29659245176 66855340032 33716299725 66 283 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 2) 3 29659245176 66855340032 33716299725 77 129 = true) := ⟨by decide +kernel⟩
private lemma O6 : gBB 3 129 29659245176 66855340032 33716299725 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 29659245176 66855340032 33716299725 77 99923 129 S5.down (qloop_seg (gBB 2) 3 29659245176 66855340032 33716299725 66 99857 283 S4.down T3.down))

private def E7 : PLift (eloop (gBB 3) 4 127 3766724137460 522307344 265482675 99 16129 16257 = true) := ⟨by decide +kernel⟩
private def T8 : PLift (qloop (gBB 2) 3 99877 399 24945192963 79390716288 40087883925 = true) := ⟨by decide +kernel⟩
private def S9 : PLift (segQ (gBB 2) 3 24945192963 79390716288 40087883925 58 283 = true) := ⟨by decide +kernel⟩
private def S10 : PLift (segQ (gBB 2) 3 24945192963 79390716288 40087883925 28 227 = true) := ⟨by decide +kernel⟩
private def S11 : PLift (segQ (gBB 2) 3 24945192963 79390716288 40087883925 37 153 = true) := ⟨by decide +kernel⟩
private lemma O12 : gBB 3 153 24945192963 79390716288 40087883925 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 24945192963 79390716288 40087883925 37 99963 153 S11.down (qloop_seg (gBB 2) 3 24945192963 79390716288 40087883925 28 99935 227 S10.down (qloop_seg (gBB 2) 3 24945192963 79390716288 40087883925 58 99877 283 S9.down T8.down)))

private def E13 : PLift (eloop (gBB 3) 4 151 3766724137460 522307344 265482675 99 22801 22953 = true) := ⟨by decide +kernel⟩
private def T14 : PLift (qloop (gBB 2) 3 99882 395 23991873487 82524560352 41680779975 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segQ (gBB 2) 3 23991873487 82524560352 41680779975 59 277 = true) := ⟨by decide +kernel⟩
private def S16 : PLift (segQ (gBB 2) 3 23991873487 82524560352 41680779975 27 223 = true) := ⟨by decide +kernel⟩
private def S17 : PLift (segQ (gBB 2) 3 23991873487 82524560352 41680779975 32 159 = true) := ⟨by decide +kernel⟩
private lemma O18 : gBB 3 159 23991873487 82524560352 41680779975 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 23991873487 82524560352 41680779975 32 99968 159 S17.down (qloop_seg (gBB 2) 3 23991873487 82524560352 41680779975 27 99941 223 S16.down (qloop_seg (gBB 2) 3 23991873487 82524560352 41680779975 59 99882 277 S15.down T14.down)))

private def E19 : PLift (eloop (gBB 3) 4 157 3766724137460 522307344 265482675 99 24649 24807 = true) := ⟨by decide +kernel⟩
private def T20 : PLift (qloop (gBB 2) 3 99887 391 23108737039 85658404416 43273676025 = true) := ⟨by decide +kernel⟩
private def S21 : PLift (segQ (gBB 2) 3 23108737039 85658404416 43273676025 30 331 = true) := ⟨by decide +kernel⟩
private def S22 : PLift (segQ (gBB 2) 3 23108737039 85658404416 43273676025 30 271 = true) := ⟨by decide +kernel⟩
private def S23 : PLift (segQ (gBB 2) 3 23108737039 85658404416 43273676025 24 223 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 2) 3 23108737039 85658404416 43273676025 29 165 = true) := ⟨by decide +kernel⟩
private lemma O25 : gBB 3 165 23108737039 85658404416 43273676025 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 23108737039 85658404416 43273676025 29 99971 165 S24.down (qloop_seg (gBB 2) 3 23108737039 85658404416 43273676025 24 99947 223 S23.down (qloop_seg (gBB 2) 3 23108737039 85658404416 43273676025 30 99917 271 S22.down (qloop_seg (gBB 2) 3 23108737039 85658404416 43273676025 30 99887 331 S21.down T20.down))))

private def E26 : PLift (eloop (gBB 3) 4 163 3766724137460 522307344 265482675 99 26569 26733 = true) := ⟨by decide +kernel⟩
private def T27 : PLift (qloop (gBB 2) 3 99901 381 20810630593 95059936608 48052364175 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segQ (gBB 2) 3 20810630593 95059936608 48052364175 11 359 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 2) 3 20810630593 95059936608 48052364175 44 271 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 2) 3 20810630593 95059936608 48052364175 24 223 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 2) 3 20810630593 95059936608 48052364175 20 183 = true) := ⟨by decide +kernel⟩
private lemma O32 : gBB 3 183 20810630593 95059936608 48052364175 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 20810630593 95059936608 48052364175 20 99980 183 S31.down (qloop_seg (gBB 2) 3 20810630593 95059936608 48052364175 24 99956 223 S30.down (qloop_seg (gBB 2) 3 20810630593 95059936608 48052364175 44 99912 271 S29.down (qloop_seg (gBB 2) 3 20810630593 95059936608 48052364175 11 99901 359 S28.down T27.down))))

private def E33 : PLift (eloop (gBB 3) 4 181 3766724137460 522307344 265482675 99 32761 32943 = true) := ⟨by decide +kernel⟩
private def T34 : PLift (qloop (gBB 2) 3 99910 375 19516705375 101327624736 51238156275 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 2) 3 19516705375 101327624736 51238156275 36 303 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 2) 3 19516705375 101327624736 51238156275 31 241 = true) := ⟨by decide +kernel⟩
private def S37 : PLift (segQ (gBB 2) 3 19516705375 101327624736 51238156275 23 195 = true) := ⟨by decide +kernel⟩
private lemma O38 : gBB 3 195 19516705375 101327624736 51238156275 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 19516705375 101327624736 51238156275 23 99977 195 S37.down (qloop_seg (gBB 2) 3 19516705375 101327624736 51238156275 31 99946 241 S36.down (qloop_seg (gBB 2) 3 19516705375 101327624736 51238156275 36 99910 303 S35.down T34.down)))

private def E39 : PLift (eloop (gBB 3) 4 193 3766724137460 522307344 265482675 99 37249 37443 = true) := ⟨by decide +kernel⟩
private def T40 : PLift (qloop (gBB 2) 3 99923 367 17851773163 110729156928 56016844425 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segQ (gBB 2) 3 17851773163 110729156928 56016844425 45 277 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 2) 3 17851773163 110729156928 56016844425 32 213 = true) := ⟨by decide +kernel⟩
private lemma O43 : gBB 3 213 17851773163 110729156928 56016844425 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 17851773163 110729156928 56016844425 32 99968 213 S42.down (qloop_seg (gBB 2) 3 17851773163 110729156928 56016844425 45 99923 277 S41.down T40.down))

private def E44 : PLift (eloop (gBB 3) 4 211 3766724137460 522307344 265482675 99 44521 44733 = true) := ⟨by decide +kernel⟩
private def T45 : PLift (qloop (gBB 3) 4 99867 329 3766724137460 522307344 265482675 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 18 293 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 26 241 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 14 213 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 8 195 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 5 183 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 8 165 = true) := ⟨by decide +kernel⟩
private def S52 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 2 159 = true) := ⟨by decide +kernel⟩
private def S53 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 2 153 = true) := ⟨by decide +kernel⟩
private def S54 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 11 129 = true) := ⟨by decide +kernel⟩
private def S55 : PLift (segQ (gBB 3) 4 3766724137460 522307344 265482675 32 63 = true) := ⟨by decide +kernel⟩
private lemma O56 : gBB 4 63 3766724137460 522307344 265482675 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 32 99968 63 S55.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99967 127 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 127) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 66855340032 33716299725) O6) E7.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 11 99956 129 S54.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99955 151 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 151) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 151) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 151) (s := 152) (rec_ok (a := gtest 79390716288 40087883925) O12) E13.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 2 99953 153 S53.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99952 157 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 157) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 157) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 82524560352 41680779975) O18) E19.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 2 99950 159 S52.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99949 163 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 163) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 163) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 85658404416 43273676025) O25) E26.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 8 99941 165 S51.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99940 181 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 181) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 181) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 95059936608 48052364175) O32) E33.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 5 99935 183 S50.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99934 193 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 193) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 193) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 101327624736 51238156275) O38) E39.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 8 99926 195 S49.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 1 99925 211 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3766724137460) (num := 522307344) (den := 265482675) (q := 211) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 211) (cap := 3766724137460) (num := 522307344) (den := 265482675) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 110729156928 56016844425) O43) E44.down)) (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 14 99911 213 S48.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 26 99885 241 S47.down (qloop_seg (gBB 3) 4 3766724137460 522307344 265482675 18 99867 293 S46.down T45.down)))))))))))))))))

private def C57 : PLift (caseOK 2 1 2 61 2 = true) := ⟨by decide +kernel⟩
private def C58 : PLift (caseOK 2 1 2 61 3 = true) := ⟨by decide +kernel⟩
private def C59 : PLift (caseOK 2 1 2 61 4 = true) := ⟨by decide +kernel⟩
private def C60 : PLift (caseOK 2 1 2 61 5 = true) := ⟨by decide +kernel⟩
private lemma QH61 : qsR 2 1 2 61 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 2 1 2 61 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 61) (e := 1) O56)
    · exact C57.down
    · exact C58.down
    · exact C59.down
    · exact C60.down
  show (smallDiv 61 || (List.range' 1 5).all (fun e => caseOK 2 1 2 61 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS62 : PLift (qsR 2 1 2 63 5 = true) := ⟨by decide +kernel⟩
private def T63 : PLift (qloop (gBB 2) 3 99837 425 32448831010 61093110624 30817751175 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 2) 3 32448831010 61093110624 30817751175 26 373 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 2) 3 32448831010 61093110624 30817751175 45 283 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 2) 3 32448831010 61093110624 30817751175 21 241 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segQ (gBB 2) 3 32448831010 61093110624 30817751175 71 99 = true) := ⟨by decide +kernel⟩
private lemma O68 : gBB 3 99 32448831010 61093110624 30817751175 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 32448831010 61093110624 30817751175 71 99929 99 S67.down (qloop_seg (gBB 2) 3 32448831010 61093110624 30817751175 21 99908 241 S66.down (qloop_seg (gBB 2) 3 32448831010 61093110624 30817751175 45 99863 283 S65.down (qloop_seg (gBB 2) 3 32448831010 61093110624 30817751175 26 99837 373 S64.down T63.down))))

private def H69 : PLift ((gtest 5926655129616 2989321863975 || gBB 3 99 334524031 5926655129616 2989321863975) = true) := ⟨by decide +kernel⟩
private def E70 : PLift (eloop (gBB 3) 4 97 3147536608014 623399088 317708775 98 912673 922180 = true) := ⟨by decide +kernel⟩
private def T71 : PLift (qloop (gBB 2) 3 99843 419 30558607844 64833505152 32724003825 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 2) 3 30558607844 64833505152 32724003825 58 303 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segQ (gBB 2) 3 30558607844 64833505152 32724003825 16 271 = true) := ⟨by decide +kernel⟩
private def S74 : PLift (segQ (gBB 2) 3 30558607844 64833505152 32724003825 24 223 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segQ (gBB 2) 3 30558607844 64833505152 32724003825 59 105 = true) := ⟨by decide +kernel⟩
private lemma O76 : gBB 3 105 30558607844 64833505152 32724003825 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 30558607844 64833505152 32724003825 59 99941 105 S75.down (qloop_seg (gBB 2) 3 30558607844 64833505152 32724003825 24 99917 223 S74.down (qloop_seg (gBB 2) 3 30558607844 64833505152 32724003825 16 99901 271 S73.down (qloop_seg (gBB 2) 3 30558607844 64833505152 32724003825 58 99843 303 S72.down T71.down))))

private def H77 : PLift ((gtest 6678474429744 3370572393975 || gBB 3 105 296685513 6678474429744 3370572393975) = true) := ⟨by decide +kernel⟩
private def E78 : PLift (eloop (gBB 3) 4 103 3147536608014 623399088 317708775 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T79 : PLift (qloop (gBB 2) 3 99866 397 24783752819 79795083264 40349014425 = true) := ⟨by decide +kernel⟩
private def S80 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 15 367 = true) := ⟨by decide +kernel⟩
private def S81 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 45 277 = true) := ⟨by decide +kernel⟩
private def S82 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 18 241 = true) := ⟨by decide +kernel⟩
private def S83 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 9 223 = true) := ⟨by decide +kernel⟩
private def S84 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 6 211 = true) := ⟨by decide +kernel⟩
private def S85 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 9 193 = true) := ⟨by decide +kernel⟩
private def S86 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 6 181 = true) := ⟨by decide +kernel⟩
private def S87 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 9 163 = true) := ⟨by decide +kernel⟩
private def S88 : PLift (segQ (gBB 2) 3 24783752819 79795083264 40349014425 17 129 = true) := ⟨by decide +kernel⟩
private lemma O89 : gBB 3 129 24783752819 79795083264 40349014425 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 17 99983 129 S88.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 9 99974 163 S87.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 6 99968 181 S86.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 9 99959 193 S85.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 6 99953 211 S84.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 9 99944 223 S83.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 18 99926 241 S82.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 45 99881 277 S81.down (qloop_seg (gBB 2) 3 24783752819 79795083264 40349014425 15 99866 367 S80.down T79.down)))))))))

private def E90 : PLift (eloop (gBB 3) 4 127 3147536608014 623399088 317708775 99 16129 16257 = true) := ⟨by decide +kernel⟩
private def T91 : PLift (qloop (gBB 2) 3 99886 381 20844613298 94756661376 47974025025 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 18 345 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 39 267 = true) := ⟨by decide +kernel⟩
private def S94 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 22 223 = true) := ⟨by decide +kernel⟩
private def S95 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 6 211 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 9 193 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 6 181 = true) := ⟨by decide +kernel⟩
private def S98 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 9 163 = true) := ⟨by decide +kernel⟩
private def S99 : PLift (segQ (gBB 2) 3 20844613298 94756661376 47974025025 5 153 = true) := ⟨by decide +kernel⟩
private lemma O100 : gBB 3 153 20844613298 94756661376 47974025025 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 5 99995 153 S99.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 9 99986 163 S98.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 6 99980 181 S97.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 9 99971 193 S96.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 6 99965 211 S95.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 22 99943 223 S94.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 39 99904 267 S93.down (qloop_seg (gBB 2) 3 20844613298 94756661376 47974025025 18 99886 345 S92.down T91.down))))))))

private def E101 : PLift (eloop (gBB 3) 4 151 3147536608014 623399088 317708775 99 22801 22953 = true) := ⟨by decide +kernel⟩
private def T102 : PLift (qloop (gBB 2) 3 99891 377 20048003872 98497055904 49880277675 = true) := ⟨by decide +kernel⟩
private def S103 : PLift (segQ (gBB 2) 3 20048003872 98497055904 49880277675 33 311 = true) := ⟨by decide +kernel⟩
private def S104 : PLift (segQ (gBB 2) 3 20048003872 98497055904 49880277675 35 241 = true) := ⟨by decide +kernel⟩
private def S105 : PLift (segQ (gBB 2) 3 20048003872 98497055904 49880277675 15 211 = true) := ⟨by decide +kernel⟩
private def S106 : PLift (segQ (gBB 2) 3 20048003872 98497055904 49880277675 9 193 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 2) 3 20048003872 98497055904 49880277675 6 181 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 2) 3 20048003872 98497055904 49880277675 11 159 = true) := ⟨by decide +kernel⟩
private lemma O109 : gBB 3 159 20048003872 98497055904 49880277675 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 20048003872 98497055904 49880277675 11 99989 159 S108.down (qloop_seg (gBB 2) 3 20048003872 98497055904 49880277675 6 99983 181 S107.down (qloop_seg (gBB 2) 3 20048003872 98497055904 49880277675 9 99974 193 S106.down (qloop_seg (gBB 2) 3 20048003872 98497055904 49880277675 15 99959 211 S105.down (qloop_seg (gBB 2) 3 20048003872 98497055904 49880277675 35 99924 241 S104.down (qloop_seg (gBB 2) 3 20048003872 98497055904 49880277675 33 99891 311 S103.down T102.down))))))

private def E110 : PLift (eloop (gBB 3) 4 157 3147536608014 623399088 317708775 99 24649 24807 = true) := ⟨by decide +kernel⟩
private def T111 : PLift (qloop (gBB 2) 3 99896 373 19310040539 102237450432 51786530325 = true) := ⟨by decide +kernel⟩
private def S112 : PLift (segQ (gBB 2) 3 19310040539 102237450432 51786530325 51 271 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 2) 3 19310040539 102237450432 51786530325 24 223 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 2) 3 19310040539 102237450432 51786530325 6 211 = true) := ⟨by decide +kernel⟩
private def S115 : PLift (segQ (gBB 2) 3 19310040539 102237450432 51786530325 9 193 = true) := ⟨by decide +kernel⟩
private def S116 : PLift (segQ (gBB 2) 3 19310040539 102237450432 51786530325 14 165 = true) := ⟨by decide +kernel⟩
private lemma O117 : gBB 3 165 19310040539 102237450432 51786530325 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 19310040539 102237450432 51786530325 14 99986 165 S116.down (qloop_seg (gBB 2) 3 19310040539 102237450432 51786530325 9 99977 193 S115.down (qloop_seg (gBB 2) 3 19310040539 102237450432 51786530325 6 99971 211 S114.down (qloop_seg (gBB 2) 3 19310040539 102237450432 51786530325 24 99947 223 S113.down (qloop_seg (gBB 2) 3 19310040539 102237450432 51786530325 51 99896 271 S112.down T111.down)))))

private def E118 : PLift (eloop (gBB 3) 4 163 3147536608014 623399088 317708775 99 26569 26733 = true) := ⟨by decide +kernel⟩
private def T119 : PLift (qloop (gBB 2) 3 99909 365 17389705016 113458634016 57505288275 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 2) 3 17389705016 113458634016 57505288275 26 313 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 2) 3 17389705016 113458634016 57505288275 36 241 = true) := ⟨by decide +kernel⟩
private def S122 : PLift (segQ (gBB 2) 3 17389705016 113458634016 57505288275 15 211 = true) := ⟨by decide +kernel⟩
private def S123 : PLift (segQ (gBB 2) 3 17389705016 113458634016 57505288275 14 183 = true) := ⟨by decide +kernel⟩
private lemma O124 : gBB 3 183 17389705016 113458634016 57505288275 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 17389705016 113458634016 57505288275 14 99986 183 S123.down (qloop_seg (gBB 2) 3 17389705016 113458634016 57505288275 15 99971 211 S122.down (qloop_seg (gBB 2) 3 17389705016 113458634016 57505288275 36 99935 241 S121.down (qloop_seg (gBB 2) 3 17389705016 113458634016 57505288275 26 99909 313 S120.down T119.down))))

private def E125 : PLift (eloop (gBB 3) 4 181 3147536608014 623399088 317708775 99 32761 32943 = true) := ⟨by decide +kernel⟩
private def T126 : PLift (qloop (gBB 2) 3 99918 359 16308479834 120939423072 61317793575 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 2) 3 16308479834 120939423072 61317793575 14 331 = true) := ⟨by decide +kernel⟩
private def S128 : PLift (segQ (gBB 2) 3 16308479834 120939423072 61317793575 45 241 = true) := ⟨by decide +kernel⟩
private def S129 : PLift (segQ (gBB 2) 3 16308479834 120939423072 61317793575 23 195 = true) := ⟨by decide +kernel⟩
private lemma O130 : gBB 3 195 16308479834 120939423072 61317793575 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 16308479834 120939423072 61317793575 23 99977 195 S129.down (qloop_seg (gBB 2) 3 16308479834 120939423072 61317793575 45 99932 241 S128.down (qloop_seg (gBB 2) 3 16308479834 120939423072 61317793575 14 99918 331 S127.down T126.down)))

private def E131 : PLift (eloop (gBB 3) 4 193 3147536608014 623399088 317708775 99 37249 37443 = true) := ⟨by decide +kernel⟩
private def T132 : PLift (qloop (gBB 3) 4 99879 317 3147536608014 623399088 317708775 = true) := ⟨by decide +kernel⟩
private def S133 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 32 253 = true) := ⟨by decide +kernel⟩
private def S134 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 15 223 = true) := ⟨by decide +kernel⟩
private def S135 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 14 195 = true) := ⟨by decide +kernel⟩
private def S136 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 5 183 = true) := ⟨by decide +kernel⟩
private def S137 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 8 165 = true) := ⟨by decide +kernel⟩
private def S138 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 2 159 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 2 153 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 11 129 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 11 105 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 2 99 = true) := ⟨by decide +kernel⟩
private def S143 : PLift (segQ (gBB 3) 4 3147536608014 623399088 317708775 11 75 = true) := ⟨by decide +kernel⟩
private lemma O144 : gBB 4 75 3147536608014 623399088 317708775 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 11 99989 75 S143.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99988 97 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 97) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 97) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 97) (s := 98) (rec_ok (a := gtest 61093110624 30817751175) O68) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 97) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 98) (pw := 9409) (s := 9507) H69.down E70.down))) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 2 99986 99 S142.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99985 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 64833505152 32724003825) O76) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 98) (pw := 10609) (s := 10713) H77.down E78.down))) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 11 99974 105 S141.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99973 127 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 127) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 79795083264 40349014425) O89) E90.down)) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 11 99962 129 S140.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99961 151 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 151) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 151) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 151) (s := 152) (rec_ok (a := gtest 94756661376 47974025025) O100) E101.down)) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 2 99959 153 S139.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99958 157 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 157) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 157) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 98497055904 49880277675) O109) E110.down)) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 2 99956 159 S138.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99955 163 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 163) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 163) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 102237450432 51786530325) O117) E118.down)) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 8 99947 165 S137.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99946 181 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 181) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 181) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 113458634016 57505288275) O124) E125.down)) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 5 99941 183 S136.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 1 99940 193 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3147536608014) (num := 623399088) (den := 317708775) (q := 193) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 193) (cap := 3147536608014) (num := 623399088) (den := 317708775) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 120939423072 61317793575) O130) E131.down)) (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 14 99926 195 S135.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 15 99911 223 S134.down (qloop_seg (gBB 3) 4 3147536608014 623399088 317708775 32 99879 253 S133.down T132.down)))))))))))))))))))

private def C145 : PLift (caseOK 2 1 2 73 2 = true) := ⟨by decide +kernel⟩
private def C146 : PLift (caseOK 2 1 2 73 3 = true) := ⟨by decide +kernel⟩
private def C147 : PLift (caseOK 2 1 2 73 4 = true) := ⟨by decide +kernel⟩
private def C148 : PLift (caseOK 2 1 2 73 5 = true) := ⟨by decide +kernel⟩
private lemma QH149 : qsR 2 1 2 73 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 2 1 2 73 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 73) (e := 1) O144)
    · exact C145.down
    · exact C146.down
    · exact C147.down
    · exact C148.down
  show (smallDiv 73 || (List.range' 1 5).all (fun e => caseOK 2 1 2 73 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS150 : PLift (qsR 2 1 2 75 177 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB1.down (qs_split 31 15 184 QS2.down (qs_split 61 1 183 QH61 (qs_split 63 5 178 QS62.down (qs_split 73 1 177 QH149 QS150.down))))⟩

private def X2 : PLift (boxOK 2 1 3 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 2 1 4 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 2 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 2 2 1 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 2 2 2 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 2 2 3 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 2 4 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 2 3 1 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 2 3 2 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 2 3 3 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 2 4 1 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 2 4 2 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 2 5 1 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 1 1 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 3 1 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 3 1 3 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 3 1 4 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 2 1 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 2 2 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 3 2 3 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 3 2 4 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 3 3 1 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 3 3 2 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 3 3 3 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 3 4 1 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 3 4 2 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 3 5 1 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 4 1 1 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 4 1 2 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 4 1 3 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 4 1 4 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 4 2 1 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 4 2 2 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 4 2 3 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 4 3 1 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 4 3 2 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 4 4 1 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 5 1 1 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 5 1 2 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 5 1 3 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 5 1 4 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 5 2 1 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 5 2 2 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 5 2 3 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 5 3 1 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 5 3 2 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 5 4 1 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 6 1 1 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 6 1 2 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 6 1 3 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 6 2 1 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 6 2 2 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 6 3 1 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 7 1 1 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 7 1 2 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 7 1 3 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 7 2 1 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 7 2 2 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 7 3 1 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 8 1 1 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 8 1 2 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 8 2 1 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 9 1 1 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 9 1 2 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 9 2 1 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 10 1 1 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 11 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 2118331215 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 4, 1], [2, 4, 2], [2, 5, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [2, b2, b3]))

private lemma cover2 : (allB2).filter liveP = liveL0 := by decide +kernel

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 6 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 6 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 1 6 ≤ PF 2 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 1 6 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL0 := by
    rw [← cover2]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 _ hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 4, 1], [3, 4, 2], [3, 5, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [3, b2, b3]))

private lemma cover3 : (allB3).filter liveP = liveL1 := by decide +kernel

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 6 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 6 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 1 5 ≤ PF 3 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 5 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL1 := by
    rw [← cover3]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 _ hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 3, 1], [4, 3, 2], [4, 4, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [4, b2, b3]))

private lemma cover4 : (allB4).filter liveP = liveL2 := by decide +kernel

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 5 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 5 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 1 5 ≤ PF 4 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 5 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL2 := by
    rw [← cover4]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 3, 1], [5, 3, 2], [5, 4, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [5, b2, b3]))

private lemma cover5 : (allB5).filter liveP = liveL3 := by decide +kernel

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 5 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 5 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 1 5 ≤ PF 5 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 5 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL3 := by
    rw [← cover5]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 _ hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 2, 1], [6, 2, 2], [6, 3, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [6, b2, b3]))

private lemma cover6 : (allB6).filter liveP = liveL4 := by decide +kernel

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 4 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 4 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 1 4 ≤ PF 6 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 4 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL4 := by
    rw [← cover6]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 2, 1], [7, 2, 2], [7, 3, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [7, b2, b3]))

private lemma cover7 : (allB7).filter liveP = liveL5 := by decide +kernel

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 4 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 4 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 1 4 ≤ PF 7 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 4 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL5 := by
    rw [← cover7]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 2, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, fun _ h => nomatch h⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [8, b2, b3]))

private lemma cover8 : (allB8).filter liveP = liveL6 := by decide +kernel

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 3 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 3 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 1 3 ≤ PF 8 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 3 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL6 := by
    rw [← cover8]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 _ hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 2, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, fun _ h => nomatch h⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [9, b2, b3]))

private lemma cover9 : (allB9).filter liveP = liveL7 := by decide +kernel

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 9 3 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 3 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 9 1 3 ≤ PF 9 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 3 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL7 := by
    rw [← cover9]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 _ hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X67.down, fun _ h => nomatch h⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [10, b2, b3]))

private lemma cover10 : (allB10).filter liveP = liveL8 := by decide +kernel

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 10 2 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 2 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 10 1 2 ≤ PF 10 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 1 2 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL8 := by
    rw [← cover10]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 _ hlv

private def liveL9 : List (List ℕ) :=
  [[11, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X68.down, fun _ h => nomatch h⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [11, b2, b3]))

private lemma cover11 : (allB11).filter liveP = liveL9 := by decide +kernel

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 2118331215 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 2 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 2 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 1 2 ≤ PF 11 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 1 2 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL9 := by
    rw [← cover11]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 _ hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 2118331215 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF 12 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 * 2118331215 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2118331215 k1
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
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 150075 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 428 := by
    by_contra hc
    have k1 : 429 * RQ 429 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 150075 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 150075 * (q * RQ q) = 150075 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 150075 * (429 * RQ 429) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 150075 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 31 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 150075 * 31 ^ 6 * RQ 31 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 150075 * 31 ^ 6 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 31 199 2 := List.mem_range'.mpr ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    (10 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 2118331215 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 2), (5, b1), (23, b2), (29, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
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
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 41 ≤ q6 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 2118331215 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 2118331215 = PF b1 b2 b3 * (31 * 33 * 35 * 37 * 39 * 41) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega)) (show 41 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 6 = PF b1 b2 b3 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 5 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 150075 * 31 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 150075 * 31 * 33 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 150075 * 31 * 33 * 35 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 150075 * 31 * 33 * 35 * 37 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 37 ≤ q4 ^ f4 by omega)
  have M5 : 150075 * 31 * 33 * 35 * 37 * 39 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 39 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 434) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 736) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 1598) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 5710) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 70921) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 434) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 736) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 1598) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 5710) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 70921) sz4 M4 (by norm_num) (by norm_num)) f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S199A157

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  have prem0 := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S199A157.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S199A157.covB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    obtain ⟨hx0, hx1⟩ := hcv
    exact prem0 [(3, 2), (5, b1), (23, b2), (29, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by (norm_num; omega), fun _ => hx0.symm⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S199A157.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S199A157.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S199A157.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S199A157.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
