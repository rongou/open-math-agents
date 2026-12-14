import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 61. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 7, small sums other than 2, 5, 6 come from divisors of 15939) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S199A205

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

/- ### Subset sums grow along a coprime prime power (threshold 7) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t + 7 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | _ => 0

private lemma rep_ok : ∀ b, b < 7 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 15939 % x = 0 ∧ x < 15939 := by decide

private lemma shift_ok : ∀ b, b < 7 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 15939 ∣ B) (hB : 15939 ≤ B) (hb : b < 7) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 7 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 7) q
  have hml := Nat.mod_lt (t - 7) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 7 ≤ a ∧ a ≤ 3 * q + 6 ∧
      (b < 7 → bad b = false) ∧ q * b + 7 ≤ t := by
    by_cases hbad : (t - 7) / q < 7 ∧ bad ((t - 7) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 7) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 7) / q) ≤ q * ((t - 7) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 7) / q - shf ((t - 7) / q)) =
          q * ((t - 7) / q) - q * shf ((t - 7) / q) := Nat.mul_sub _ _ _
      exact ⟨7 + (t - 7) % q + q * shf ((t - 7) / q), (t - 7) / q - shf ((t - 7) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨7 + (t - 7) % q, (t - 7) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 7) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 7 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 7 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1879/1000 -/

private lemma grow' {A q : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 61 ≤ q)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1879 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1879 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 61 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 15939 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1879 * A) = 1879 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1879 * (A * q ^ e) = (1879 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 61 ≤ q) (hs : 4 * q + 15 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1879 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 15 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 15 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr0 : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 71 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 13 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 15939 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 15939 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 7 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 14) ||
    containedB [(7, S - P - 7)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1879 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1879 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (decide (3 * min cap ((2 * A - 1) / d) + 13 + A ≤ S) &&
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
      PP A ∧ 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 15939 ≤ A → 15939 ∣ A → 71 ≤ lo + 2 * k →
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
    3 * r + 13 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr0 : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 61 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 15939 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 15939 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 7 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 15939 ≤ A → 15939 ∣ A → 61 ≤ lo → 71 ≤ lo + 2 * k →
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
    have hAq : 15939 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^2 * 7^1 * 11^e * 23^e times 6 further primes, the first at least 61. -/

private def PF (b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ 1 * 11 ^ b2 * 23 ^ b3

private def SF (b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 1 * sigmaPE 11 b2 * sigmaPE 23 b3

private lemma sigPF (b2 b3 : ℕ) : ∑ d ∈ (PF b2 b3).divisors, d = SF b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ 1 * 11 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ 1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b2 b3 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 15939 ≤ PF b2 b3 := by
  unfold PF
  calc (15939 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ 1 * 11 ^ b2 * 23 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 15939 ∣ PF b2 b3 := by
  unfold PF
  rw [show (15939 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (dvd_refl _)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 23 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b2 _b3 q : ℕ) : Bool :=
  (q == 61)

private def caseOK (b2 b3 q e : ℕ) : Bool :=
  !decide (PF b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b2 b3 q ||
  (decide (14 ≤ Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b2 b3 * q ^ e)) (SF b2 b3 * sigmaPE q e) (PF b2 b3 * q ^ e)

private def qsR (b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 4).all (fun e => caseOK b2 b3 q e))

private def qsOK (b2 b3 : ℕ) : Bool := qsR b2 b3 61 283

private def boxOK (b2 b3 : ℕ) : Bool :=
  !decide (PF b2 b3 * 81990962235 < 10 ^ 21) || decide (2 * PF b2 b3 ≤ SF b2 b3) ||
    (baseOK (PF b2 b3) (SF b2 b3) [(3, 2), (7, 1), (11, b2), (23, b3)] && qsOK b2 b3)

private def baseB (b2 b3 : ℕ) : Bool := baseOK (PF b2 b3) (SF b2 b3) [(3, 2), (7, 1), (11, b2), (23, b3)]

private lemma box_of {b2 b3 : ℕ} (hb : baseB b2 b3 = true) (hq : qsOK b2 b3 = true) : boxOK b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b2 b3 lo a = true) (h2 : qsR b2 b3 (lo + 2 * a) c = true) : qsR b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b2 b3 q e : ℕ} (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b2 b3 * q ^ e)) (SF b2 b3 * sigmaPE q e) (PF b2 b3 * q ^ e) = true) : caseOK b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true]

private def X0 : PLift (boxOK 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 3 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 4 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 2 1 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 2 2 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 2 3 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 4 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 3 1 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 3 2 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 3 = true) := ⟨by decide +kernel⟩
private def XB1 : PLift (baseB 4 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 4 1 61 3 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 1) 2 99792 497 121993339 16182139084800 8197168834701 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 1) 2 121993339 16182139084800 8197168834701 89 319 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 121993339 16182139084800 8197168834701 63 193 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 1) 2 121993339 16182139084800 8197168834701 56 81 = true) := ⟨by decide +kernel⟩
private lemma O7 : gBB 2 81 121993339 16182139084800 8197168834701 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 121993339 16182139084800 8197168834701 56 99944 81 S6.down (qloop_seg (gBB 1) 2 121993339 16182139084800 8197168834701 63 99881 193 S5.down (qloop_seg (gBB 1) 2 121993339 16182139084800 8197168834701 89 99792 319 S4.down T3.down)))

private def H8 : PLift ((gtest 1278591264437760 647576337941379 || gBB 2 81 1544219 1278591264437760 647576337941379) = true) := ⟨by decide +kernel⟩
private def E9 : PLift (eloop (gBB 2) 3 79 9637473814 202276738560 103761630819 98 493039 499360 = true) := ⟨by decide +kernel⟩
private def T10 : PLift (qloop (gBB 1) 2 99825 455 93567706 21036780810240 10687447974357 = true) := ⟨by decide +kernel⟩
private def S11 : PLift (segQ (gBB 1) 2 93567706 21036780810240 10687447974357 37 381 = true) := ⟨by decide +kernel⟩
private def S12 : PLift (segQ (gBB 1) 2 93567706 21036780810240 10687447974357 91 199 = true) := ⟨by decide +kernel⟩
private def S13 : PLift (segQ (gBB 1) 2 93567706 21036780810240 10687447974357 47 105 = true) := ⟨by decide +kernel⟩
private lemma O14 : gBB 2 105 93567706 21036780810240 10687447974357 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 93567706 21036780810240 10687447974357 47 99953 105 S13.down (qloop_seg (gBB 1) 2 93567706 21036780810240 10687447974357 91 99862 199 S12.down (qloop_seg (gBB 1) 2 93567706 21036780810240 10687447974357 37 99825 381 S11.down T10.down)))

private def E15 : PLift (eloop (gBB 2) 3 103 9637473814 202276738560 103761630819 99 10609 10713 = true) := ⟨by decide +kernel⟩
private def T16 : PLift (qloop (gBB 2) 3 99880 315 9637473814 202276738560 103761630819 = true) := ⟨by decide +kernel⟩
private def S17 : PLift (segQ (gBB 2) 3 9637473814 202276738560 103761630819 61 193 = true) := ⟨by decide +kernel⟩
private def S18 : PLift (segQ (gBB 2) 3 9637473814 202276738560 103761630819 18 157 = true) := ⟨by decide +kernel⟩
private def S19 : PLift (segQ (gBB 2) 3 9637473814 202276738560 103761630819 9 139 = true) := ⟨by decide +kernel⟩
private def S20 : PLift (segQ (gBB 2) 3 9637473814 202276738560 103761630819 17 105 = true) := ⟨by decide +kernel⟩
private def S21 : PLift (segQ (gBB 2) 3 9637473814 202276738560 103761630819 11 81 = true) := ⟨by decide +kernel⟩
private def S22 : PLift (segQ (gBB 2) 3 9637473814 202276738560 103761630819 2 75 = true) := ⟨by decide +kernel⟩
private lemma O23 : gBB 3 75 9637473814 202276738560 103761630819 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 2 99998 75 S22.down (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 1 99997 79 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 9637473814) (num := 202276738560) (den := 103761630819) (q := 79) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 9637473814) (num := 202276738560) (den := 103761630819) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 16182139084800 8197168834701) O7) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 9637473814) (num := 202276738560) (den := 103761630819) (n := 98) (pw := 6241) (s := 6321) H8.down E9.down))) (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 11 99986 81 S21.down (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 1 99985 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 9637473814) (num := 202276738560) (den := 103761630819) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 9637473814) (num := 202276738560) (den := 103761630819) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 21036780810240 10687447974357) O14) E15.down)) (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 17 99968 105 S20.down (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 9 99959 139 S19.down (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 18 99941 157 S18.down (qloop_seg (gBB 2) 3 9637473814 202276738560 103761630819 61 99880 193 S17.down T16.down))))))))

private def H24 : PLift ((gtest 14768935384320 7574599049787 || gBB 3 75 132020189 14768935384320 7574599049787) = true) := ⟨by decide +kernel⟩
private def E25 : PLift (eloop (gBB 3) 4 73 703535588481 2733469440 1421392203 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T26 : PLift (qloop (gBB 1) 2 99831 443 86461298 22742465740800 11565868355811 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segQ (gBB 1) 2 86461298 22742465740800 11565868355811 103 237 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segQ (gBB 1) 2 86461298 22742465740800 11565868355811 66 105 = true) := ⟨by decide +kernel⟩
private lemma O29 : gBB 2 105 86461298 22742465740800 11565868355811 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 86461298 22742465740800 11565868355811 66 99934 105 S28.down (qloop_seg (gBB 1) 2 86461298 22742465740800 11565868355811 103 99831 237 S27.down T26.down))

private def E30 : PLift (eloop (gBB 2) 3 103 8905513778 218677555200 112289984037 99 10609 10713 = true) := ⟨by decide +kernel⟩
private def T31 : PLift (qloop (gBB 2) 3 99886 309 8905513778 218677555200 112289984037 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 2) 3 8905513778 218677555200 112289984037 58 193 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 2) 3 8905513778 218677555200 112289984037 21 151 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 2) 3 8905513778 218677555200 112289984037 23 105 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 2) 3 8905513778 218677555200 112289984037 11 81 = true) := ⟨by decide +kernel⟩
private lemma O36 : gBB 3 81 8905513778 218677555200 112289984037 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 8905513778 218677555200 112289984037 11 99989 81 S35.down (qloop_seg (gBB 2) 3 8905513778 218677555200 112289984037 1 99988 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 8905513778) (num := 218677555200) (den := 112289984037) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 8905513778) (num := 218677555200) (den := 112289984037) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 22742465740800 11565868355811) O29) E30.down)) (qloop_seg (gBB 2) 3 8905513778 218677555200 112289984037 23 99965 105 S34.down (qloop_seg (gBB 2) 3 8905513778 218677555200 112289984037 21 99944 151 S33.down (qloop_seg (gBB 2) 3 8905513778 218677555200 112289984037 58 99886 193 S32.down T31.down)))))

private def H37 : PLift ((gtest 17278260330240 8870908738923 || gBB 3 81 112728022 17278260330240 8870908738923) = true) := ⟨by decide +kernel⟩
private def E38 : PLift (eloop (gBB 3) 4 79 703535588481 2733469440 1421392203 98 493039 499360 = true) := ⟨by decide +kernel⟩
private def T39 : PLift (qloop (gBB 2) 3 99908 289 6830442606 284280821760 146403396909 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segQ (gBB 2) 3 6830442606 284280821760 146403396909 61 167 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segQ (gBB 2) 3 6830442606 284280821760 146403396909 8 151 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 2) 3 6830442606 284280821760 146403396909 23 105 = true) := ⟨by decide +kernel⟩
private lemma O43 : gBB 3 105 6830442606 284280821760 146403396909 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6830442606 284280821760 146403396909 23 99977 105 S42.down (qloop_seg (gBB 2) 3 6830442606 284280821760 146403396909 8 99969 151 S41.down (qloop_seg (gBB 2) 3 6830442606 284280821760 146403396909 61 99908 167 S40.down T39.down)))

private def E44 : PLift (eloop (gBB 3) 4 103 703535588481 2733469440 1421392203 99 10609 10713 = true) := ⟨by decide +kernel⟩
private def T45 : PLift (qloop (gBB 3) 4 99917 235 703535588481 2733469440 1421392203 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 21 193 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 28 137 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 5 127 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 11 105 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 11 81 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 2 75 = true) := ⟨by decide +kernel⟩
private def S52 : PLift (segQ (gBB 3) 4 703535588481 2733469440 1421392203 2 69 = true) := ⟨by decide +kernel⟩
private lemma O53 : gBB 4 69 703535588481 2733469440 1421392203 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 2 99998 69 S52.down (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 1 99997 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 202276738560 103761630819) O23) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (n := 98) (pw := 5329) (s := 5403) H24.down E25.down))) (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 2 99995 75 S51.down (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 1 99994 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 218677555200 112289984037) O36) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (n := 98) (pw := 6241) (s := 6321) H37.down E38.down))) (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 11 99983 81 S50.down (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 1 99982 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 703535588481) (num := 2733469440) (den := 1421392203) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 284280821760 146403396909) O43) E44.down)) (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 11 99971 105 S49.down (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 5 99966 127 S48.down (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 28 99938 137 S47.down (qloop_seg (gBB 3) 4 703535588481 2733469440 1421392203 21 99917 193 S46.down T45.down))))))))))

private def C54 : PLift (caseOK 4 1 67 2 = true) := ⟨by decide +kernel⟩
private def C55 : PLift (caseOK 4 1 67 3 = true) := ⟨by decide +kernel⟩
private def C56 : PLift (caseOK 4 1 67 4 = true) := ⟨by decide +kernel⟩
private lemma QH57 : qsR 4 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 4 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) O53)
    · exact C54.down
    · exact C55.down
    · exact C56.down
  show (smallDiv 67 || (List.range' 1 4).all (fun e => caseOK 4 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS58 : PLift (qsR 4 1 69 2 = true) := ⟨by decide +kernel⟩
private def T59 : PLift (qloop (gBB 2) 3 99890 301 8173553741 237972633600 122345803503 = true) := ⟨by decide +kernel⟩
private def S60 : PLift (segQ (gBB 2) 3 8173553741 237972633600 122345803503 54 193 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segQ (gBB 2) 3 8173553741 237972633600 122345803503 21 151 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segQ (gBB 2) 3 8173553741 237972633600 122345803503 18 115 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 2) 3 8173553741 237972633600 122345803503 6 103 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 2) 3 8173553741 237972633600 122345803503 11 81 = true) := ⟨by decide +kernel⟩
private lemma O65 : gBB 3 81 8173553741 237972633600 122345803503 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 8173553741 237972633600 122345803503 11 99989 81 S64.down (qloop_seg (gBB 2) 3 8173553741 237972633600 122345803503 6 99983 103 S63.down (qloop_seg (gBB 2) 3 8173553741 237972633600 122345803503 18 99965 115 S62.down (qloop_seg (gBB 2) 3 8173553741 237972633600 122345803503 21 99944 151 S61.down (qloop_seg (gBB 2) 3 8173553741 237972633600 122345803503 54 99890 193 S60.down T59.down)))))

private def H66 : PLift ((gtest 18802812712320 9665318476737 || gBB 3 81 103462705 18802812712320 9665318476737) = true) := ⟨by decide +kernel⟩
private def E67 : PLift (eloop (gBB 3) 4 79 645710745592 2974657920 1548681057 98 493039 499360 = true) := ⟨by decide +kernel⟩
private def T68 : PLift (qloop (gBB 2) 3 99911 283 6269036364 309364423680 159514148871 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 2) 3 6269036364 309364423680 159514148871 45 193 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 6269036364 309364423680 159514148871 21 151 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 6269036364 309364423680 159514148871 23 105 = true) := ⟨by decide +kernel⟩
private lemma O72 : gBB 3 105 6269036364 309364423680 159514148871 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6269036364 309364423680 159514148871 23 99977 105 S71.down (qloop_seg (gBB 2) 3 6269036364 309364423680 159514148871 21 99956 151 S70.down (qloop_seg (gBB 2) 3 6269036364 309364423680 159514148871 45 99911 193 S69.down T68.down)))

private def E73 : PLift (eloop (gBB 3) 4 103 645710745592 2974657920 1548681057 99 10609 10713 = true) := ⟨by decide +kernel⟩
private def T74 : PLift (qloop (gBB 3) 4 99922 231 645710745592 2974657920 1548681057 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segQ (gBB 3) 4 645710745592 2974657920 1548681057 40 151 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 3) 4 645710745592 2974657920 1548681057 23 105 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 3) 4 645710745592 2974657920 1548681057 11 81 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 3) 4 645710745592 2974657920 1548681057 2 75 = true) := ⟨by decide +kernel⟩
private lemma O79 : gBB 4 75 645710745592 2974657920 1548681057 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 645710745592 2974657920 1548681057 2 99998 75 S78.down (qloop_seg (gBB 3) 4 645710745592 2974657920 1548681057 1 99997 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 645710745592) (num := 2974657920) (den := 1548681057) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 645710745592) (num := 2974657920) (den := 1548681057) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 237972633600 122345803503) O65) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 645710745592) (num := 2974657920) (den := 1548681057) (n := 98) (pw := 6241) (s := 6321) H66.down E67.down))) (qloop_seg (gBB 3) 4 645710745592 2974657920 1548681057 11 99986 81 S77.down (qloop_seg (gBB 3) 4 645710745592 2974657920 1548681057 1 99985 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 645710745592) (num := 2974657920) (den := 1548681057) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 645710745592) (num := 2974657920) (den := 1548681057) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 309364423680 159514148871) O72) E73.down)) (qloop_seg (gBB 3) 4 645710745592 2974657920 1548681057 23 99962 105 S76.down (qloop_seg (gBB 3) 4 645710745592 2974657920 1548681057 40 99922 151 S75.down T74.down))))))

private def C80 : PLift (caseOK 4 1 73 2 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 4 1 73 3 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 4 1 73 4 = true) := ⟨by decide +kernel⟩
private lemma QH83 : qsR 4 1 73 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 4 1 73 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 73) (e := 1) O79)
    · exact C80.down
    · exact C81.down
    · exact C82.down
  show (smallDiv 73 || (List.range' 1 4).all (fun e => caseOK 4 1 73 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS84 : PLift (qsR 4 1 75 2 = true) := ⟨by decide +kernel⟩
private def T85 : PLift (qloop (gBB 2) 3 99914 277 5792907020 334448025600 172624900833 = true) := ⟨by decide +kernel⟩
private def S86 : PLift (segQ (gBB 2) 3 5792907020 334448025600 172624900833 57 163 = true) := ⟨by decide +kernel⟩
private def S87 : PLift (segQ (gBB 2) 3 5792907020 334448025600 172624900833 29 105 = true) := ⟨by decide +kernel⟩
private lemma O88 : gBB 3 105 5792907020 334448025600 172624900833 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5792907020 334448025600 172624900833 29 99971 105 S87.down (qloop_seg (gBB 2) 3 5792907020 334448025600 172624900833 57 99914 163 S86.down T85.down))

private def E89 : PLift (eloop (gBB 3) 4 103 596669423142 3215846400 1675969911 99 10609 10713 = true) := ⟨by decide +kernel⟩
private def T90 : PLift (qloop (gBB 3) 4 99927 227 596669423142 3215846400 1675969911 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 3) 4 596669423142 3215846400 1675969911 24 179 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 3) 4 596669423142 3215846400 1675969911 37 105 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 3) 4 596669423142 3215846400 1675969911 11 81 = true) := ⟨by decide +kernel⟩
private lemma O94 : gBB 4 81 596669423142 3215846400 1675969911 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 596669423142 3215846400 1675969911 11 99989 81 S93.down (qloop_seg (gBB 3) 4 596669423142 3215846400 1675969911 1 99988 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 596669423142) (num := 3215846400) (den := 1675969911) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 596669423142) (num := 3215846400) (den := 1675969911) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 334448025600 172624900833) O88) E89.down)) (qloop_seg (gBB 3) 4 596669423142 3215846400 1675969911 37 99951 105 S92.down (qloop_seg (gBB 3) 4 596669423142 3215846400 1675969911 24 99927 179 S91.down T90.down))))

private def C95 : PLift (caseOK 4 1 79 2 = true) := ⟨by decide +kernel⟩
private def C96 : PLift (caseOK 4 1 79 3 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 4 1 79 4 = true) := ⟨by decide +kernel⟩
private lemma QH98 : qsR 4 1 79 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 4 1 79 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 79) (e := 1) O94)
    · exact C95.down
    · exact C96.down
    · exact C97.down
  show (smallDiv 79 || (List.range' 1 4).all (fun e => caseOK 4 1 79 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS99 : PLift (qsR 4 1 81 23 = true) := ⟨by decide +kernel⟩
private def QS100 : PLift (qsR 4 1 127 147 = true) := ⟨by decide +kernel⟩
private def QS101 : PLift (qsR 4 1 421 103 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 4 1 = true) := ⟨box_of XB1.down (qs_split 61 3 280 QS2.down (qs_split 67 1 279 QH57 (qs_split 69 2 277 QS58.down (qs_split 73 1 276 QH83 (qs_split 75 2 274 QS84.down (qs_split 79 1 273 QH98 (qs_split 81 23 250 QS99.down (qs_split 127 147 103 QS100.down QS101.down))))))))⟩

private def X13 : PLift (boxOK 4 2 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 4 3 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 5 1 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 5 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 6 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b2, b3] => boxOK b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b2, b3] => decide (PF b2 b3 * 81990962235 < 10 ^ 21) && !decide (2 * PF b2 b3 ≤ SF b2 b3)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 5).map (fun b3 => [1, b3])

private lemma cover1 : (allB1).filter liveP = liveL0 := by decide +kernel

private lemma boxv1 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 1 b3 < 2 * PF 1 b3) (hs : PF 1 b3 * 81990962235 < 10 ^ 21) : boxOK 1 b3 = true := by
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 1 6 ≤ PF 1 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 1 6 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  have hm : [1, b3] ∈ allB1 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [1, b3] ∈ liveL0 := by
    rw [← cover1]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 _ hlv

private def liveL1 : List (List ℕ) :=
  [[2, 1], [2, 2], [2, 3], [2, 4]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 4).map (fun b3 => [2, b3])

private lemma cover2 : (allB2).filter liveP = liveL1 := by decide +kernel

private lemma boxv2 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 2 b3 < 2 * PF 2 b3) (hs : PF 2 b3 * 81990962235 < 10 ^ 21) : boxOK 2 b3 = true := by
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 2 5 ≤ PF 2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 5 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  have hm : [2, b3] ∈ allB2 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [2, b3] ∈ liveL1 := by
    rw [← cover2]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 _ hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, fun _ h => nomatch h⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 3).map (fun b3 => [3, b3])

private lemma cover3 : (allB3).filter liveP = liveL2 := by decide +kernel

private lemma boxv3 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 3 b3 < 2 * PF 3 b3) (hs : PF 3 b3 * 81990962235 < 10 ^ 21) : boxOK 3 b3 = true := by
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 3 4 ≤ PF 3 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 4 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  have hm : [3, b3] ∈ allB3 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [3, b3] ∈ liveL2 := by
    rw [← cover3]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, fun _ h => nomatch h⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 3).map (fun b3 => [4, b3])

private lemma cover4 : (allB4).filter liveP = liveL3 := by decide +kernel

private lemma boxv4 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 4 b3 < 2 * PF 4 b3) (hs : PF 4 b3 * 81990962235 < 10 ^ 21) : boxOK 4 b3 = true := by
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 4 ≤ PF 4 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 4 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  have hm : [4, b3] ∈ allB4 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [4, b3] ∈ liveL3 := by
    rw [← cover4]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 _ hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1], [5, 2]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, fun _ h => nomatch h⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 2).map (fun b3 => [5, b3])

private lemma cover5 : (allB5).filter liveP = liveL4 := by decide +kernel

private lemma boxv5 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 5 b3 < 2 * PF 5 b3) (hs : PF 5 b3 * 81990962235 < 10 ^ 21) : boxOK 5 b3 = true := by
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 3 ≤ PF 5 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 3 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  have hm : [5, b3] ∈ allB5 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [5, b3] ∈ liveL4 := by
    rw [← cover5]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X17.down, fun _ h => nomatch h⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 1).map (fun b3 => [6, b3])

private lemma cover6 : (allB6).filter liveP = liveL5 := by decide +kernel

private lemma boxv6 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 6 b3 < 2 * PF 6 b3) (hs : PF 6 b3 * 81990962235 < 10 ^ 21) : boxOK 6 b3 = true := by
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 6 2 ≤ PF 6 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 2 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  have hm : [6, b3] ∈ allB6 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [6, b3] ∈ liveL5 := by
    rw [← cover6]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 _ hlv

private lemma box_all {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b2 b3 * 81990962235 < 10 ^ 21) : boxOK b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 ≤ PF b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 * 81990962235 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 81990962235 k1
    omega
  rcases Nat.lt_or_ge (SF b2 b3) (2 * PF b2 b3) with hna | hab
  · interval_cases b2
    · exact boxv1 hb3 hna hs
    · exact boxv2 hb3 hna hs
    · exact boxv3 hb3 hna hs
    · exact boxv4 hb3 hna hs
    · exact boxv5 hb3 hna hs
    · exact boxv6 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b2 b3 q e : ℕ} (h : qsOK b2 b3 = true) (hq : q.Prime) (hlo : 61 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 15939 ≤ PF b2 b3) : caseOK b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 625 := by
    by_contra hc
    have k1 : 626 * RQ 626 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 15939 * (q * RQ q) ≤ PF b2 b3 * q ^ e * RQ q := by
      calc 15939 * (q * RQ q) = 15939 * q * RQ q := by ring
        _ ≤ PF b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 15939 * (626 * RQ 626) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 15939 k1
    omega
  have heq : e ≤ 4 := by
    by_contra hc
    have k1 : 61 ^ 5 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 15939 * 61 ^ 5 * RQ 61 ≤ PF b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 15939 * 61 ^ 5 * RQ 61 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 61 283 2 := List.mem_range'.mpr ⟨(q - 61) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b2 b3 q e : ℕ} (h : caseOK b2 b3 q e = true) (hs : PF b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b2 b3 q = false) :
    (14 ≤ Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b2 b3 * q ^ e)) (SF b2 b3 * sigmaPE q e) (PF b2 b3 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b2 b3 : ℕ} (h : boxOK b2 b3 = true) (hs : PF b2 b3 * 81990962235 < 10 ^ 21) :
    2 * PF b2 b3 ≤ SF b2 b3 ∨ (baseOK (PF b2 b3) (SF b2 b3) [(3, 2), (7, 1), (11, b2), (23, b3)] = true ∧ qsOK b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b2 b3 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 61 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b2 b3 q1 = false)
    (hlt : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 63 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 65 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 67 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 69 ≤ q5 := by omega
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 71 ≤ q6 := by omega
  have hP := P0_le hb2 hb3
  have hPd := P0_dvd hb2 hb3
  have hPpos : 0 < PF b2 b3 := by omega
  have s0 : PF b2 b3 * 81990962235 < 10 ^ 21 := by
    calc PF b2 b3 * 81990962235 = PF b2 b3 * (61 * 63 * 65 * 67 * 69 * 71) := by norm_num
      _ ≤ PF b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 61 ≤ q1 ^ f1 by omega)) (show 63 ≤ q2 ^ f2 by omega)) (show 65 ≤ q3 ^ f3 by omega)) (show 67 ≤ q4 ^ f4 by omega)) (show 69 ≤ q5 ^ f5 by omega)) (show 71 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * RQ q1 = PF b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b2 b3 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ 6 = PF b2 b3 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b2 b3 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ 5 = PF b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 15939 * 61 ≤ PF b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 61 ≤ q1 ^ f1 by omega)
  have M2 : 15939 * 61 * 63 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 63 ≤ q2 ^ f2 by omega)
  have M3 : 15939 * 61 * 63 * 65 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 65 ≤ q3 ^ f3 by omega)
  have M4 : 15939 * 61 * 63 * 65 * 67 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 67 ≤ q4 ^ f4 by omega)
  have M5 : 15939 * 61 * 63 * 65 * 67 * 69 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 69 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b2 b3 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b2 b3 * q1 ^ f1).divisors, d = SF b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b2 b3 * sigmaPE q1 f1) (2 * (PF b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b2 b3 * sigmaPE q1 f1) (2 * (PF b2 b3 * q1 ^ f1)) ∣ 2 * (PF b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 631) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1006) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2011) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 6310) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 61227) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 631) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1006) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2011) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 6310) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 61227) sz4 M4 (by norm_num) (by norm_num)) f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b2 b3 * q1 ^ f1) (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S199A205

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  have prem0 := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0 hb1
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S199A205.covB b2 b3 q1 = true
  · simp only [Erdos470S199A205.covB, beq_iff_eq] at hcv
    have hx0 := hcv
    subst hx0
    exact prem0 [(3, 2), (7, 1), (11, b2), (23, b3), (61, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
  · have hcv' : Erdos470S199A205.covB b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S199A205.PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S199A205.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S199A205.mainC hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
