import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1 (s193, extending the s185 and s188 general gap method). The link fixes the prefix and leaves 6 more primes, the first at least 29. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 7, small sums other than 2, 5, 6 come from divisors of 47817) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search showing that n1 times the next primes would have a non-deficient proper divisor. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S193A201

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
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 47817 % x = 0 ∧ x < 47817 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 47817 ∣ B) (hB : 47817 ≤ B) (hb : b < 7) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1927/1000 -/

private lemma grow' {A q : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hP : PP A)
    (hr : 1927 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1927 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1927 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 47817 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1927 * A) = 1927 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1927 * (A * q ^ e) = (1927 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hP : PP A)
    (hr : 1927 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q) (hs : 4 * q + 15 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1927 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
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

private lemma finish {A r e g : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hP : PP A)
    (hr0 : 1927 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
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
  have hP0N : 47817 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 47817 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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
  decide (1927 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1927 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19].any (fun d => q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) (h : 19 < q) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d hd hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero (by simpa using hc)
  have hd2 : 2 ≤ d ∧ d ≤ 19 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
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

/- The link: n = 3^e * 7^e * 11^e * 23^e times 6 further primes, the first at least 29. -/

private def PF (b0 b1 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 11 ^ b2 * 23 ^ b3

private def SF (b0 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 23 b3

private lemma sigPF (b0 b1 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3).divisors, d = SF b0 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 11 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b0 b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 47817 ≤ PF b0 b1 b2 b3 := by
  unfold PF
  calc (47817 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 11 ^ b2 * 23 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 47817 ∣ PF b0 b1 b2 b3 := by
  unfold PF
  rw [show (47817 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 23 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 b1 _b2 _b3 q : ℕ) : Bool :=
  (b1 == 1 && decide (75 ≤ q))

private def caseOK (b0 b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 q ||
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)))) ||
  okBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e)

private def qsR (b0 b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b0 b1 b2 b3 q e))

private def qsOK (b0 b1 b2 b3 : ℕ) : Bool := qsR b0 b1 b2 b3 29 246

private def boxOK (b0 b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3) ||
    (baseOK (PF b0 b1 b2 b3) (SF b0 b1 b2 b3) [(3, b0), (7, b1), (11, b2), (23, b3)] && qsOK b0 b1 b2 b3)

private def baseB (b0 b1 b2 b3 : ℕ) : Bool := baseOK (PF b0 b1 b2 b3) (SF b0 b1 b2 b3) [(3, b0), (7, b1), (11, b2), (23, b3)]

private lemma box_of {b0 b1 b2 b3 : ℕ} (hb : baseB b0 b1 b2 b3 = true) (hq : qsOK b0 b1 b2 b3 = true) : boxOK b0 b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 lo a = true) (h2 : qsR b0 b1 b2 b3 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 q e : ℕ} (h : okBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) : caseOK b0 b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true]

private def X0 : PLift (boxOK 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 1 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 3 1 1 3 = true) := ⟨by decide +kernel⟩
private def XB1 : PLift (baseB 3 1 1 4 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 3 1 1 4 29 19 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (loopBB (okBB 3) 5 99948 121 25654252438 76393528320 38979892413 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segBB (okBB 3) 5 19 102 25654252438 76393528320 38979892413 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segBB (okBB 3) 5 33 69 25654252438 76393528320 38979892413 = true) := ⟨by decide +kernel⟩
private lemma O6 : okBB 4 69 25654252438 76393528320 38979892413 = true :=
  okBB_of_loop 3 69 25654252438 76393528320 38979892413 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 25654252438) (num := 76393528320) (den := 38979892413) 99967 33 69 S5.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 25654252438) (num := 76393528320) (den := 38979892413) 99948 19 102 S4.down T3.down))

private def C7 : PLift (caseOK 3 1 1 4 67 2 = true) := ⟨by decide +kernel⟩
private def C8 : PLift (caseOK 3 1 1 4 67 3 = true) := ⟨by decide +kernel⟩
private def C9 : PLift (caseOK 3 1 1 4 67 4 = true) := ⟨by decide +kernel⟩
private def C10 : PLift (caseOK 3 1 1 4 67 5 = true) := ⟨by decide +kernel⟩
private lemma QH11 : qsR 3 1 1 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) O6)
    · exact C7.down
    · exact C8.down
    · exact C9.down
    · exact C10.down
  show (smallDiv 67 || (List.range' 1 5).all (fun e => caseOK 3 1 1 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS12 : PLift (qsR 3 1 1 4 69 2 = true) := ⟨by decide +kernel⟩
private def T13 : PLift (loopBB (okBB 3) 5 99956 119 23545683745 83134133760 42470629047 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segBB (okBB 3) 5 27 92 23545683745 83134133760 42470629047 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segBB (okBB 3) 5 17 75 23545683745 83134133760 42470629047 = true) := ⟨by decide +kernel⟩
private lemma O16 : okBB 4 75 23545683745 83134133760 42470629047 = true :=
  okBB_of_loop 3 75 23545683745 83134133760 42470629047 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 23545683745) (num := 83134133760) (den := 42470629047) 99983 17 75 S15.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 23545683745) (num := 83134133760) (den := 42470629047) 99956 27 92 S14.down T13.down))

private def C17 : PLift (caseOK 3 1 1 4 73 2 = true) := ⟨by decide +kernel⟩
private def C18 : PLift (caseOK 3 1 1 4 73 3 = true) := ⟨by decide +kernel⟩
private def C19 : PLift (caseOK 3 1 1 4 73 4 = true) := ⟨by decide +kernel⟩
private def C20 : PLift (caseOK 3 1 1 4 73 5 = true) := ⟨by decide +kernel⟩
private lemma QH21 : qsR 3 1 1 4 73 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 4 73 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 73) (e := 1) O16)
    · exact C17.down
    · exact C18.down
    · exact C19.down
    · exact C20.down
  show (smallDiv 73 || (List.range' 1 5).all (fun e => caseOK 3 1 1 4 73 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS22 : PLift (qsR 3 1 1 4 75 223 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of XB1.down (qs_split 29 19 227 QS2.down (qs_split 67 1 226 QH11 (qs_split 69 2 224 QS12.down (qs_split 73 1 223 QH21 QS22.down))))⟩

private def X4 : PLift (boxOK 3 1 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 3 1 1 6 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 3 1 2 1 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 3 1 2 2 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 3 1 2 3 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 3 1 2 4 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 3 1 2 5 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 1 3 1 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 3 1 3 2 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 3 1 3 3 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 3 1 3 4 = true) := ⟨by decide +kernel⟩
private def XB23 : PLift (baseB 3 1 4 1 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 3 1 4 1 29 16 = true) := ⟨by decide +kernel⟩
private def T25 : PLift (loopBB (okBB 3) 5 99871 192 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S26 : PLift (segBB (okBB 3) 5 13 179 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segBB (okBB 3) 5 17 162 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segBB (okBB 3) 5 8 154 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segBB (okBB 3) 5 13 141 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segBB (okBB 3) 5 78 63 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private lemma O31 : okBB 4 63 257578603432 7668556800 3882310047 = true :=
  okBB_of_loop 3 63 257578603432 7668556800 3882310047 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99922 78 63 S30.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99909 13 141 S29.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99901 8 154 S28.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99884 17 162 S27.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99871 13 179 S26.down T25.down)))))

private def C32 : PLift (caseOK 3 1 4 1 61 2 = true) := ⟨by decide +kernel⟩
private def C33 : PLift (caseOK 3 1 4 1 61 3 = true) := ⟨by decide +kernel⟩
private def C34 : PLift (caseOK 3 1 4 1 61 4 = true) := ⟨by decide +kernel⟩
private def C35 : PLift (caseOK 3 1 4 1 61 5 = true) := ⟨by decide +kernel⟩
private lemma QH36 : qsR 3 1 4 1 61 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 4 1 61 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 61) (e := 1) O31)
    · exact C32.down
    · exact C33.down
    · exact C34.down
    · exact C35.down
  show (smallDiv 61 || (List.range' 1 5).all (fun e => caseOK 3 1 4 1 61 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS37 : PLift (qsR 3 1 4 1 63 2 = true) := ⟨by decide +kernel⟩
private def T38 : PLift (loopBB (okBB 3) 5 99881 188 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segBB (okBB 3) 5 22 166 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segBB (okBB 3) 5 10 156 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segBB (okBB 3) 5 6 150 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segBB (okBB 3) 5 4 146 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segBB (okBB 3) 5 3 143 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segBB (okBB 3) 5 3 140 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segBB (okBB 3) 5 4 136 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segBB (okBB 3) 5 4 132 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segBB (okBB 3) 5 5 127 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segBB (okBB 3) 5 9 118 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segBB (okBB 3) 5 49 69 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private lemma O50 : okBB 4 69 234511862827 8410675200 4264176609 = true :=
  okBB_of_loop 3 69 234511862827 8410675200 4264176609 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99951 49 69 S49.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99942 9 118 S48.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99937 5 127 S47.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99933 4 132 S46.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99929 4 136 S45.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99926 3 140 S44.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99923 3 143 S43.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99919 4 146 S42.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99913 6 150 S41.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99903 10 156 S40.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99881 22 166 S39.down T38.down)))))))))))

private def C51 : PLift (caseOK 3 1 4 1 67 2 = true) := ⟨by decide +kernel⟩
private def C52 : PLift (caseOK 3 1 4 1 67 3 = true) := ⟨by decide +kernel⟩
private def C53 : PLift (caseOK 3 1 4 1 67 4 = true) := ⟨by decide +kernel⟩
private def C54 : PLift (caseOK 3 1 4 1 67 5 = true) := ⟨by decide +kernel⟩
private lemma QH55 : qsR 3 1 4 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 4 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) O50)
    · exact C51.down
    · exact C52.down
    · exact C53.down
    · exact C54.down
  show (smallDiv 67 || (List.range' 1 5).all (fun e => caseOK 3 1 4 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS56 : PLift (qsR 3 1 4 1 69 2 = true) := ⟨by decide +kernel⟩
private def T57 : PLift (loopBB (okBB 3) 5 99890 185 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segBB (okBB 3) 5 26 159 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S59 : PLift (segBB (okBB 3) 5 8 151 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S60 : PLift (segBB (okBB 3) 5 5 146 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segBB (okBB 3) 5 4 142 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segBB (okBB 3) 5 3 139 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segBB (okBB 3) 5 3 136 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segBB (okBB 3) 5 2 134 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segBB (okBB 3) 5 2 132 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segBB (okBB 3) 5 2 130 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segBB (okBB 3) 5 2 128 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segBB (okBB 3) 5 2 126 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segBB (okBB 3) 5 2 124 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segBB (okBB 3) 5 2 122 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segBB (okBB 3) 5 3 119 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segBB (okBB 3) 5 3 116 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segBB (okBB 3) 5 4 112 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S74 : PLift (segBB (okBB 3) 5 6 106 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segBB (okBB 3) 5 31 75 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private lemma O76 : okBB 4 75 215236915197 9152793600 4646043171 = true :=
  okBB_of_loop 3 75 215236915197 9152793600 4646043171 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99969 31 75 S75.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99963 6 106 S74.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99959 4 112 S73.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99956 3 116 S72.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99953 3 119 S71.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99951 2 122 S70.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99949 2 124 S69.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99947 2 126 S68.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99945 2 128 S67.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99943 2 130 S66.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99941 2 132 S65.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99939 2 134 S64.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99936 3 136 S63.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99933 3 139 S62.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99929 4 142 S61.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99924 5 146 S60.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99916 8 151 S59.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99890 26 159 S58.down T57.down))))))))))))))))))

private def C77 : PLift (caseOK 3 1 4 1 73 2 = true) := ⟨by decide +kernel⟩
private def C78 : PLift (caseOK 3 1 4 1 73 3 = true) := ⟨by decide +kernel⟩
private def C79 : PLift (caseOK 3 1 4 1 73 4 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 3 1 4 1 73 5 = true) := ⟨by decide +kernel⟩
private lemma QH81 : qsR 3 1 4 1 73 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 4 1 73 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 73) (e := 1) O76)
    · exact C77.down
    · exact C78.down
    · exact C79.down
    · exact C80.down
  show (smallDiv 73 || (List.range' 1 5).all (fun e => caseOK 3 1 4 1 73 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS82 : PLift (qsR 3 1 4 1 75 223 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of XB23.down (qs_split 29 16 230 QS24.down (qs_split 61 1 229 QH36 (qs_split 63 2 227 QS37.down (qs_split 67 1 226 QH55 (qs_split 69 2 224 QS56.down (qs_split 73 1 223 QH81 QS82.down))))))⟩

private def X16 : PLift (boxOK 3 1 4 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 3 1 4 3 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 3 1 5 1 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 1 5 2 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 1 5 3 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 3 1 6 1 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 3 1 6 2 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 3 1 7 1 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 3 2 1 1 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 3 2 1 2 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 3 2 1 3 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 3 2 1 4 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 3 2 1 5 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 3 2 2 1 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 3 2 2 2 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 3 2 2 3 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 3 2 2 4 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 3 2 3 1 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 3 2 3 2 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 3 2 3 3 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 3 2 3 4 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 3 2 4 1 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 3 2 4 2 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 3 2 4 3 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 3 2 5 1 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 3 2 5 2 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 3 2 6 1 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 3 2 7 1 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 3 3 1 1 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 3 3 1 2 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 3 3 1 3 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 3 3 1 4 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 3 3 1 5 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 3 3 2 1 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 3 3 2 2 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 3 3 2 3 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 3 3 2 4 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 3 3 3 1 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 3 3 3 2 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 3 3 3 3 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 3 3 4 1 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 3 3 4 2 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 3 3 5 1 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 3 3 6 1 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 3 4 1 1 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 3 4 1 2 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 3 4 1 3 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 3 4 1 4 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 3 4 2 1 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 3 4 2 2 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 3 4 2 3 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 3 4 3 1 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 3 4 3 2 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 3 4 4 1 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 3 4 4 2 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 3 4 5 1 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 3 5 1 1 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 3 5 1 2 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 3 5 1 3 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 3 5 2 1 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 3 5 2 2 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 3 5 3 1 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 3 5 3 2 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 3 5 4 1 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 3 6 1 1 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 3 6 1 2 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 3 6 1 3 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 3 6 2 1 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 3 6 2 2 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 3 6 3 1 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 3 7 1 1 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 3 7 1 2 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 3 7 2 1 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 3 8 1 1 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 3 8 2 1 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 3 9 1 1 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 4 1 1 1 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 4 1 1 2 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 4 1 1 3 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 4 1 1 4 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 4 1 1 5 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 4 1 2 1 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 4 1 2 2 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 4 1 2 3 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 4 1 2 4 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 4 1 2 5 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 4 1 3 1 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 4 1 3 2 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 4 1 3 3 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 4 1 3 4 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 4 1 4 1 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 4 1 4 2 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 4 1 4 3 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 4 1 5 1 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 4 1 5 2 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 4 1 6 1 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 4 1 6 2 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 4 1 7 1 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 4 2 1 1 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 4 2 1 2 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 4 2 1 3 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 4 2 1 4 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 4 2 1 5 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 4 2 2 1 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 4 2 2 2 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 4 2 2 3 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 4 2 2 4 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 4 2 3 1 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 4 2 3 2 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 4 2 3 3 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 4 2 4 1 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 4 2 4 2 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 4 2 5 1 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 4 2 5 2 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 4 2 6 1 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 4 3 1 1 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 4 3 1 2 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 4 3 1 3 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 4 3 1 4 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 4 3 2 1 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 4 3 3 1 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 4 3 4 1 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 4 3 5 1 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 4 4 1 1 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 4 4 1 2 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 4 4 1 3 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 4 4 1 4 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 4 4 2 1 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 4 5 1 1 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 4 5 1 2 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 4 5 1 3 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 4 5 2 1 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 4 6 1 1 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 4 6 1 2 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 4 6 2 1 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 4 7 1 1 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 4 7 1 2 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 4 7 2 1 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 4 8 1 1 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 5 1 1 1 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 5 1 1 2 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 5 1 1 3 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 5 1 1 4 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 5 1 1 5 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 5 1 2 1 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 5 1 2 2 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 5 1 2 3 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 5 1 2 4 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 5 1 3 1 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 5 1 3 2 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 5 1 3 3 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 5 1 3 4 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 5 1 4 1 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 5 1 4 2 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 5 1 4 3 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 5 1 5 1 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 5 1 5 2 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 5 1 6 1 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 5 2 1 1 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 5 2 1 2 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 5 2 1 3 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 5 2 1 4 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 5 2 2 1 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 5 2 3 1 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 5 3 1 1 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 5 3 1 2 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 5 3 1 3 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 5 3 1 4 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 5 4 1 1 = true) := ⟨by decide +kernel⟩
private def X185 : PLift (boxOK 5 4 1 2 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 5 4 1 3 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 5 5 1 1 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 5 5 1 2 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 5 5 1 3 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 5 6 1 1 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 5 6 1 2 = true) := ⟨by decide +kernel⟩
private def X192 : PLift (boxOK 5 7 1 1 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 5 8 1 1 = true) := ⟨by decide +kernel⟩
private def X194 : PLift (boxOK 6 1 1 1 = true) := ⟨by decide +kernel⟩
private def X195 : PLift (boxOK 6 1 1 2 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 6 1 1 3 = true) := ⟨by decide +kernel⟩
private def X197 : PLift (boxOK 6 1 1 4 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 6 1 1 5 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 6 1 2 1 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 6 1 2 2 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 6 1 2 3 = true) := ⟨by decide +kernel⟩
private def X202 : PLift (boxOK 6 1 2 4 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 6 1 3 1 = true) := ⟨by decide +kernel⟩
private def X204 : PLift (boxOK 6 1 3 2 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 6 1 3 3 = true) := ⟨by decide +kernel⟩
private def X206 : PLift (boxOK 6 1 4 1 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 6 1 4 2 = true) := ⟨by decide +kernel⟩
private def X208 : PLift (boxOK 6 1 5 1 = true) := ⟨by decide +kernel⟩
private def X209 : PLift (boxOK 6 1 5 2 = true) := ⟨by decide +kernel⟩
private def X210 : PLift (boxOK 6 1 6 1 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 6 2 1 1 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 6 2 1 2 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 6 2 1 3 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 6 2 1 4 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 6 3 1 1 = true) := ⟨by decide +kernel⟩
private def X216 : PLift (boxOK 6 3 1 2 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 6 3 1 3 = true) := ⟨by decide +kernel⟩
private def X218 : PLift (boxOK 6 4 1 1 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 6 4 1 2 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 6 4 1 3 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 6 5 1 1 = true) := ⟨by decide +kernel⟩
private def X222 : PLift (boxOK 6 5 1 2 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 6 6 1 1 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 6 6 1 2 = true) := ⟨by decide +kernel⟩
private def X225 : PLift (boxOK 6 7 1 1 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 7 1 1 1 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 7 1 1 2 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 7 1 1 3 = true) := ⟨by decide +kernel⟩
private def X229 : PLift (boxOK 7 1 1 4 = true) := ⟨by decide +kernel⟩
private def X230 : PLift (boxOK 7 1 2 1 = true) := ⟨by decide +kernel⟩
private def X231 : PLift (boxOK 7 1 2 2 = true) := ⟨by decide +kernel⟩
private def X232 : PLift (boxOK 7 1 2 3 = true) := ⟨by decide +kernel⟩
private def X233 : PLift (boxOK 7 1 2 4 = true) := ⟨by decide +kernel⟩
private def X234 : PLift (boxOK 7 1 3 1 = true) := ⟨by decide +kernel⟩
private def X235 : PLift (boxOK 7 1 3 2 = true) := ⟨by decide +kernel⟩
private def X236 : PLift (boxOK 7 1 3 3 = true) := ⟨by decide +kernel⟩
private def X237 : PLift (boxOK 7 1 4 1 = true) := ⟨by decide +kernel⟩
private def X238 : PLift (boxOK 7 1 4 2 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 7 1 5 1 = true) := ⟨by decide +kernel⟩
private def X240 : PLift (boxOK 7 1 6 1 = true) := ⟨by decide +kernel⟩
private def X241 : PLift (boxOK 7 2 1 1 = true) := ⟨by decide +kernel⟩
private def X242 : PLift (boxOK 7 2 1 2 = true) := ⟨by decide +kernel⟩
private def X243 : PLift (boxOK 7 2 1 3 = true) := ⟨by decide +kernel⟩
private def X244 : PLift (boxOK 7 2 1 4 = true) := ⟨by decide +kernel⟩
private def X245 : PLift (boxOK 7 3 1 1 = true) := ⟨by decide +kernel⟩
private def X246 : PLift (boxOK 7 3 1 2 = true) := ⟨by decide +kernel⟩
private def X247 : PLift (boxOK 7 3 1 3 = true) := ⟨by decide +kernel⟩
private def X248 : PLift (boxOK 7 4 1 1 = true) := ⟨by decide +kernel⟩
private def X249 : PLift (boxOK 7 4 1 2 = true) := ⟨by decide +kernel⟩
private def X250 : PLift (boxOK 7 5 1 1 = true) := ⟨by decide +kernel⟩
private def X251 : PLift (boxOK 7 5 1 2 = true) := ⟨by decide +kernel⟩
private def X252 : PLift (boxOK 7 6 1 1 = true) := ⟨by decide +kernel⟩
private def X253 : PLift (boxOK 7 7 1 1 = true) := ⟨by decide +kernel⟩
private def X254 : PLift (boxOK 8 1 1 1 = true) := ⟨by decide +kernel⟩
private def X255 : PLift (boxOK 8 1 1 2 = true) := ⟨by decide +kernel⟩
private def X256 : PLift (boxOK 8 1 1 3 = true) := ⟨by decide +kernel⟩
private def X257 : PLift (boxOK 8 1 1 4 = true) := ⟨by decide +kernel⟩
private def X258 : PLift (boxOK 8 1 2 1 = true) := ⟨by decide +kernel⟩
private def X259 : PLift (boxOK 8 1 2 2 = true) := ⟨by decide +kernel⟩
private def X260 : PLift (boxOK 8 1 2 3 = true) := ⟨by decide +kernel⟩
private def X261 : PLift (boxOK 8 1 3 1 = true) := ⟨by decide +kernel⟩
private def X262 : PLift (boxOK 8 1 3 2 = true) := ⟨by decide +kernel⟩
private def X263 : PLift (boxOK 8 1 4 1 = true) := ⟨by decide +kernel⟩
private def X264 : PLift (boxOK 8 1 4 2 = true) := ⟨by decide +kernel⟩
private def X265 : PLift (boxOK 8 1 5 1 = true) := ⟨by decide +kernel⟩
private def X266 : PLift (boxOK 8 2 1 1 = true) := ⟨by decide +kernel⟩
private def X267 : PLift (boxOK 8 2 1 2 = true) := ⟨by decide +kernel⟩
private def X268 : PLift (boxOK 8 2 1 3 = true) := ⟨by decide +kernel⟩
private def X269 : PLift (boxOK 8 3 1 1 = true) := ⟨by decide +kernel⟩
private def X270 : PLift (boxOK 8 3 1 2 = true) := ⟨by decide +kernel⟩
private def X271 : PLift (boxOK 8 3 1 3 = true) := ⟨by decide +kernel⟩
private def X272 : PLift (boxOK 8 4 1 1 = true) := ⟨by decide +kernel⟩
private def X273 : PLift (boxOK 8 4 1 2 = true) := ⟨by decide +kernel⟩
private def X274 : PLift (boxOK 8 5 1 1 = true) := ⟨by decide +kernel⟩
private def X275 : PLift (boxOK 8 5 1 2 = true) := ⟨by decide +kernel⟩
private def X276 : PLift (boxOK 8 6 1 1 = true) := ⟨by decide +kernel⟩
private def X277 : PLift (boxOK 9 1 1 1 = true) := ⟨by decide +kernel⟩
private def X278 : PLift (boxOK 9 1 1 2 = true) := ⟨by decide +kernel⟩
private def X279 : PLift (boxOK 9 1 1 3 = true) := ⟨by decide +kernel⟩
private def X280 : PLift (boxOK 9 1 1 4 = true) := ⟨by decide +kernel⟩
private def X281 : PLift (boxOK 9 1 2 1 = true) := ⟨by decide +kernel⟩
private def X282 : PLift (boxOK 9 1 2 2 = true) := ⟨by decide +kernel⟩
private def X283 : PLift (boxOK 9 1 2 3 = true) := ⟨by decide +kernel⟩
private def X284 : PLift (boxOK 9 1 3 1 = true) := ⟨by decide +kernel⟩
private def X285 : PLift (boxOK 9 1 3 2 = true) := ⟨by decide +kernel⟩
private def X286 : PLift (boxOK 9 1 4 1 = true) := ⟨by decide +kernel⟩
private def X287 : PLift (boxOK 9 1 5 1 = true) := ⟨by decide +kernel⟩
private def X288 : PLift (boxOK 9 2 1 1 = true) := ⟨by decide +kernel⟩
private def X289 : PLift (boxOK 9 2 1 2 = true) := ⟨by decide +kernel⟩
private def X290 : PLift (boxOK 9 2 1 3 = true) := ⟨by decide +kernel⟩
private def X291 : PLift (boxOK 9 3 1 1 = true) := ⟨by decide +kernel⟩
private def X292 : PLift (boxOK 9 3 1 2 = true) := ⟨by decide +kernel⟩
private def X293 : PLift (boxOK 9 4 1 1 = true) := ⟨by decide +kernel⟩
private def X294 : PLift (boxOK 9 4 1 2 = true) := ⟨by decide +kernel⟩
private def X295 : PLift (boxOK 9 5 1 1 = true) := ⟨by decide +kernel⟩
private def X296 : PLift (boxOK 9 6 1 1 = true) := ⟨by decide +kernel⟩
private def X297 : PLift (boxOK 10 1 1 1 = true) := ⟨by decide +kernel⟩
private def X298 : PLift (boxOK 10 1 1 2 = true) := ⟨by decide +kernel⟩
private def X299 : PLift (boxOK 10 1 1 3 = true) := ⟨by decide +kernel⟩
private def X300 : PLift (boxOK 10 1 2 1 = true) := ⟨by decide +kernel⟩
private def X301 : PLift (boxOK 10 1 2 2 = true) := ⟨by decide +kernel⟩
private def X302 : PLift (boxOK 10 1 2 3 = true) := ⟨by decide +kernel⟩
private def X303 : PLift (boxOK 10 1 3 1 = true) := ⟨by decide +kernel⟩
private def X304 : PLift (boxOK 10 1 3 2 = true) := ⟨by decide +kernel⟩
private def X305 : PLift (boxOK 10 1 4 1 = true) := ⟨by decide +kernel⟩
private def X306 : PLift (boxOK 10 2 1 1 = true) := ⟨by decide +kernel⟩
private def X307 : PLift (boxOK 10 2 1 2 = true) := ⟨by decide +kernel⟩
private def X308 : PLift (boxOK 10 2 1 3 = true) := ⟨by decide +kernel⟩
private def X309 : PLift (boxOK 10 3 1 1 = true) := ⟨by decide +kernel⟩
private def X310 : PLift (boxOK 10 3 1 2 = true) := ⟨by decide +kernel⟩
private def X311 : PLift (boxOK 10 4 1 1 = true) := ⟨by decide +kernel⟩
private def X312 : PLift (boxOK 10 5 1 1 = true) := ⟨by decide +kernel⟩
private def X313 : PLift (boxOK 11 1 1 1 = true) := ⟨by decide +kernel⟩
private def X314 : PLift (boxOK 11 1 1 2 = true) := ⟨by decide +kernel⟩
private def X315 : PLift (boxOK 11 1 1 3 = true) := ⟨by decide +kernel⟩
private def X316 : PLift (boxOK 11 1 2 1 = true) := ⟨by decide +kernel⟩
private def X317 : PLift (boxOK 11 1 2 2 = true) := ⟨by decide +kernel⟩
private def X318 : PLift (boxOK 11 1 3 1 = true) := ⟨by decide +kernel⟩
private def X319 : PLift (boxOK 11 1 4 1 = true) := ⟨by decide +kernel⟩
private def X320 : PLift (boxOK 11 2 1 1 = true) := ⟨by decide +kernel⟩
private def X321 : PLift (boxOK 11 2 1 2 = true) := ⟨by decide +kernel⟩
private def X322 : PLift (boxOK 11 3 1 1 = true) := ⟨by decide +kernel⟩
private def X323 : PLift (boxOK 11 3 1 2 = true) := ⟨by decide +kernel⟩
private def X324 : PLift (boxOK 11 4 1 1 = true) := ⟨by decide +kernel⟩
private def X325 : PLift (boxOK 12 1 1 1 = true) := ⟨by decide +kernel⟩
private def X326 : PLift (boxOK 12 1 1 2 = true) := ⟨by decide +kernel⟩
private def X327 : PLift (boxOK 12 1 1 3 = true) := ⟨by decide +kernel⟩
private def X328 : PLift (boxOK 12 1 2 1 = true) := ⟨by decide +kernel⟩
private def X329 : PLift (boxOK 12 1 2 2 = true) := ⟨by decide +kernel⟩
private def X330 : PLift (boxOK 12 1 3 1 = true) := ⟨by decide +kernel⟩
private def X331 : PLift (boxOK 12 2 1 1 = true) := ⟨by decide +kernel⟩
private def X332 : PLift (boxOK 12 2 1 2 = true) := ⟨by decide +kernel⟩
private def X333 : PLift (boxOK 12 3 1 1 = true) := ⟨by decide +kernel⟩
private def X334 : PLift (boxOK 12 4 1 1 = true) := ⟨by decide +kernel⟩
private def X335 : PLift (boxOK 13 1 1 1 = true) := ⟨by decide +kernel⟩
private def X336 : PLift (boxOK 13 1 1 2 = true) := ⟨by decide +kernel⟩
private def X337 : PLift (boxOK 13 1 2 1 = true) := ⟨by decide +kernel⟩
private def X338 : PLift (boxOK 13 1 3 1 = true) := ⟨by decide +kernel⟩
private def X339 : PLift (boxOK 13 2 1 1 = true) := ⟨by decide +kernel⟩
private def X340 : PLift (boxOK 13 2 1 2 = true) := ⟨by decide +kernel⟩
private def X341 : PLift (boxOK 13 3 1 1 = true) := ⟨by decide +kernel⟩
private def X342 : PLift (boxOK 14 1 1 1 = true) := ⟨by decide +kernel⟩
private def X343 : PLift (boxOK 14 1 1 2 = true) := ⟨by decide +kernel⟩
private def X344 : PLift (boxOK 14 1 2 1 = true) := ⟨by decide +kernel⟩
private def X345 : PLift (boxOK 14 2 1 1 = true) := ⟨by decide +kernel⟩
private def X346 : PLift (boxOK 14 3 1 1 = true) := ⟨by decide +kernel⟩
private def X347 : PLift (boxOK 15 1 1 1 = true) := ⟨by decide +kernel⟩
private def X348 : PLift (boxOK 15 1 1 2 = true) := ⟨by decide +kernel⟩
private def X349 : PLift (boxOK 15 1 2 1 = true) := ⟨by decide +kernel⟩
private def X350 : PLift (boxOK 15 2 1 1 = true) := ⟨by decide +kernel⟩
private def X351 : PLift (boxOK 16 1 1 1 = true) := ⟨by decide +kernel⟩
private def X352 : PLift (boxOK 16 2 1 1 = true) := ⟨by decide +kernel⟩
private def X353 : PLift (boxOK 17 1 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3] => boxOK b0 b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3] => decide (PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 5, 3], [3, 1, 6, 1], [3, 1, 6, 2], [3, 1, 7, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 2, 4], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 3, 3], [3, 2, 3, 4], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 4, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[3, 2, 5, 1], [3, 2, 5, 2], [3, 2, 6, 1], [3, 2, 7, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 2, 4], [3, 3, 3, 1], [3, 3, 3, 2], [3, 3, 3, 3], [3, 3, 4, 1], [3, 3, 4, 2], [3, 3, 5, 1], [3, 3, 6, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 2, 3], [3, 4, 3, 1], [3, 4, 3, 2], [3, 4, 4, 1], [3, 4, 4, 2], [3, 4, 5, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 2, 1], [3, 5, 2, 2], [3, 5, 3, 1], [3, 5, 3, 2], [3, 5, 4, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 2, 1], [3, 6, 2, 2], [3, 6, 3, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 2, 1], [3, 8, 1, 1], [3, 8, 2, 1], [3, 9, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [3, b1, b2, b3])))

private lemma cover3 : (allB3).filter liveP = liveL0 ++ (liveL1 ++ (liveL2)) := by decide +kernel

private lemma boxv3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b1 b2 b3 < 2 * PF 3 b1 b2 b3) (hs : PF 3 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 3 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 1 7 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 7 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [3, b1, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b1, b2, b3] ∈ liveL0 ++ (liveL1 ++ (liveL2)) := by
    rw [← cover3]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 _ h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC1 _ h
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 6, 1], [4, 1, 6, 2], [4, 1, 7, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 1, 4], [4, 2, 1, 5], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 2, 4], [4, 2, 3, 1], [4, 2, 3, 2], [4, 2, 3, 3], [4, 2, 4, 1], [4, 2, 4, 2], [4, 2, 5, 1], [4, 2, 5, 2], [4, 2, 6, 1], [4, 3, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL4 : List (List ℕ) :=
  [[4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 1, 4], [4, 3, 2, 1], [4, 3, 3, 1], [4, 3, 4, 1], [4, 3, 5, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 1, 3], [4, 4, 1, 4], [4, 4, 2, 1], [4, 5, 1, 1], [4, 5, 1, 2], [4, 5, 1, 3], [4, 5, 2, 1], [4, 6, 1, 1], [4, 6, 1, 2], [4, 6, 2, 1], [4, 7, 1, 1], [4, 7, 1, 2], [4, 7, 2, 1], [4, 8, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [4, b1, b2, b3])))

private lemma cover4 : (allB4).filter liveP = liveL3 ++ (liveL4) := by decide +kernel

private lemma boxv4 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b1 b2 b3 < 2 * PF 4 b1 b2 b3) (hs : PF 4 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 4 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 1 1 6 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [4, b1, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b1, b2, b3] ∈ liveL3 ++ (liveL4) := by
    rw [← cover4]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC3 _ h
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 3, 4], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 4, 3], [5, 1, 5, 1], [5, 1, 5, 2], [5, 1, 6, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 2, 1], [5, 2, 3, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 1, 4], [5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 1, 3], [5, 5, 1, 1], [5, 5, 1, 2], [5, 5, 1, 3], [5, 6, 1, 1], [5, 6, 1, 2], [5, 7, 1, 1], [5, 8, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [5, b1, b2, b3])))

private lemma cover5 : (allB5).filter liveP = liveL5 := by decide +kernel

private lemma boxv5 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b1 b2 b3 < 2 * PF 5 b1 b2 b3) (hs : PF 5 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 5 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 1 6 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [5, b1, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b1, b2, b3] ∈ liveL5 := by
    rw [← cover5]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 5, 1], [6, 1, 5, 2], [6, 1, 6, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 1, 4], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 1, 3], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 1, 3], [6, 5, 1, 1], [6, 5, 1, 2], [6, 6, 1, 1], [6, 6, 1, 2], [6, 7, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b1, b2, b3])))

private lemma cover6 : (allB6).filter liveP = liveL6 := by decide +kernel

private lemma boxv6 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b1 b2 b3 < 2 * PF 6 b1 b2 b3) (hs : PF 6 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 6 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 1 6 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [6, b1, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b1, b2, b3] ∈ liveL6 := by
    rw [← cover6]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 _ hlv

private def liveL7 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 5, 1], [7, 1, 6, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 1, 4], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 1, 3], [7, 4, 1, 1], [7, 4, 1, 2], [7, 5, 1, 1], [7, 5, 1, 2], [7, 6, 1, 1], [7, 7, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [7, b1, b2, b3])))

private lemma cover7 : (allB7).filter liveP = liveL7 := by decide +kernel

private lemma boxv7 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b1 b2 b3 < 2 * PF 7 b1 b2 b3) (hs : PF 7 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 7 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 8 1 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 8 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 7 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 1 5 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [7, b1, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b1, b2, b3] ∈ liveL7 := by
    rw [← cover7]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 _ hlv

private def liveL8 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 4, 1], [8, 1, 4, 2], [8, 1, 5, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 3, 1, 1], [8, 3, 1, 2], [8, 3, 1, 3], [8, 4, 1, 1], [8, 4, 1, 2], [8, 5, 1, 1], [8, 5, 1, 2], [8, 6, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b1, b2, b3])))

private lemma cover8 : (allB8).filter liveP = liveL8 := by decide +kernel

private lemma boxv8 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b1 b2 b3 < 2 * PF 8 b1 b2 b3) (hs : PF 8 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 8 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 1 6 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 1 5 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [8, b1, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b1, b2, b3] ∈ liveL8 := by
    rw [← cover8]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 _ hlv

private def liveL9 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 4, 1], [9, 1, 5, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 1, 3], [9, 3, 1, 1], [9, 3, 1, 2], [9, 4, 1, 1], [9, 4, 1, 2], [9, 5, 1, 1], [9, 6, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b1, b2, b3])))

private lemma cover9 : (allB9).filter liveP = liveL9 := by decide +kernel

private lemma boxv9 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b1 b2 b3 < 2 * PF 9 b1 b2 b3) (hs : PF 9 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 9 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 7 1 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 7 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 1 6 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 1 5 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [9, b1, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b1, b2, b3] ∈ liveL9 := by
    rw [← cover9]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 _ hlv

private def liveL10 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 2, 3], [10, 1, 3, 1], [10, 1, 3, 2], [10, 1, 4, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 1, 3], [10, 3, 1, 1], [10, 3, 1, 2], [10, 4, 1, 1], [10, 5, 1, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b1, b2, b3])))

private lemma cover10 : (allB10).filter liveP = liveL10 := by decide +kernel

private lemma boxv10 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b1 b2 b3 < 2 * PF 10 b1 b2 b3) (hs : PF 10 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 10 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 1 5 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 1 4 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [10, b1, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b1, b2, b3] ∈ liveL10 := by
    rw [← cover10]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 _ hlv

private def liveL11 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 3, 1], [11, 1, 4, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 3, 1, 1], [11, 3, 1, 2], [11, 4, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [11, b1, b2, b3])))

private lemma cover11 : (allB11).filter liveP = liveL11 := by decide +kernel

private lemma boxv11 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b1 b2 b3 < 2 * PF 11 b1 b2 b3) (hs : PF 11 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 11 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 5 1 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 5 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 1 5 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 1 4 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [11, b1, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b1, b2, b3] ∈ liveL11 := by
    rw [← cover11]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 _ hlv

private def liveL12 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 1, 3], [12, 1, 2, 1], [12, 1, 2, 2], [12, 1, 3, 1], [12, 2, 1, 1], [12, 2, 1, 2], [12, 3, 1, 1], [12, 4, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [12, b1, b2, b3])))

private lemma cover12 : (allB12).filter liveP = liveL12 := by decide +kernel

private lemma boxv12 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b1 b2 b3 < 2 * PF 12 b1 b2 b3) (hs : PF 12 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 12 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 4 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 1 4 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 1 4 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [12, b1, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b1, b2, b3] ∈ liveL12 := by
    rw [← cover12]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 _ hlv

private def liveL13 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 2, 1], [13, 1, 3, 1], [13, 2, 1, 1], [13, 2, 1, 2], [13, 3, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [13, b1, b2, b3])))

private lemma cover13 : (allB13).filter liveP = liveL13 := by decide +kernel

private lemma boxv13 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b1 b2 b3 < 2 * PF 13 b1 b2 b3) (hs : PF 13 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 13 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 1 4 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 13 1 4 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 1 3 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [13, b1, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b1, b2, b3] ∈ liveL13 := by
    rw [← cover13]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 _ hlv

private def liveL14 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 2, 1], [14, 2, 1, 1], [14, 3, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [14, b1, b2, b3])))

private lemma cover14 : (allB14).filter liveP = liveL14 := by decide +kernel

private lemma boxv14 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b1 b2 b3 < 2 * PF 14 b1 b2 b3) (hs : PF 14 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 14 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 4 1 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 14 4 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 3 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 14 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 1 3 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [14, b1, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b1, b2, b3] ∈ liveL14 := by
    rw [← cover14]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 _ hlv

private def liveL15 : List (List ℕ) :=
  [[15, 1, 1, 1], [15, 1, 1, 2], [15, 1, 2, 1], [15, 2, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [15, b1, b2, b3])))

private lemma cover15 : (allB15).filter liveP = liveL15 := by decide +kernel

private lemma boxv15 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b1 b2 b3 < 2 * PF 15 b1 b2 b3) (hs : PF 15 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 15 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 3 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 15 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 1 3 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [15, b1, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b1, b2, b3] ∈ liveL15 := by
    rw [← cover15]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 _ hlv

private def liveL16 : List (List ℕ) :=
  [[16, 1, 1, 1], [16, 2, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, fun _ h => nomatch h⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [16, b1, b2, b3])))

private lemma cover16 : (allB16).filter liveP = liveL16 := by decide +kernel

private lemma boxv16 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b1 b2 b3 < 2 * PF 16 b1 b2 b3) (hs : PF 16 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 16 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 3 1 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 16 3 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 2 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 16 1 2 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 1 2 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 2 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [16, b1, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b1, b2, b3] ∈ liveL16 := by
    rw [← cover16]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 _ hlv

private def liveL17 : List (List ℕ) :=
  [[17, 1, 1, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X353.down, fun _ h => nomatch h⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [17, b1, b2, b3])))

private lemma cover17 : (allB17).filter liveP = liveL17 := by decide +kernel

private lemma boxv17 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 17 b1 b2 b3 < 2 * PF 17 b1 b2 b3) (hs : PF 17 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 17 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 2 1 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 17 2 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 2 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 17 1 2 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 1 2 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 2 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [17, b1, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b1, b2, b3] ∈ liveL17 := by
    rw [← cover17]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 _ hlv

private lemma box_all {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK b0 b1 b2 b3 = true := by
  have u0 : b0 ≤ 17 := by
    by_contra hc
    have k1 : PF 18 1 1 1 ≤ PF b0 b1 b2 b3 := by unfold PF; gcongr <;> omega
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
    (he : 0 < e) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 47817 ≤ PF b0 b1 b2 b3) : caseOK b0 b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 519 := by
    by_contra hc
    have k1 : 520 * RQ 520 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 47817 * (q * RQ q) ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := by
      calc 47817 * (q * RQ q) = 47817 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 47817 * (520 * RQ 520) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 47817 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 29 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 47817 * 29 ^ 6 * RQ 29 ≤ PF b0 b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 47817 * 29 ^ 6 * RQ 29 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 29 246 2 := List.mem_range'.mpr ⟨(q - 29) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq (by omega)
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 q e : ℕ} (h : caseOK b0 b1 b2 b3 q e = true) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 q = false) :
    (14 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) = true) ∨
    okBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 : ℕ} (h : boxOK b0 b1 b2 b3 = true) (hs : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3 ∨ (baseOK (PF b0 b1 b2 b3) (SF b0 b1 b2 b3) [(3, b0), (7, b1), (11, b2), (23, b3)] = true ∧ qsOK b0 b1 b2 b3 = true) := by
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
  have M1 : 47817 * 29 ≤ PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 29 ≤ q1 ^ f1 by omega)
  have M2 : 47817 * 29 * 31 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 31 ≤ q2 ^ f2 by omega)
  have M3 : 47817 * 29 * 31 * 33 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 33 ≤ q3 ^ f3 by omega)
  have M4 : 47817 * 29 * 31 * 33 * 35 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 35 ≤ q4 ^ f4 by omega)
  have M5 : 47817 * 29 * 31 * 33 * 35 * 37 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 37 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 b3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1).divisors, d = SF b0 b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 525) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 937) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2197) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 8900) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 141919) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have hpos1 : 0 < PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_pos hPpos (pow_pos z1 _)
    have hcap : ([q2, q3, q4, q5]).prod * q6 ≤ (10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q1 ^ f1) := by
      rw [Nat.le_div_iff_mul_le hpos1]
      have : PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q3 * q4 * q5 * q6) ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by
        calc PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q3 * q4 * q5 * q6) ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q3 ≤ q3 ^ f3 by omega)) (show q4 ≤ q4 ^ f4 by omega)) (show q5 ≤ q5 ^ f5 by omega)) (show q6 ≤ q6 ^ f6 by omega))
          _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      have e : ([q2, q3, q4, q5]).prod * q6 * (PF b0 b1 b2 b3 * q1 ^ f1) = PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q3 * q4 * q5 * q6) := by simp only [List.prod_cons, List.prod_nil]; ring
      omega
    have bb := okBB_sound 4 (q1 + 2) _ _ _ [q2, q3, q4, q5] q6 (by omega) hbb rfl
      (by simp only [chainC]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) hcap
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil] at bb
    have hσd : ∑ x ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1).divisors, x = SF b0 b1 b2 b3 * sigmaPE q1 f1 * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
      rw [sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1) hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))) 1,
        sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1) hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))) 1,
        sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1) hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))) 1,
        sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1) hp2 (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))) 1,
        hσ1]
      simp only [sigmaPE_one]
    have hdd : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow q2 hf2)) (pow_dvd_pow q3 hf3)) (pow_dvd_pow q4 hf4)) (pow_dvd_pow q5 hf5)
    have hle := Nat.le_of_dvd hApos hdd
    refine nd_contra hdef (d := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1) (Dvd.dvd.mul_right hdd _) (by omega) ?_
    rw [hσd]
    calc 2 * (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1) = 2 * (PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * (q3 * (q4 * (q5 * 1))))) := by ring
      _ ≤ _ := bb
      _ = _ := by ring

end Erdos470S193A201

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  have prem0 := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S193A201.covB b0 b1 b2 b3 q1 = true
  · simp only [Erdos470S193A201.covB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    obtain ⟨hx0, hx1⟩ := hcv
    exact prem0 [(3, b0), (7, b1), (11, b2), (23, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S193A201.covB b0 b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S193A201.PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S193A201.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S193A201.mainC hb0 hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
