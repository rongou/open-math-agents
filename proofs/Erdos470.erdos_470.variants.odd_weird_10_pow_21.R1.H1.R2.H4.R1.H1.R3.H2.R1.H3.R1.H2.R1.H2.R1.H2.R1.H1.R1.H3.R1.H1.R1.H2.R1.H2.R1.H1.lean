import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1: odd weird numbers below 10^21 with prefix 3^2*5*23^e (e >= 1) and exactly 7 more primes, the first at least 29. Generic argument, no search over the later primes (s188, extending the s185 method). If the first new prime is 29 or at least 33, the case is a premise of this step. Otherwise it is 31; write n = 45*m. Every subset sum t of proper divisors with 23 <= t and t + 23 + A <= sigma(A) is shown to be reachable (PP) for A = 45*23^e*31^f by a kernel check, and PP passes from A to A*q^j for each further prime q by a step lemma (proper divisors of q*B contain the divisors of A and q times the proper divisors of B; the small sums of B other than 2, 7, 11, 22 come from the divisors 1, 3, 5, 9, 15). The size conditions follow from n < 10^21. For the last prime r, 6 divides sigma(n) - 2n, so abundance of n and deficiency of n/r give sigma(A) >= 6r + 6, which feeds the last step; then n is pseudoperfect by the complement lemma, contradicting weirdness. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S188L1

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

/- ### Part 3: subset sums grow along a coprime prime power (threshold 23) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t + 23 + A ≤ ∑ d ∈ A.divisors, d → ∃ T ⊆ A.properDivisors, ∑ d ∈ T, d = t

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

private def bad (b : ℕ) : Bool := b == 2 || b == 7 || b == 11 || b == 22

private def rep : ℕ → List ℕ
  | 1 => [1] | 3 => [3] | 4 => [1, 3] | 5 => [5] | 6 => [1, 5] | 8 => [3, 5] | 9 => [9]
  | 10 => [1, 9] | 12 => [3, 9] | 13 => [1, 3, 9] | 14 => [5, 9] | 15 => [15] | 16 => [1, 15]
  | 17 => [3, 5, 9] | 18 => [3, 15] | 19 => [1, 3, 15] | 20 => [5, 15] | 21 => [1, 5, 15]
  | _ => []

private lemma rep_ok : ∀ b, b < 23 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 45 % x = 0 ∧ x ≤ 15 := by decide

private lemma bad_prev : ∀ b, b < 23 → bad b = true → bad (b - 1) = false ∧ 1 ≤ b := by decide

private lemma small_rep {B b : ℕ} (h45 : 45 ∣ B) (hB : 15 < B) (hb : b < 23) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) h45, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 15 < A) (h45 : 45 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 23 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 23) q
  have hml := Nat.mod_lt (t - 23) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 23 ≤ a ∧ a ≤ 2 * q + 22 ∧
      (b < 23 → bad b = false) ∧ q * b + 23 ≤ t := by
    by_cases hbad : (t - 23) / q < 23 ∧ bad ((t - 23) / q) = true
    · obtain ⟨hb1, hb2⟩ := bad_prev _ hbad.1 hbad.2
      have hqb : q * 1 ≤ q * ((t - 23) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 23) / q - 1) = q * ((t - 23) / q) - q := Nat.mul_sub_one _ _
      exact ⟨23 + (t - 23) % q + q, (t - 23) / q - 1, by omega, by omega, by omega,
        fun _ => hb1, by omega⟩
    · refine ⟨23 + (t - 23) % q, (t - 23) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 23) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 23 with hb | hb
    · exact small_rep (dvd_trans h45 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 23 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨T, hT, hTs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨T, hT, by rw [hTs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 15 < A) (h45 : 45 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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
    have hBpos : 0 < A * q ^ j := by positivity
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
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by positivity)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA h45 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨T, hT, hTs⟩ := half_core hA h45 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ T, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
      omega

/- ### Part 4: the base 45 * 23 ^ e * 31 ^ f, checked by subset-sum intervals -/

private def baseOK (e f : ℕ) : Bool :=
  nodupBool (divsD [(3, 2), (5, 1), (23, e), (31, f)]) &&
  (divsD [(3, 2), (5, 1), (23, e), (31, f)]).all (fun d => decide (45 * (23 ^ e * 31 ^ f) % d = 0)) &&
  containedB [(23, 78 * (sigmaPE 23 e * sigmaPE 31 f) - 45 * (23 ^ e * 31 ^ f) - 23)]
    (subsetSumIvs (divsD [(3, 2), (5, 1), (23, e), (31, f)])) &&
  decide (78 * (sigmaPE 23 e * sigmaPE 31 f) < 90 * (23 ^ e * 31 ^ f) + 23)

private lemma sig45 : ∑ d ∈ (45 : ℕ).divisors, d = 78 := by decide

private lemma ndvd45 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : ¬ p ∣ 45 := by
  intro hd
  have h' : p ∣ 3 ^ 2 * 5 := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp h' with h | h
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

private lemma cop45 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : Nat.Coprime 45 p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr (ndvd45 hp h5)).symm

private lemma cop_m0 (e f : ℕ) : Nat.Coprime 45 (23 ^ e * 31 ^ f) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))

private lemma sig_m0 (e f : ℕ) :
    ∑ d ∈ (23 ^ e * 31 ^ f).divisors, d = sigmaPE 23 e * sigmaPE 31 f := by
  rw [sum_divisors_mul_coprime (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 23 31)),
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num), sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma pp_base {e f : ℕ} (hok : baseOK e f = true) : PP (45 * (23 ^ e * 31 ^ f)) := by
  have hσ : ∑ d ∈ (45 * (23 ^ e * 31 ^ f)).divisors, d = 78 * (sigmaPE 23 e * sigmaPE 31 f) := by
    rw [sum_divisors_mul_coprime (cop_m0 e f), sig45, sig_m0]
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hlt⟩ := hok
  have hNpos : 0 < 45 * (23 ^ e * 31 ^ f) := by positivity
  have hv : ValidIvs (45 * (23 ^ e * 31 ^ f)).divisors
      (subsetSumIvs (divsD [(3, 2), (5, 1), (23, e), (31, f)])) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_nodupBool hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hNpos.ne'⟩
  have hv2 := validIvs_contained hv hc
  intro t ht3 htle
  rw [hσ] at htle
  obtain ⟨T, hT, hs⟩ := hv2 _ (List.mem_singleton_self _) t ht3 (by simp only; omega)
  refine ⟨T, ?_, hs⟩
  intro d hd
  have hdd := Nat.mem_divisors.mp (hT hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hdd.1, lt_of_le_of_ne (Nat.le_of_dvd hNpos hdd.1) ?_⟩
  rintro rfl
  have := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  omega

/- ### Part 5: the base table, for 1 <= e <= 6 and 1 <= f <= 5 -/

private def baseRow (e : ℕ) : Bool :=
  (List.range' 1 5).all (fun f =>
    !decide (45 * (23 ^ e * 31 ^ f) * 2938330395 < 10 ^ 21) || baseOK e f)

private def B1 : PLift (baseRow 1 = true) := ⟨by decide +kernel⟩
private def B2 : PLift (baseRow 2 = true) := ⟨by decide +kernel⟩
private def B3 : PLift (baseRow 3 = true) := ⟨by decide +kernel⟩
private def B4 : PLift (baseRow 4 = true) := ⟨by decide +kernel⟩
private def B5 : PLift (baseRow 5 = true) := ⟨by decide +kernel⟩
private def B6 : PLift (baseRow 6 = true) := ⟨by decide +kernel⟩

private lemma row_ok {e f : ℕ} (h : baseRow e = true) (hf : 1 ≤ f) (hf5 : f ≤ 5)
    (hsz : 45 * (23 ^ e * 31 ^ f) * 2938330395 < 10 ^ 21) : baseOK e f = true := by
  have hx := List.all_eq_true.mp h f (List.mem_range'_1.mpr ⟨hf, by omega⟩)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hx
  rcases hx with hx | hx
  · omega
  · exact hx

private lemma base_all {e f : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f)
    (hsz : 45 * (23 ^ e * 31 ^ f) * 2938330395 < 10 ^ 21) : PP (45 * (23 ^ e * 31 ^ f)) := by
  have k1 : 23 ≤ 23 ^ e := Nat.le_self_pow (by omega) 23
  have k2 : 31 ≤ 31 ^ f := Nat.le_self_pow (by omega) 31
  have he6 : e ≤ 6 := by
    by_contra hc
    have k3 : 23 ^ 7 ≤ 23 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have k4 : 23 ^ 7 * 31 ≤ 23 ^ e * 31 ^ f := Nat.mul_le_mul k3 k2
    have k5 : (23 : ℕ) ^ 7 = 3404825447 := by norm_num
    omega
  have hf5 : f ≤ 5 := by
    by_contra hc
    have k3 : 31 ^ 6 ≤ 31 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
    have k4 : 23 * 31 ^ 6 ≤ 23 ^ e * 31 ^ f := Nat.mul_le_mul k1 k3
    have k5 : (31 : ℕ) ^ 6 = 887503681 := by norm_num
    omega
  refine pp_base ?_
  interval_cases e
  · exact row_ok B1.down hf hf5 hsz
  · exact row_ok B2.down hf hf5 hsz
  · exact row_ok B3.down hf hf5 hsz
  · exact row_ok B4.down hf hf5 hsz
  · exact row_ok B5.down hf hf5 hsz
  · exact row_ok B6.down hf hf5 hsz

/- ### Part 6: the chain 45 * m, the size caps and the last prime -/

private lemma inv45 {m : ℕ} (hm : 0 < m) (hc : Nat.Coprime 45 m) :
    ∑ d ∈ (45 * m).divisors, d = 78 * ∑ d ∈ m.divisors, d ∧ m ≤ ∑ d ∈ m.divisors, d :=
  ⟨by rw [sum_divisors_mul_coprime hc, sig45],
   Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
     (Nat.mem_divisors_self m hm.ne')⟩

private lemma cond2 {m q : ℕ} (hm : 2 ≤ m) (hc : Nat.Coprime 45 m) (hq : 33 ≤ q) :
    (∑ d ∈ (45 * m).divisors, d) + 46 * q + q * (45 * m) ≤ q * ∑ d ∈ (45 * m).divisors, d := by
  obtain ⟨h1, h2⟩ := inv45 (by omega) hc
  rw [h1]
  have h3 : q * m ≤ q * ∑ d ∈ m.divisors, d := Nat.mul_le_mul_left q h2
  have h5 : 33 * (∑ d ∈ m.divisors, d) ≤ q * ∑ d ∈ m.divisors, d := Nat.mul_le_mul_right _ hq
  have h6 : q * 2 ≤ q * ∑ d ∈ m.divisors, d := Nat.mul_le_mul_left q (by omega)
  have e1 : q * (45 * m) = 45 * (q * m) := by ring
  have e2 : q * (78 * ∑ d ∈ m.divisors, d) = 78 * (q * ∑ d ∈ m.divisors, d) := by ring
  rw [e1, e2]
  omega

private lemma ndvd_A {m q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (hqm : ¬ q ∣ m) : ¬ q ∣ 45 * m := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact ndvd45 hq (by omega) h
  · exact hqm h

private lemma grow {m q : ℕ} (hm : 7 ≤ m) (hc : Nat.Coprime 45 m) (hP : PP (45 * m))
    (hq : q.Prime) (h33 : 33 ≤ q) (hqm : ¬ q ∣ m) (hsz : 2 * q + 45 ≤ 33 * m) (e : ℕ) :
    PP (45 * (m * q ^ e)) := by
  obtain ⟨h1, h2⟩ := inv45 (by omega) hc
  have := step (A := 45 * m) (q := q) (by omega) (dvd_mul_right 45 m) hq (ndvd_A hq (by omega) hqm)
    hP (by rw [h1]; omega) (cond2 (by omega) hc h33) e
  rwa [mul_assoc] at this

private lemma cop_grow {m q e : ℕ} (hc : Nat.Coprime 45 m) (hq : q.Prime) (h7 : 7 ≤ q) :
    Nat.Coprime 45 (m * q ^ e) :=
  Nat.Coprime.mul_right hc (Nat.Coprime.pow_right _ (cop45 hq (by omega)))

private lemma finish {m r e : ℕ} (hm : 7 ≤ m) (hc : Nat.Coprime 45 m) (hP : PP (45 * m))
    (hr : r.Prime) (h33 : 33 ≤ r) (hrm : ¬ r ∣ m) (he : 0 < e)
    (hab : (45 * (m * r ^ e)).Abundant)
    (hdef : ∀ d ∈ (45 * (m * r ^ e)).properDivisors, d.Deficient) :
    (45 * (m * r ^ e)).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hrA := ndvd_A hr (by omega) hrm
  obtain ⟨hσA, hmσ⟩ := inv45 (by omega) hc
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hNeq : 45 * (m * r ^ (k + 1)) = 45 * m * r ^ (k + 1) := by ring
  rw [hNeq] at hab hdef ⊢
  have hBpos : 0 < 45 * m * r ^ k := by positivity
  have hNpos : 0 < 45 * m * r ^ (k + 1) := by positivity
  have hBmem : 45 * m * r ^ k ∈ (45 * m * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨r, by rw [pow_succ]; ring⟩, ?_⟩
    have : 45 * m * r ^ (k + 1) = r * (45 * m * r ^ k) := by rw [pow_succ]; ring
    rw [this]; nlinarith
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have F1 : ∑ d ∈ (45 * m * r ^ (k + 1)).divisors, d =
      78 * (∑ d ∈ m.divisors, d) + 78 * (r * ((∑ d ∈ m.divisors, d) * sigmaPE r k)) := by
    rw [sig_mul_pow hr hrA (k + 1), hσA, sigmaPE_succ_eq]; ring
  have F2 : 45 * m * r ^ (k + 1) = 45 * (r * (m * r ^ k)) := by rw [pow_succ]; ring
  have F3 : ∑ d ∈ (45 * m * r ^ k).divisors, d = 78 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) := by
    rw [sig_mul_pow hr hrA k, hσA]; ring
  have F4 : 45 * m * r ^ k = 45 * (m * r ^ k) := by ring
  have G1 : 78 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) + 6 ≤ 90 * (m * r ^ k) := by
    rw [F3, F4] at hsB; rw [F4] at hBdef; omega
  have G2 : r * (78 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) + 6) ≤ r * (90 * (m * r ^ k)) :=
    Nat.mul_le_mul_left r G1
  have G3 : r * (78 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) + 6) =
      78 * (r * ((∑ d ∈ m.divisors, d) * sigmaPE r k)) + 6 * r := by ring
  have G4 : r * (90 * (m * r ^ k)) = 90 * (r * (m * r ^ k)) := by ring
  rw [G3, G4] at G2
  have hsN' := hsN
  have hab' := hab
  rw [F1, F2] at hsN'
  rw [F2] at hab'
  have G5 : 6 * r + 6 ≤ 78 * ∑ d ∈ m.divisors, d := by omega
  have hPN := step (A := 45 * m) (q := r) (by omega) (dvd_mul_right 45 m) hr hrA hP
    (by rw [hσA]; omega) (cond2 (by omega) hc h33) (k + 1)
  have hX1 : 1 ≤ r ^ (k + 1) := Nat.one_le_pow _ _ hr.pos
  have hN45 : 45 * m * 1 ≤ 45 * m * r ^ (k + 1) := Nat.mul_le_mul_left _ hX1
  have hdvd : 45 ∣ 45 * m * r ^ (k + 1) := ⟨m * r ^ (k + 1), by ring⟩
  have K1 : 2 * (45 * m * r ^ (k + 1)) < ∑ d ∈ (45 * m * r ^ (k + 1)).divisors, d := by
    rw [F1, F2]; omega
  have K2 : 6 ≤ (∑ d ∈ (45 * m * r ^ (k + 1)).divisors, d) - 2 * (45 * m * r ^ (k + 1)) := by
    rw [F1, F2]; omega
  have K3 : ((∑ d ∈ (45 * m * r ^ (k + 1)).divisors, d) - 2 * (45 * m * r ^ (k + 1))) % 6 = 0 := by
    rw [F1, F2]; omega
  set g := (∑ d ∈ (45 * m * r ^ (k + 1)).divisors, d) - 2 * (45 * m * r ^ (k + 1)) with hg
  by_cases hbig : 23 ≤ g
  · obtain ⟨T, hT, hTs⟩ := hPN g hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hT (hTs.trans hg)
  · have hb : bad g = false := by
      have : g = 6 ∨ g = 12 ∨ g = 18 := by omega
      rcases this with h | h | h <;> rw [h] <;> rfl
    obtain ⟨T, hT, hTs⟩ := small_rep hdvd (by omega) (by omega) hb
    exact pseudoperfect_of_complement hNpos K1 hT (hTs.trans hg)

private lemma size_ok {m q k M : ℕ} (h : 45 * m * q ^ k < 10 ^ 21) (hM : M ≤ m) (h45 : 45 ≤ M)
    (hbig : 10 ^ 21 ≤ 45 * M * (16 * M) ^ k) : 2 * q + 45 ≤ 33 * m := by
  by_contra hc
  have hq : 16 * M ≤ q := by omega
  have : 45 * M * (16 * M) ^ k ≤ 45 * m * q ^ k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 45 hM) (Nat.pow_le_pow_left hq k)
  omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma ndvd_m0 {q e f : ℕ} (hq : q.Prime) (h : 33 ≤ q) : ¬ q ∣ 23 ^ e * 31 ^ f :=
  ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))

private lemma mainC {e f q2 f2 q3 f3 q4 f4 q5 f5 q6 f6 q7 f7 : ℕ}
    (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime) (hp7 : q7.Prime)
    (he : 0 < e) (hf : 0 < f) (h2 : 33 ≤ q2) (h3 : q2 + 2 ≤ q3) (h4 : q3 + 2 ≤ q4) (h5 : q4 + 2 ≤ q5) (h6 : q5 + 2 ≤ q6) (h7 : q6 + 2 ≤ q7)
    (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6) (hf7 : 0 < f7)
    (hlt : 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) < 10 ^ 21)
    (hab : (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7)).Abundant)
    (hdef : ∀ d ∈ (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7)).properDivisors, d.Deficient) :
    (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7)).Pseudoperfect := by
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have k7 := Nat.le_self_pow hf7.ne' q7
  have z7 := hp7.pos
  have ke := Nat.le_self_pow he.ne' 23
  have kf := Nat.le_self_pow hf.ne' 31
  have m0pos : 0 < 23 ^ e * 31 ^ f := by positivity
  have l2 : 33 ≤ q2 := by omega
  have l3 : 35 ≤ q3 := by omega
  have l4 : 37 ≤ q4 := by omega
  have l5 : 39 ≤ q5 := by omega
  have l6 : 41 ≤ q6 := by omega
  have l7 : 43 ≤ q7 := by omega
  have s1 : 45 * (23 ^ e * 31 ^ f) * 2938330395 < 10 ^ 21 := by
    have hh : 33 * 35 * 37 * 39 * 41 * 43 ≤ q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 33 ≤ q2 ^ f2 by omega) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega)) (show 41 ≤ q6 ^ f6 by omega)) (show 43 ≤ q7 ^ f7 by omega)
    calc 45 * (23 ^ e * 31 ^ f) * 2938330395 = 45 * (23 ^ e * 31 ^ f) * (33 * 35 * 37 * 39 * 41 * 43) := by norm_num
      _ ≤ 45 * (23 ^ e * 31 ^ f) * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ hh
      _ = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      _ < 10 ^ 21 := hlt
  have s2 : 45 * (23 ^ e * 31 ^ f) * q2 ^ 6 < 10 ^ 21 := by
    have hh : q2 * q2 * q2 * q2 * q2 * q2 ≤ q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show q2 ≤ q2 ^ f2 by omega) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega)) (show q2 ≤ q7 ^ f7 by omega)
    calc 45 * (23 ^ e * 31 ^ f) * q2 ^ 6 = 45 * (23 ^ e * 31 ^ f) * (q2 * q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ 45 * (23 ^ e * 31 ^ f) * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ hh
      _ = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      _ < 10 ^ 21 := hlt
  have s3 : 45 * (23 ^ e * 31 ^ f * q2 ^ f2) * q3 ^ 5 < 10 ^ 21 := by
    have hh : q3 * q3 * q3 * q3 * q3 ≤ q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show q3 ≤ q3 ^ f3 by omega) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega)) (show q3 ≤ q7 ^ f7 by omega)
    calc 45 * (23 ^ e * 31 ^ f * q2 ^ f2) * q3 ^ 5 = 45 * (23 ^ e * 31 ^ f * q2 ^ f2) * (q3 * q3 * q3 * q3 * q3) := by ring
      _ ≤ 45 * (23 ^ e * 31 ^ f * q2 ^ f2) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ hh
      _ = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      _ < 10 ^ 21 := hlt
  have s4 : 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3) * q4 ^ 4 < 10 ^ 21 := by
    have hh : q4 * q4 * q4 * q4 ≤ q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show q4 ≤ q4 ^ f4 by omega) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega)) (show q4 ≤ q7 ^ f7 by omega)
    calc 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3) * q4 ^ 4 = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3) * (q4 * q4 * q4 * q4) := by ring
      _ ≤ 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3) * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ hh
      _ = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      _ < 10 ^ 21 := hlt
  have s5 : 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * q5 ^ 3 < 10 ^ 21 := by
    have hh : q5 * q5 * q5 ≤ q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul (Nat.mul_le_mul (show q5 ≤ q5 ^ f5 by omega) (show q5 ≤ q6 ^ f6 by omega)) (show q5 ≤ q7 ^ f7 by omega)
    calc 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * q5 ^ 3 = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (q5 * q5 * q5) := by ring
      _ ≤ 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ hh
      _ = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      _ < 10 ^ 21 := hlt
  have s6 : 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) * q6 ^ 2 < 10 ^ 21 := by
    have hh : q6 * q6 ≤ q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul (show q6 ≤ q6 ^ f6 by omega) (show q6 ≤ q7 ^ f7 by omega)
    calc 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) * q6 ^ 2 = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) * (q6 * q6) := by ring
      _ ≤ 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) * (q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ hh
      _ = 45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 23 * 31 ≤ 23 ^ e * 31 ^ f := Nat.mul_le_mul (show 23 ≤ 23 ^ e by omega) (show 31 ≤ 31 ^ f by omega)
  have M2 : 23 * 31 * 33 ≤ 23 ^ e * 31 ^ f * q2 ^ f2 := Nat.mul_le_mul (Nat.mul_le_mul (show 23 ≤ 23 ^ e by omega) (show 31 ≤ 31 ^ f by omega)) (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 23 * 31 * 33 * 35 ≤ 23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 23 ≤ 23 ^ e by omega) (show 31 ≤ 31 ^ f by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 23 * 31 * 33 * 35 * 37 ≤ 23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 23 ≤ 23 ^ e by omega) (show 31 ≤ 31 ^ f by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)
  have M5 : 23 * 31 * 33 * 35 * 37 * 39 ≤ 23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 23 ≤ 23 ^ e by omega) (show 31 ≤ 31 ^ f by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega)
  have P1 : PP (45 * (23 ^ e * 31 ^ f)) := base_all (by omega) (by omega) s1
  have c1 : Nat.Coprime 45 (23 ^ e * 31 ^ f) := cop_m0 e f
  have P2 : PP (45 * (23 ^ e * 31 ^ f * q2 ^ f2)) := grow (by omega) c1 P1 hp2 (by omega)
      (ndvd_m0 hp2 (by omega))
      (size_ok s2 M1 (by norm_num) (by norm_num)) f2
  have c2 : Nat.Coprime 45 (23 ^ e * 31 ^ f * q2 ^ f2) := cop_grow c1 hp2 (by omega)
  have P3 : PP (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3)) := grow (by omega) c2 P2 hp3 (by omega)
      (ndvd_mul2 hp3 (ndvd_m0 hp3 (by omega)) (ndvd_pow hp3 hp2 (by omega)))
      (size_ok s3 M2 (by norm_num) (by norm_num)) f3
  have c3 : Nat.Coprime 45 (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3) := cop_grow c2 hp3 (by omega)
  have P4 : PP (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := grow (by omega) c3 P3 hp4 (by omega)
      (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_m0 hp4 (by omega)) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
      (size_ok s4 M3 (by norm_num) (by norm_num)) f4
  have c4 : Nat.Coprime 45 (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := cop_grow c3 hp4 (by omega)
  have P5 : PP (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5)) := grow (by omega) c4 P4 hp5 (by omega)
      (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_m0 hp5 (by omega)) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
      (size_ok s5 M4 (by norm_num) (by norm_num)) f5
  have c5 : Nat.Coprime 45 (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := cop_grow c4 hp5 (by omega)
  have P6 : PP (45 * (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6)) := grow (by omega) c5 P5 hp6 (by omega)
      (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_m0 hp6 (by omega)) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega)))
      (size_ok s6 M5 (by norm_num) (by norm_num)) f6
  have c6 : Nat.Coprime 45 (23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := cop_grow c5 hp6 (by omega)
  have M6 : 23 * 31 * 33 * 35 * 37 * 39 * 41 ≤ 23 ^ e * 31 ^ f * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul M5 (show 41 ≤ q6 ^ f6 by omega)
  exact finish (by omega) c6 P6 hp7 (by omega)
    (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_m0 hp7 (by omega)) (ndvd_pow hp7 hp2 (by omega))) (ndvd_pow hp7 hp3 (by omega))) (ndvd_pow hp7 hp4 (by omega))) (ndvd_pow hp7 hp5 (by omega))) (ndvd_pow hp7 hp6 (by omega))) hf7 hab hdef

end Erdos470S188L1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem1, prem2, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb1⟩, ⟨-, rfl, -, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb1 hb2
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  rcases (show q1 = 29 ∨ q1 = 31 ∨ 33 ≤ q1 by obtain ⟨k, hk⟩ := hodd1; omega) with rfl | rfl | h33
  · exact prem1 [(3, 2), (5, 1), (23, b3), (29, f1)] ys
      ⟨List.Forall₂.cons ⟨by norm_num, rfl, le_refl _, fun _ => rfl⟩
        (List.Forall₂.cons ⟨by norm_num, rfl, le_refl _, fun _ => rfl⟩
          (List.Forall₂.cons ⟨hpa3, rfl, hb3, fun h => absurd h (by decide)⟩
            (List.Forall₂.cons ⟨by norm_num, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ List.Forall₂.nil))),
        hrest, by simpa using hl⟩ hpw
  · rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨⟨q7, f7⟩, _ | ⟨y8, ys⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5,
      hc6, -, hp6, -, hf6, hc7, -, hp7, -, hf7, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = 45 * (23 ^ b3 * 31 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact hw.2 (Erdos470S188L1.mainC hp2 hp3 hp4 hp5 hp6 hp7 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hf2 hf3 hf4 hf5 hf6 hf7 hlt hw.1 hdef)
  · exact prem2 [(3, 2), (5, 1), (23, b3)] ((q1, f1) :: ys)
      ⟨List.Forall₂.cons ⟨by norm_num, rfl, le_refl _, fun _ => rfl⟩
        (List.Forall₂.cons ⟨by norm_num, rfl, le_refl _, fun _ => rfl⟩
          (List.Forall₂.cons ⟨hpa3, rfl, hb3, fun h => absurd h (by decide)⟩ List.Forall₂.nil)),
        by simp only [List.foldr_cons]; exact ⟨h33, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
