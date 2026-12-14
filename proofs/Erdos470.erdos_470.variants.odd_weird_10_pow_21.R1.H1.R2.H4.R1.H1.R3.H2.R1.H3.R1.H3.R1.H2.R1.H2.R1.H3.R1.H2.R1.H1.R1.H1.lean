import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 21. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 7, small sums other than 2, 5, 6 come from divisors of 13167) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A199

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

/- ### Subset sums grow along a coprime prime power (threshold 7) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t + 7 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6]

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
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | _ => 0

private lemma rep_ok : ∀ b, b < 7 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 13167 % x = 0 ∧ x < 13167 := by decide

private lemma shift_ok : ∀ b, b < 7 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 13167 ∣ B) (hB : 13167 ≤ B) (hb : b < 7) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 13167 ≤ A) (hP0 : 13167 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 13167 ≤ A) (hP0 : 13167 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1895/1000 -/

private lemma grow' {A q : ℕ} (hA : 13167 ≤ A) (hP0 : 13167 ∣ A) (hP : PP A)
    (hr : 1895 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1895 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1895 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 21 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 13167 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1895 * A) = 1895 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1895 * (A * q ^ e) = (1895 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 13167 ≤ A) (hP0 : 13167 ∣ A) (hP : PP A)
    (hr : 1895 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q) (hs : 4 * q + 15 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1895 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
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

private lemma finish {A r e g : ℕ} (hA : 13167 ≤ A) (hP0 : 13167 ∣ A) (hP : PP A)
    (hr0 : 1895 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 31 ≤ r) (he : 0 < e)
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
  have hP0N : 13167 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 13167 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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
  decide (1895 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1895 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  nle (2 * den) (num) || (nle (14) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (3 * min cap ((2 * A - 1) / d) + 13 + A) (S) &&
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
      PP A ∧ 1895 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 13167 ≤ A → 13167 ∣ A → 31 ≤ lo + 2 * k →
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
    3 * r + 13 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 13167 ≤ A) (hP0 : 13167 ∣ A) (hP : PP A)
    (hr0 : 1895 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 13167 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 13167 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 7 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 13167 ≤ A → 13167 ∣ A → 21 ≤ lo → 31 ≤ lo + 2 * k →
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
    have hAq : 13167 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^e * 11^e * 19^e times 6 further primes, the first at least 21. -/

private def PF (b0 b1 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 11 ^ b2 * 19 ^ b3

private def SF (b0 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 19 b3

private lemma sigPF (b0 b1 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3).divisors, d = SF b0 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 11 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b0 b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 13167 ≤ PF b0 b1 b2 b3 := by
  unfold PF
  calc (13167 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 11 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 13167 ∣ PF b0 b1 b2 b3 := by
  unfold PF
  rw [show (13167 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b0 b1 _b2 _b3 q : ℕ) : Bool :=
  (b0 == 2 && decide (31 ≤ q)) ||
  ((decide (3 ≤ b0) && b1 == 1 && q == 61) ||
  ((decide (3 ≤ b0) && b1 == 1 && q == 67) ||
  ((decide (3 ≤ b0) && b1 == 1 && q == 73) ||
  ((decide (3 ≤ b0) && b1 == 1 && q == 79) ||
  ((b0 == 3 && b1 == 1 && decide (91 ≤ q)))))))

private def caseOK (b0 b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 q ||
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) ||
  decide (SF b0 b1 b2 b3 * tN q 5 ≤ 2 * PF b0 b1 b2 b3 * tD q 5)

private def qsR (b0 b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b0 b1 b2 b3 q e))

private def qsOK (b0 b1 b2 b3 : ℕ) : Bool := qsR b0 b1 b2 b3 21 313

private def boxOK (b0 b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * 293096475 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3) ||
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
    (hcut : SF b0 b1 b2 b3 * tN (21 + 2 * c) 5 ≤ 2 * PF b0 b1 b2 b3 * tD (21 + 2 * c) 5) : qsOK b0 b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 21 + 2 * c ≤ 21 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 5 _ _ hqq (by omega)
    have hD := tD_pos 5 (21 + 2 * c) (by omega)
    have k1 : SF b0 b1 b2 b3 * tN (21 + 2 * i) 5 ≤ 2 * PF b0 b1 b2 b3 * tD (21 + 2 * i) 5 := by
      have k2 := Nat.mul_le_mul_right (tD (21 + 2 * i) 5) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b1 b2 b3 * tN (21 + 2 * i) 5 * tD (21 + 2 * c) 5
          = SF b0 b1 b2 b3 * (tN (21 + 2 * i) 5 * tD (21 + 2 * c) 5) := by ring
        _ ≤ SF b0 b1 b2 b3 * (tN (21 + 2 * c) 5 * tD (21 + 2 * i) 5) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b1 b2 b3 * tN (21 + 2 * c) 5 * tD (21 + 2 * i) 5 := by ring
        _ ≤ 2 * PF b0 b1 b2 b3 * tD (21 + 2 * c) 5 * tD (21 + 2 * i) 5 := k2
        _ = 2 * PF b0 b1 b2 b3 * tD (21 + 2 * i) 5 * tD (21 + 2 * c) 5 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 7 + 7 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 14 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 7 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 7 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 7 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 7 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 7 + m * q ^ a) = q * ((t - w) / q) + 7 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 7 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private lemma run3 : ∀ s, 18 ≤ s → s ≤ 18 + 3 - 1 → ∃ U ⊆ (1463 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [19, 11, 7, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 1463 ∣ m) (ha : 1 ≤ a) (hA : 13167 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1895 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1895 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 18 ≤ s → s ≤ 18 + 3 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run3 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run7 : ∀ s, 9 ≤ s → s ≤ 9 + 7 - 1 → ∃ U ⊆ (1881 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [11, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp7 {m a : ℕ} (hqm : ¬ 7 ∣ m) (hm0 : 1881 ∣ m) (ha : 1 ≤ a) (hA : 13167 ≤ m * 7 ^ a)
    (hP : PP (m * 7 ^ a)) (hr : 1895 * (m * 7 ^ a) ≤ 1000 * ∑ d ∈ (m * 7 ^ a).divisors, d) :
    PP (m * 7 ^ (a + 1)) ∧ 1895 * (m * 7 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 7 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 9 ≤ s → s ≤ 9 + 7 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run7 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run11 : ∀ s, 19 ≤ s → s ≤ 19 + 11 - 1 → ∃ U ⊆ (1197 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp11 {m a : ℕ} (hqm : ¬ 11 ∣ m) (hm0 : 1197 ∣ m) (ha : 1 ≤ a) (hA : 13167 ≤ m * 11 ^ a)
    (hP : PP (m * 11 ^ a)) (hr : 1895 * (m * 11 ^ a) ≤ 1000 * ∑ d ∈ (m * 11 ^ a).divisors, d) :
    PP (m * 11 ^ (a + 1)) ∧ 1895 * (m * 11 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 11 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 11 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run11 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 7 ≤ s → s ≤ 7 + 19 - 1 → ∃ U ⊆ (693 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [21, 11, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 693 ∣ m) (ha : 1 ≤ a) (hA : 13167 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1895 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1895 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 7 ≤ s → s ≤ 7 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 2 1 1 1) ∧ 1895 * PF 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF 2 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 2 1 1 1) (fs := [(3, 2), (7, 1), (11, 1), (19, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 2 ≤ b0) : PP (PF b0 1 1 1) ∧ 1895 * PF b0 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (7 ^ 1 * 11 ^ 1 * 19 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1463 ∣ 7 ^ 1 * 11 ^ 1 * 19 ^ 1 := by norm_num
    have hA : 13167 ≤ (7 ^ 1 * 11 ^ 1 * 19 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp3 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 7 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 11 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b1 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) : PP (PF b0 b1 1 1) ∧ 1895 * PF b0 b1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 = (3 ^ b0 * 11 ^ 1 * 19 ^ 1) * 7 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1881 ∣ 3 ^ b0 * 11 ^ 1 * 19 ^ 1 := by
      rw [show (1881 : ℕ) = 3 ^ 2 * 11 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _))
    have hA : 13167 ≤ (3 ^ b0 * 11 ^ 1 * 19 ^ 1) * 7 ^ n := by rw [← e1]; exact P0_le hb0 hn (le_refl _) (le_refl _)
    exact bp7 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 11 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b0 b1 b2 1) ∧ 1895 * PF b0 b1 b2 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS2 hb0 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 x 1 = (3 ^ b0 * 7 ^ b1 * 19 ^ 1) * 11 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1197 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ 1 := by
      rw [show (1197 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (dvd_refl _))
    have hA : 13167 ≤ (3 ^ b0 * 7 ^ b1 * 19 ^ 1) * 11 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hn (le_refl _)
    exact bp11 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b0 b1 b2 b3) ∧ 1895 * PF b0 b1 b2 b3 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS3 hb0 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 x = (3 ^ b0 * 7 ^ b1 * 11 ^ b2) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 693 ∣ 3 ^ b0 * 7 ^ b1 * 11 ^ b2 := by
      rw [show (693 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2))
    have hA : 13167 ≤ (3 ^ b0 * 7 ^ b1 * 11 ^ b2) * 19 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hn
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 11 ^ b2)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b0 b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 lo a = true) (h2 : qsR b0 b1 b2 b3 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 q e : ℕ} (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) : caseOK b0 b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def QS2 : PLift (qsR 2 1 1 1 21 4 = true) := ⟨by decide +kernel⟩
private def C3 : PLift (caseOK 2 1 1 1 29 1 = true) := ⟨by decide +kernel⟩
private def T4 : PLift (qloop (gBB 1) 2 99496 1583 3952300624 505154357760 253017190503 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 3952300624 505154357760 253017190503 230 1123 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 1) 2 3952300624 505154357760 253017190503 274 575 = true) := ⟨by decide +kernel⟩
private lemma O7 : gBB 2 315 3952300624 505154357760 253017190503 = true :=
  gBB_succ (k := 1) (J := 575) (by decide +kernel) (qloop_seg (gBB 1) 2 3952300624 505154357760 253017190503 274 99726 575 S6.down (qloop_seg (gBB 1) 2 3952300624 505154357760 253017190503 230 99496 1123 S5.down T4.down))

private def E8 : PLift (eloop (gBB 2) 3 313 1237070095426 1608771840 808361631 99 97969 98283 = true) := ⟨by decide +kernel⟩
private def T9 : PLift (qloop (gBB 1) 2 99485 1553 3737371889 534112250880 267567699861 = true) := ⟨by decide +kernel⟩
private def S10 : PLift (segQ (gBB 1) 2 3737371889 534112250880 267567699861 170 1213 = true) := ⟨by decide +kernel⟩
private def S11 : PLift (segQ (gBB 1) 2 3737371889 534112250880 267567699861 108 997 = true) := ⟨by decide +kernel⟩
private def S12 : PLift (segQ (gBB 1) 2 3737371889 534112250880 267567699861 237 523 = true) := ⟨by decide +kernel⟩
private lemma O13 : gBB 2 333 3737371889 534112250880 267567699861 = true :=
  gBB_succ (k := 1) (J := 523) (by decide +kernel) (qloop_seg (gBB 1) 2 3737371889 534112250880 267567699861 237 99763 523 S12.down (qloop_seg (gBB 1) 2 3737371889 534112250880 267567699861 108 99655 997 S11.down (qloop_seg (gBB 1) 2 3737371889 534112250880 267567699861 170 99485 1213 S10.down T9.down)))

private def E14 : PLift (eloop (gBB 2) 3 331 1237070095426 1608771840 808361631 99 109561 109893 = true) := ⟨by decide +kernel⟩
private def T15 : PLift (qloop (gBB 1) 2 99492 1525 3670831143 543764881920 272417869647 = true) := ⟨by decide +kernel⟩
private def S16 : PLift (segQ (gBB 1) 2 3670831143 543764881920 272417869647 186 1153 = true) := ⟨by decide +kernel⟩
private def S17 : PLift (segQ (gBB 1) 2 3670831143 543764881920 272417869647 117 919 = true) := ⟨by decide +kernel⟩
private def S18 : PLift (segQ (gBB 1) 2 3670831143 543764881920 272417869647 205 509 = true) := ⟨by decide +kernel⟩
private lemma O19 : gBB 2 339 3670831143 543764881920 272417869647 = true :=
  gBB_succ (k := 1) (J := 509) (by decide +kernel) (qloop_seg (gBB 1) 2 3670831143 543764881920 272417869647 205 99795 509 S18.down (qloop_seg (gBB 1) 2 3670831143 543764881920 272417869647 117 99678 919 S17.down (qloop_seg (gBB 1) 2 3670831143 543764881920 272417869647 186 99492 1153 S16.down T15.down)))

private def E20 : PLift (eloop (gBB 2) 3 337 1237070095426 1608771840 808361631 99 113569 113907 = true) := ⟨by decide +kernel⟩
private def T21 : PLift (qloop (gBB 1) 2 99548 1357 3370763202 592028037120 296668718577 = true) := ⟨by decide +kernel⟩
private def S22 : PLift (segQ (gBB 1) 2 3370763202 592028037120 296668718577 160 1037 = true) := ⟨by decide +kernel⟩
private def S23 : PLift (segQ (gBB 1) 2 3370763202 592028037120 296668718577 125 787 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 1) 2 3370763202 592028037120 296668718577 167 453 = true) := ⟨by decide +kernel⟩
private lemma O25 : gBB 2 369 3370763202 592028037120 296668718577 = true :=
  gBB_succ (k := 1) (J := 453) (by decide +kernel) (qloop_seg (gBB 1) 2 3370763202 592028037120 296668718577 167 99833 453 S24.down (qloop_seg (gBB 1) 2 3370763202 592028037120 296668718577 125 99708 787 S23.down (qloop_seg (gBB 1) 2 3370763202 592028037120 296668718577 160 99548 1037 S22.down T21.down)))

private def E26 : PLift (eloop (gBB 2) 3 367 1237070095426 1608771840 808361631 99 134689 135057 = true) := ⟨by decide +kernel⟩
private def T27 : PLift (qloop (gBB 1) 2 99587 1241 3116045580 640291192320 320919567507 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segQ (gBB 1) 2 3116045580 640291192320 320919567507 167 907 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 1) 2 3116045580 640291192320 320919567507 99 709 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 1) 2 3116045580 640291192320 320919567507 147 415 = true) := ⟨by decide +kernel⟩
private lemma O31 : gBB 2 399 3116045580 640291192320 320919567507 = true :=
  gBB_succ (k := 1) (J := 415) (by decide +kernel) (qloop_seg (gBB 1) 2 3116045580 640291192320 320919567507 147 99853 415 S30.down (qloop_seg (gBB 1) 2 3116045580 640291192320 320919567507 99 99754 709 S29.down (qloop_seg (gBB 1) 2 3116045580 640291192320 320919567507 167 99587 907 S28.down T27.down)))

private def E32 : PLift (eloop (gBB 2) 3 397 1237070095426 1608771840 808361631 99 157609 158007 = true) := ⟨by decide +kernel⟩
private def T33 : PLift (qloop (gBB 1) 2 99603 1205 3024621260 659596454400 330619907079 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 1) 2 3024621260 659596454400 330619907079 149 907 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 1) 2 3024621260 659596454400 330619907079 108 691 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 1) 2 3024621260 659596454400 330619907079 140 411 = true) := ⟨by decide +kernel⟩
private lemma O37 : gBB 2 411 3024621260 659596454400 330619907079 = true :=
  gBB_succ (k := 1) (J := 411) (by decide +kernel) (qloop_seg (gBB 1) 2 3024621260 659596454400 330619907079 140 99860 411 S36.down (qloop_seg (gBB 1) 2 3024621260 659596454400 330619907079 108 99752 691 S35.down (qloop_seg (gBB 1) 2 3024621260 659596454400 330619907079 149 99603 907 S34.down T33.down)))

private def E38 : PLift (eloop (gBB 2) 3 409 1237070095426 1608771840 808361631 99 167281 167691 = true) := ⟨by decide +kernel⟩
private def T39 : PLift (qloop (gBB 1) 2 99625 1173 2938408777 678901716480 340320246651 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segQ (gBB 1) 2 2938408777 678901716480 340320246651 145 883 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segQ (gBB 1) 2 2938408777 678901716480 340320246651 105 673 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 1) 2 2938408777 678901716480 340320246651 125 423 = true) := ⟨by decide +kernel⟩
private lemma O43 : gBB 2 423 2938408777 678901716480 340320246651 = true :=
  gBB_succ (k := 1) (J := 423) (by decide +kernel) (qloop_seg (gBB 1) 2 2938408777 678901716480 340320246651 125 99875 423 S42.down (qloop_seg (gBB 1) 2 2938408777 678901716480 340320246651 105 99770 673 S41.down (qloop_seg (gBB 1) 2 2938408777 678901716480 340320246651 145 99625 883 S40.down T39.down)))

private def E44 : PLift (eloop (gBB 2) 3 421 1237070095426 1608771840 808361631 99 177241 177663 = true) := ⟨by decide +kernel⟩
private def T45 : PLift (qloop (gBB 1) 2 99683 1093 2706936751 736817502720 369421265367 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 1) 2 2706936751 736817502720 369421265367 210 673 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segQ (gBB 1) 2 2706936751 736817502720 369421265367 107 459 = true) := ⟨by decide +kernel⟩
private lemma O48 : gBB 2 459 2706936751 736817502720 369421265367 = true :=
  gBB_succ (k := 1) (J := 459) (by decide +kernel) (qloop_seg (gBB 1) 2 2706936751 736817502720 369421265367 107 99893 459 S47.down (qloop_seg (gBB 1) 2 2706936751 736817502720 369421265367 210 99683 673 S46.down T45.down))

private def E49 : PLift (eloop (gBB 2) 3 457 1237070095426 1608771840 808361631 99 208849 209307 = true) := ⟨by decide +kernel⟩
private def T50 : PLift (qloop (gBB 1) 2 99724 1041 2540185000 785080657920 393672114297 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 1) 2 2540185000 785080657920 393672114297 166 709 = true) := ⟨by decide +kernel⟩
private def S52 : PLift (segQ (gBB 1) 2 2540185000 785080657920 393672114297 110 489 = true) := ⟨by decide +kernel⟩
private lemma O53 : gBB 2 489 2540185000 785080657920 393672114297 = true :=
  gBB_succ (k := 1) (J := 489) (by decide +kernel) (qloop_seg (gBB 1) 2 2540185000 785080657920 393672114297 110 99890 489 S52.down (qloop_seg (gBB 1) 2 2540185000 785080657920 393672114297 166 99724 709 S51.down T50.down))

private def E54 : PLift (eloop (gBB 2) 3 487 1237070095426 1608771840 808361631 99 237169 237657 = true) := ⟨by decide +kernel⟩
private def T55 : PLift (qloop (gBB 1) 2 99739 1023 2479098387 804385920000 403372453869 = true) := ⟨by decide +kernel⟩
private def S56 : PLift (segQ (gBB 1) 2 2479098387 804385920000 403372453869 142 739 = true) := ⟨by decide +kernel⟩
private def S57 : PLift (segQ (gBB 1) 2 2479098387 804385920000 403372453869 119 501 = true) := ⟨by decide +kernel⟩
private lemma O58 : gBB 2 501 2479098387 804385920000 403372453869 = true :=
  gBB_succ (k := 1) (J := 501) (by decide +kernel) (qloop_seg (gBB 1) 2 2479098387 804385920000 403372453869 119 99881 501 S57.down (qloop_seg (gBB 1) 2 2479098387 804385920000 403372453869 142 99739 739 S56.down T55.down))

private def E59 : PLift (eloop (gBB 2) 3 499 1237070095426 1608771840 808361631 99 249001 249501 = true) := ⟨by decide +kernel⟩
private def T60 : PLift (qloop (gBB 1) 2 99766 993 2365334790 842996444160 422773133013 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segQ (gBB 1) 2 2365334790 842996444160 422773133013 85 823 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segQ (gBB 1) 2 2365334790 842996444160 422773133013 149 525 = true) := ⟨by decide +kernel⟩
private lemma O63 : gBB 2 525 2365334790 842996444160 422773133013 = true :=
  gBB_succ (k := 1) (J := 525) (by decide +kernel) (qloop_seg (gBB 1) 2 2365334790 842996444160 422773133013 149 99851 525 S62.down (qloop_seg (gBB 1) 2 2365334790 842996444160 422773133013 85 99766 823 S61.down T60.down))

private def E64 : PLift (eloop (gBB 2) 3 523 1237070095426 1608771840 808361631 99 273529 274053 = true) := ⟨by decide +kernel⟩
private def T65 : PLift (qloop (gBB 2) 3 99697 809 1237070095426 1608771840 808361631 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 50 709 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 39 631 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 9 613 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 18 577 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 15 547 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 11 525 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 11 501 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 5 489 = true) := ⟨by decide +kernel⟩
private def S74 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 14 459 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 17 423 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 5 411 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 5 399 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 14 369 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 14 339 = true) := ⟨by decide +kernel⟩
private def S80 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 2 333 = true) := ⟨by decide +kernel⟩
private def S81 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 8 315 = true) := ⟨by decide +kernel⟩
private def S82 : PLift (segQ (gBB 2) 3 1237070095426 1608771840 808361631 55 203 = true) := ⟨by decide +kernel⟩
private lemma O83 : gBB 3 75 1237070095426 1608771840 808361631 = true :=
  gBB_succ (k := 2) (J := 203) (by decide +kernel) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 55 99945 203 S82.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99944 313 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 313) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 313) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 505154357760 253017190503) O7) E8.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 8 99936 315 S81.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99935 331 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 331) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 331) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 534112250880 267567699861) O13) E14.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 2 99933 333 S80.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99932 337 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 337) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 337) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 543764881920 272417869647) O19) E20.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 14 99918 339 S79.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99917 367 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 367) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 367) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 367) (s := 368) (rec_ok (a := gtest 592028037120 296668718577) O25) E26.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 14 99903 369 S78.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99902 397 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 397) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 397) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 397) (s := 398) (rec_ok (a := gtest 640291192320 320919567507) O31) E32.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 5 99897 399 S77.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99896 409 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 409) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 409) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 409) (s := 410) (rec_ok (a := gtest 659596454400 330619907079) O37) E38.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 5 99891 411 S76.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99890 421 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 421) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 421) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 421) (s := 422) (rec_ok (a := gtest 678901716480 340320246651) O43) E44.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 17 99873 423 S75.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99872 457 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 457) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 457) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 457) (s := 458) (rec_ok (a := gtest 736817502720 369421265367) O48) E49.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 14 99858 459 S74.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99857 487 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 487) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 487) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 487) (s := 488) (rec_ok (a := gtest 785080657920 393672114297) O53) E54.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 5 99852 489 S73.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99851 499 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 499) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 499) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 499) (s := 500) (rec_ok (a := gtest 804385920000 403372453869) O58) E59.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 11 99840 501 S72.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 1 99839 523 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (q := 523) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 523) (cap := 1237070095426) (num := 1608771840) (den := 808361631) (n := 99) (pw := 523) (s := 524) (rec_ok (a := gtest 842996444160 422773133013) O63) E64.down)) (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 11 99828 525 S71.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 15 99813 547 S70.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 18 99795 577 S69.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 9 99786 613 S68.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 39 99747 631 S67.down (qloop_seg (gBB 2) 3 1237070095426 1608771840 808361631 50 99697 709 S66.down T65.down))))))))))))))))))))))))))))

private def H84 : PLift ((gtest 117462084480 59010399063 || gBB 3 75 16946165690 117462084480 59010399063) = true) := ⟨by decide +kernel⟩
private def H85 : PLift ((gtest 8574753907200 4307759131599 || gBB 3 75 232139256 8574753907200 4307759131599) = true) := ⟨by decide +kernel⟩
private def E86 : PLift (eloop (gBB 3) 4 73 90306116966108 21740160 11073447 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T87 : PLift (qloop (gBB 1) 2 99457 1711 4991770325 400018944000 200329729677 = true) := ⟨by decide +kernel⟩
private def S88 : PLift (segQ (gBB 1) 2 4991770325 400018944000 200329729677 84 1543 = true) := ⟨by decide +kernel⟩
private def S89 : PLift (segQ (gBB 1) 2 4991770325 400018944000 200329729677 186 1171 = true) := ⟨by decide +kernel⟩
private def S90 : PLift (segQ (gBB 1) 2 4991770325 400018944000 200329729677 273 625 = true) := ⟨by decide +kernel⟩
private lemma O91 : gBB 2 231 4991770325 400018944000 200329729677 = true :=
  gBB_succ (k := 1) (J := 625) (by decide +kernel) (qloop_seg (gBB 1) 2 4991770325 400018944000 200329729677 273 99727 625 S90.down (qloop_seg (gBB 1) 2 4991770325 400018944000 200329729677 186 99541 1171 S89.down (qloop_seg (gBB 1) 2 4991770325 400018944000 200329729677 84 99457 1543 S88.down T87.down)))

private def H92 : PLift ((gtest 91606077388800 45875508096033 || gBB 2 231 21798123 91606077388800 45875508096033) = true) := ⟨by decide +kernel⟩
private def E93 : PLift (eloop (gBB 2) 3 229 1143115404634 1739212800 874802313 98 12008989 12061660 = true) := ⟨by decide +kernel⟩
private def T94 : PLift (qloop (gBB 1) 2 99561 1319 4218138024 473065881600 237071426823 = true) := ⟨by decide +kernel⟩
private def S95 : PLift (segQ (gBB 1) 2 4218138024 473065881600 237071426823 200 919 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 1) 2 4218138024 473065881600 237071426823 90 739 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 1) 2 4218138024 473065881600 237071426823 149 441 = true) := ⟨by decide +kernel⟩
private lemma O98 : gBB 2 273 4218138024 473065881600 237071426823 = true :=
  gBB_succ (k := 1) (J := 441) (by decide +kernel) (qloop_seg (gBB 1) 2 4218138024 473065881600 237071426823 149 99851 441 S97.down (qloop_seg (gBB 1) 2 4218138024 473065881600 237071426823 90 99761 739 S96.down (qloop_seg (gBB 1) 2 4218138024 473065881600 237071426823 200 99561 919 S95.down T94.down)))

private def E99 : PLift (eloop (gBB 2) 3 271 1143115404634 1739212800 874802313 99 73441 73713 = true) := ⟨by decide +kernel⟩
private def T100 : PLift (qloop (gBB 1) 2 99575 1275 4126770413 483501158400 242320240701 = true) := ⟨by decide +kernel⟩
private def S101 : PLift (segQ (gBB 1) 2 4126770413 483501158400 242320240701 196 883 = true) := ⟨by decide +kernel⟩
private def S102 : PLift (segQ (gBB 1) 2 4126770413 483501158400 242320240701 87 709 = true) := ⟨by decide +kernel⟩
private def S103 : PLift (segQ (gBB 1) 2 4126770413 483501158400 242320240701 142 425 = true) := ⟨by decide +kernel⟩
private lemma O104 : gBB 2 279 4126770413 483501158400 242320240701 = true :=
  gBB_succ (k := 1) (J := 425) (by decide +kernel) (qloop_seg (gBB 1) 2 4126770413 483501158400 242320240701 142 99858 425 S103.down (qloop_seg (gBB 1) 2 4126770413 483501158400 242320240701 87 99771 709 S102.down (qloop_seg (gBB 1) 2 4126770413 483501158400 242320240701 196 99575 883 S101.down T100.down)))

private def E105 : PLift (eloop (gBB 2) 3 277 1143115404634 1739212800 874802313 99 76729 77007 = true) := ⟨by decide +kernel⟩
private def T106 : PLift (qloop (gBB 1) 2 99589 1235 4039277048 493936435200 247569054579 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 1) 2 4039277048 493936435200 247569054579 176 883 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 1) 2 4039277048 493936435200 247569054579 96 691 = true) := ⟨by decide +kernel⟩
private def S109 : PLift (segQ (gBB 1) 2 4039277048 493936435200 247569054579 139 413 = true) := ⟨by decide +kernel⟩
private lemma O110 : gBB 2 285 4039277048 493936435200 247569054579 = true :=
  gBB_succ (k := 1) (J := 413) (by decide +kernel) (qloop_seg (gBB 1) 2 4039277048 493936435200 247569054579 139 99861 413 S109.down (qloop_seg (gBB 1) 2 4039277048 493936435200 247569054579 96 99765 691 S108.down (qloop_seg (gBB 1) 2 4039277048 493936435200 247569054579 176 99589 883 S107.down T106.down)))

private def E111 : PLift (eloop (gBB 2) 3 283 1143115404634 1739212800 874802313 99 80089 80373 = true) := ⟨by decide +kernel⟩
private def T112 : PLift (qloop (gBB 1) 2 99639 1083 3652125893 546112819200 273813123969 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 1) 2 3652125893 546112819200 273813123969 82 919 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 1) 2 3652125893 546112819200 273813123969 150 619 = true) := ⟨by decide +kernel⟩
private def S115 : PLift (segQ (gBB 1) 2 3652125893 546112819200 273813123969 129 361 = true) := ⟨by decide +kernel⟩
private lemma O116 : gBB 2 315 3652125893 546112819200 273813123969 = true :=
  gBB_succ (k := 1) (J := 361) (by decide +kernel) (qloop_seg (gBB 1) 2 3652125893 546112819200 273813123969 129 99871 361 S115.down (qloop_seg (gBB 1) 2 3652125893 546112819200 273813123969 150 99721 619 S114.down (qloop_seg (gBB 1) 2 3652125893 546112819200 273813123969 82 99639 919 S113.down T112.down)))

private def E117 : PLift (eloop (gBB 2) 3 313 1143115404634 1739212800 874802313 99 97969 98283 = true) := ⟨by decide +kernel⟩
private def T118 : PLift (qloop (gBB 1) 2 99661 1019 3453520859 577418649600 289559565603 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 1) 2 3453520859 577418649600 289559565603 221 577 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 1) 2 3453520859 577418649600 289559565603 118 341 = true) := ⟨by decide +kernel⟩
private lemma O121 : gBB 2 333 3453520859 577418649600 289559565603 = true :=
  gBB_succ (k := 1) (J := 341) (by decide +kernel) (qloop_seg (gBB 1) 2 3453520859 577418649600 289559565603 118 99882 341 S120.down (qloop_seg (gBB 1) 2 3453520859 577418649600 289559565603 221 99661 577 S119.down T118.down))

private def E122 : PLift (eloop (gBB 2) 3 331 1143115404634 1739212800 874802313 99 109561 109893 = true) := ⟨by decide +kernel⟩
private def T123 : PLift (qloop (gBB 1) 2 99669 1001 3392033841 587853926400 294808379481 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 1) 2 3392033841 587853926400 294808379481 212 577 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 1) 2 3392033841 587853926400 294808379481 119 339 = true) := ⟨by decide +kernel⟩
private lemma O126 : gBB 2 339 3392033841 587853926400 294808379481 = true :=
  gBB_succ (k := 1) (J := 339) (by decide +kernel) (qloop_seg (gBB 1) 2 3392033841 587853926400 294808379481 119 99881 339 S125.down (qloop_seg (gBB 1) 2 3392033841 587853926400 294808379481 212 99669 577 S124.down T123.down))

private def E127 : PLift (eloop (gBB 2) 3 337 1143115404634 1739212800 874802313 99 113569 113907 = true) := ⟨by decide +kernel⟩
private def T128 : PLift (qloop (gBB 1) 2 99721 927 3114755870 640030310400 321052448871 = true) := ⟨by decide +kernel⟩
private def S129 : PLift (segQ (gBB 1) 2 3114755870 640030310400 321052448871 157 613 = true) := ⟨by decide +kernel⟩
private def S130 : PLift (segQ (gBB 1) 2 3114755870 640030310400 321052448871 122 369 = true) := ⟨by decide +kernel⟩
private lemma O131 : gBB 2 369 3114755870 640030310400 321052448871 = true :=
  gBB_succ (k := 1) (J := 369) (by decide +kernel) (qloop_seg (gBB 1) 2 3114755870 640030310400 321052448871 122 99878 369 S130.down (qloop_seg (gBB 1) 2 3114755870 640030310400 321052448871 157 99721 613 S129.down T128.down))

private def E132 : PLift (eloop (gBB 2) 3 367 1143115404634 1739212800 874802313 99 134689 135057 = true) := ⟨by decide +kernel⟩
private def T133 : PLift (qloop (gBB 1) 2 99764 871 2879383890 692206694400 347296518261 = true) := ⟨by decide +kernel⟩
private def S134 : PLift (segQ (gBB 1) 2 2879383890 692206694400 347296518261 66 739 = true) := ⟨by decide +kernel⟩
private def S135 : PLift (segQ (gBB 1) 2 2879383890 692206694400 347296518261 170 399 = true) := ⟨by decide +kernel⟩
private lemma O136 : gBB 2 399 2879383890 692206694400 347296518261 = true :=
  gBB_succ (k := 1) (J := 399) (by decide +kernel) (qloop_seg (gBB 1) 2 2879383890 692206694400 347296518261 170 99830 399 S135.down (qloop_seg (gBB 1) 2 2879383890 692206694400 347296518261 66 99764 739 S134.down T133.down))

private def E137 : PLift (eloop (gBB 2) 3 397 1143115404634 1739212800 874802313 99 157609 158007 = true) := ⟨by decide +kernel⟩
private def T138 : PLift (qloop (gBB 2) 3 99750 669 1143115404634 1739212800 874802313 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 85 499 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 21 457 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 18 421 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 11 399 = true) := ⟨by decide +kernel⟩
private def S143 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 14 369 = true) := ⟨by decide +kernel⟩
private def S144 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 14 339 = true) := ⟨by decide +kernel⟩
private def S145 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 2 333 = true) := ⟨by decide +kernel⟩
private def S146 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 8 315 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 14 285 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 2 279 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 2 273 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 20 231 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 2) 3 1143115404634 1739212800 874802313 30 169 = true) := ⟨by decide +kernel⟩
private lemma O152 : gBB 3 81 1143115404634 1739212800 874802313 = true :=
  gBB_succ (k := 2) (J := 169) (by decide +kernel) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 30 99970 169 S151.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99969 229 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 229) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 229) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 229) (s := 230) (rec_ok (a := gtest 400018944000 200329729677) O91) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 229) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 98) (pw := 52441) (s := 52671) H92.down E93.down))) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 20 99949 231 S150.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99948 271 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 271) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 271) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 271) (s := 272) (rec_ok (a := gtest 473065881600 237071426823) O98) E99.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 2 99946 273 S149.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99945 277 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 277) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 277) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 277) (s := 278) (rec_ok (a := gtest 483501158400 242320240701) O104) E105.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 2 99943 279 S148.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99942 283 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 283) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 283) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 493936435200 247569054579) O110) E111.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 14 99928 285 S147.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99927 313 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 313) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 313) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 546112819200 273813123969) O116) E117.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 8 99919 315 S146.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99918 331 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 331) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 331) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 577418649600 289559565603) O121) E122.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 2 99916 333 S145.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99915 337 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 337) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 337) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 587853926400 294808379481) O126) E127.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 14 99901 339 S144.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99900 367 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 367) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 367) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 367) (s := 368) (rec_ok (a := gtest 640030310400 321052448871) O131) E132.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 14 99886 369 S143.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 1 99885 397 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (q := 397) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 397) (cap := 1143115404634) (num := 1739212800) (den := 874802313) (n := 99) (pw := 397) (s := 398) (rec_ok (a := gtest 692206694400 347296518261) O136) E137.down)) (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 11 99874 399 S142.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 18 99856 421 S141.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 21 99835 457 S140.down (qloop_seg (gBB 2) 3 1143115404634 1739212800 874802313 85 99750 499 S139.down T138.down))))))))))))))))))))))

private def H153 : PLift ((gtest 137419551360 69109382727 || gBB 3 81 14469815248 137419551360 69109382727) = true) := ⟨by decide +kernel⟩
private def H154 : PLift ((gtest 10856166297600 5459641235433 || gBB 3 81 183162218 10856166297600 5459641235433) = true) := ⟨by decide +kernel⟩
private def E155 : PLift (eloop (gBB 3) 4 79 90306116966108 21740160 11073447 97 38950081 39449441 = true) := ⟨by decide +kernel⟩
private def T156 : PLift (qloop (gBB 1) 2 99605 1187 5584448516 357234309120 179068711437 = true) := ⟨by decide +kernel⟩
private def S157 : PLift (segQ (gBB 1) 2 5584448516 357234309120 179068711437 215 757 = true) := ⟨by decide +kernel⟩
private def S158 : PLift (segQ (gBB 1) 2 5584448516 357234309120 179068711437 72 613 = true) := ⟨by decide +kernel⟩
private def S159 : PLift (segQ (gBB 1) 2 5584448516 357234309120 179068711437 108 397 = true) := ⟨by decide +kernel⟩
private lemma O160 : gBB 2 159 5584448516 357234309120 179068711437 = true :=
  gBB_succ (k := 1) (J := 397) (by decide +kernel) (qloop_seg (gBB 1) 2 5584448516 357234309120 179068711437 108 99892 397 S159.down (qloop_seg (gBB 1) 2 5584448516 357234309120 179068711437 72 99820 613 S158.down (qloop_seg (gBB 1) 2 5584448516 357234309120 179068711437 215 99605 757 S157.down T156.down)))

private def H161 : PLift ((gtest 56088047508480 28113787695609 || gBB 2 159 35569735 56088047508480 28113787695609) = true) := ⟨by decide +kernel⟩
private def E162 : PLift (eloop (gBB 2) 3 157 876758417146 2260976640 1140565041 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T163 : PLift (qloop (gBB 1) 2 99638 1087 5378885994 370800168960 185912101683 = true) := ⟨by decide +kernel⟩
private def S164 : PLift (segQ (gBB 1) 2 5378885994 370800168960 185912101683 150 787 = true) := ⟨by decide +kernel⟩
private def S165 : PLift (segQ (gBB 1) 2 5378885994 370800168960 185912101683 105 577 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 1) 2 5378885994 370800168960 185912101683 107 363 = true) := ⟨by decide +kernel⟩
private lemma O167 : gBB 2 165 5378885994 370800168960 185912101683 = true :=
  gBB_succ (k := 1) (J := 363) (by decide +kernel) (qloop_seg (gBB 1) 2 5378885994 370800168960 185912101683 107 99893 363 S166.down (qloop_seg (gBB 1) 2 5378885994 370800168960 185912101683 105 99788 577 S165.down (qloop_seg (gBB 1) 2 5378885994 370800168960 185912101683 150 99638 787 S164.down T163.down)))

private def H168 : PLift ((gtest 60442688517120 30303672574329 || gBB 2 165 32999300 60442688517120 30303672574329) = true) := ⟨by decide +kernel⟩
private def E169 : PLift (eloop (gBB 2) 3 163 876758417146 2260976640 1140565041 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T170 : PLift (qloop (gBB 1) 2 99731 809 4542789726 438629468160 220129052913 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 1) 2 4542789726 438629468160 220129052913 155 499 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 1) 2 4542789726 438629468160 220129052913 114 271 = true) := ⟨by decide +kernel⟩
private lemma O173 : gBB 2 195 4542789726 438629468160 220129052913 = true :=
  gBB_succ (k := 1) (J := 271) (by decide +kernel) (qloop_seg (gBB 1) 2 4542789726 438629468160 220129052913 114 99886 271 S172.down (qloop_seg (gBB 1) 2 4542789726 438629468160 220129052913 155 99731 499 S171.down T170.down))

private def H174 : PLift ((gtest 84657748331520 42484907212209 || gBB 2 195 23537770 84657748331520 42484907212209) = true) := ⟨by decide +kernel⟩
private def E175 : PLift (eloop (gBB 2) 3 193 876758417146 2260976640 1140565041 98 7189057 7226500 = true) := ⟨by decide +kernel⟩
private def T176 : PLift (qloop (gBB 1) 2 99741 777 4405821191 452195328000 226972443159 = true) := ⟨by decide +kernel⟩
private def S177 : PLift (segQ (gBB 1) 2 4405821191 452195328000 226972443159 118 541 = true) := ⟨by decide +kernel⟩
private def S178 : PLift (segQ (gBB 1) 2 4405821191 452195328000 226972443159 141 259 = true) := ⟨by decide +kernel⟩
private lemma O179 : gBB 2 201 4405821191 452195328000 226972443159 = true :=
  gBB_succ (k := 1) (J := 259) (by decide +kernel) (qloop_seg (gBB 1) 2 4405821191 452195328000 226972443159 141 99859 259 S178.down (qloop_seg (gBB 1) 2 4405821191 452195328000 226972443159 118 99741 541 S177.down T176.down))

private def H180 : PLift ((gtest 89989131248640 45167516188641 || gBB 2 201 22139804 89989131248640 45167516188641) = true) := ⟨by decide +kernel⟩
private def E181 : PLift (eloop (gBB 2) 3 199 876758417146 2260976640 1140565041 98 7880599 7920400 = true) := ⟨by decide +kernel⟩
private def T182 : PLift (qloop (gBB 1) 2 99759 723 4155253161 479327047680 240659223651 = true) := ⟨by decide +kernel⟩
private def S183 : PLift (segQ (gBB 1) 2 4155253161 479327047680 240659223651 157 409 = true) := ⟨by decide +kernel⟩
private def S184 : PLift (segQ (gBB 1) 2 4155253161 479327047680 240659223651 84 241 = true) := ⟨by decide +kernel⟩
private lemma O185 : gBB 2 213 4155253161 479327047680 240659223651 = true :=
  gBB_succ (k := 1) (J := 241) (by decide +kernel) (qloop_seg (gBB 1) 2 4155253161 479327047680 240659223651 84 99916 241 S184.down (qloop_seg (gBB 1) 2 4155253161 479327047680 240659223651 157 99759 409 S183.down T182.down))

private def H186 : PLift ((gtest 101140268037120 50779096190361 || gBB 2 213 19693142 101140268037120 50779096190361) = true) := ⟨by decide +kernel⟩
private def E187 : PLift (eloop (gBB 2) 3 211 876758417146 2260976640 1140565041 98 9393931 9438664 = true) := ⟨by decide +kernel⟩
private def T188 : PLift (qloop (gBB 2) 3 99832 449 876758417146 2260976640 1140565041 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 83 283 = true) := ⟨by decide +kernel⟩
private def S190 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 6 271 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 29 213 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 5 201 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 2 195 = true) := ⟨by decide +kernel⟩
private def S194 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 14 165 = true) := ⟨by decide +kernel⟩
private def S195 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 2 159 = true) := ⟨by decide +kernel⟩
private def S196 : PLift (segQ (gBB 2) 3 876758417146 2260976640 1140565041 22 113 = true) := ⟨by decide +kernel⟩
private lemma O197 : gBB 3 105 876758417146 2260976640 1140565041 = true :=
  gBB_succ (k := 2) (J := 113) (by decide +kernel) (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 22 99978 113 S196.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 1 99977 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 357234309120 179068711437) O160) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 98) (pw := 24649) (s := 24807) H161.down E162.down))) (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 2 99975 159 S195.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 1 99974 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 370800168960 185912101683) O167) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 98) (pw := 26569) (s := 26733) H168.down E169.down))) (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 14 99960 165 S194.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 1 99959 193 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (q := 193) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 438629468160 220129052913) O173) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 98) (pw := 37249) (s := 37443) H174.down E175.down))) (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 2 99957 195 S193.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 1 99956 199 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (q := 199) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 199) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 99) (pw := 199) (s := 200) (rec_ok (a := gtest 452195328000 226972443159) O179) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 199) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 98) (pw := 39601) (s := 39801) H180.down E181.down))) (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 5 99951 201 S192.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 1 99950 211 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (q := 211) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 479327047680 240659223651) O185) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 876758417146) (num := 2260976640) (den := 1140565041) (n := 98) (pw := 44521) (s := 44733) H186.down E187.down))) (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 29 99921 213 S191.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 6 99915 271 S190.down (qloop_seg (gBB 2) 3 876758417146 2260976640 1140565041 83 99832 283 S189.down T188.down)))))))))))))

private def H198 : PLift ((gtest 232902334080 117478199223 || gBB 3 105 8512217642 232902334080 117478199223) = true) := ⟨by decide +kernel⟩
private def E199 : PLift (eloop (gBB 3) 4 103 90306116966108 21740160 11073447 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T200 : PLift (qloop (gBB 1) 2 99770 691 4529119663 439672995840 220793459733 = true) := ⟨by decide +kernel⟩
private def S201 : PLift (segQ (gBB 1) 2 4529119663 439672995840 220793459733 75 541 = true) := ⟨by decide +kernel⟩
private def S202 : PLift (segQ (gBB 1) 2 4529119663 439672995840 220793459733 155 231 = true) := ⟨by decide +kernel⟩
private lemma O203 : gBB 2 159 4529119663 439672995840 220793459733 = true :=
  gBB_succ (k := 1) (J := 231) (by decide +kernel) (qloop_seg (gBB 1) 2 4529119663 439672995840 220793459733 155 99845 231 S202.down (qloop_seg (gBB 1) 2 4529119663 439672995840 220793459733 75 99770 541 S201.down T200.down))

private def H204 : PLift ((gtest 69031443087360 34664573178081 || gBB 2 159 28847895 69031443087360 34664573178081) = true) := ⟨by decide +kernel⟩
private def E205 : PLift (eloop (gBB 2) 3 157 711071787134 2782740480 1406327769 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T206 : PLift (qloop (gBB 2) 3 99878 373 711071787134 2782740480 1406327769 = true) := ⟨by decide +kernel⟩
private def S207 : PLift (segQ (gBB 2) 3 711071787134 2782740480 1406327769 45 283 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 2) 3 711071787134 2782740480 1406327769 36 211 = true) := ⟨by decide +kernel⟩
private def S209 : PLift (segQ (gBB 2) 3 711071787134 2782740480 1406327769 6 199 = true) := ⟨by decide +kernel⟩
private def S210 : PLift (segQ (gBB 2) 3 711071787134 2782740480 1406327769 3 193 = true) := ⟨by decide +kernel⟩
private def S211 : PLift (segQ (gBB 2) 3 711071787134 2782740480 1406327769 17 159 = true) := ⟨by decide +kernel⟩
private def S212 : PLift (segQ (gBB 2) 3 711071787134 2782740480 1406327769 14 129 = true) := ⟨by decide +kernel⟩
private lemma O213 : gBB 3 129 711071787134 2782740480 1406327769 = true :=
  gBB_succ (k := 2) (J := 129) (by decide +kernel) (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 14 99986 129 S212.down (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 1 99985 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 711071787134) (num := 2782740480) (den := 1406327769) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 711071787134) (num := 2782740480) (den := 1406327769) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 439672995840 220793459733) O203) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 711071787134) (num := 2782740480) (den := 1406327769) (n := 98) (pw := 24649) (s := 24807) H204.down E205.down))) (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 17 99968 159 S211.down (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 3 99965 193 S210.down (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 6 99959 199 S209.down (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 36 99923 211 S208.down (qloop_seg (gBB 2) 3 711071787134 2782740480 1406327769 45 99878 283 S207.down T206.down)))))))

private def H214 : PLift ((gtest 353429781120 178603626663 || gBB 3 129 5598990449 353429781120 178603626663) = true) := ⟨by decide +kernel⟩
private def E215 : PLift (eloop (gBB 3) 4 127 90306116966108 21740160 11073447 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T216 : PLift (qloop (gBB 2) 3 99916 327 575198197236 3434945280 1738531179 = true) := ⟨by decide +kernel⟩
private def S217 : PLift (segQ (gBB 2) 3 575198197236 3434945280 1738531179 67 193 = true) := ⟨by decide +kernel⟩
private def S218 : PLift (segQ (gBB 2) 3 575198197236 3434945280 1738531179 17 159 = true) := ⟨by decide +kernel⟩
private lemma O219 : gBB 3 159 575198197236 3434945280 1738531179 = true :=
  gBB_succ (k := 2) (J := 159) (by decide +kernel) (qloop_seg (gBB 2) 3 575198197236 3434945280 1738531179 17 99983 159 S218.down (qloop_seg (gBB 2) 3 575198197236 3434945280 1738531179 67 99916 193 S217.down T216.down))

private def H220 : PLift ((gtest 539308149120 272949395103 || gBB 3 159 3663682784 539308149120 272949395103) = true) := ⟨by decide +kernel⟩
private def E221 : PLift (eloop (gBB 3) 4 157 90306116966108 21740160 11073447 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T222 : PLift (qloop (gBB 3) 4 99894 267 90306116966108 21740160 11073447 = true) := ⟨by decide +kernel⟩
private def S223 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 37 193 = true) := ⟨by decide +kernel⟩
private def S224 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 17 159 = true) := ⟨by decide +kernel⟩
private def S225 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 14 129 = true) := ⟨by decide +kernel⟩
private def S226 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 11 105 = true) := ⟨by decide +kernel⟩
private def S227 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 11 81 = true) := ⟨by decide +kernel⟩
private def S228 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 2 75 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 3) 4 90306116966108 21740160 11073447 9 55 = true) := ⟨by decide +kernel⟩
private lemma O230 : gBB 4 31 90306116966108 21740160 11073447 = true :=
  gBB_succ (k := 3) (J := 55) (by decide +kernel) (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 9 99991 55 S229.down (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 1 99990 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 90306116966108) (num := 21740160) (den := 11073447) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 1608771840 808361631) O83) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 98) (pw := 5329) (s := 5403) H84.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 97) (pw := 389017) (s := 394420) H85.down E86.down)))) (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 2 99988 75 S228.down (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 1 99987 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 90306116966108) (num := 21740160) (den := 11073447) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 1739212800 874802313) O152) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 98) (pw := 6241) (s := 6321) H153.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 97) (pw := 493039) (s := 499360) H154.down E155.down)))) (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 11 99976 81 S227.down (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 1 99975 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 90306116966108) (num := 21740160) (den := 11073447) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 2260976640 1140565041) O197) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 98) (pw := 10609) (s := 10713) H198.down E199.down))) (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 11 99964 105 S226.down (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 1 99963 127 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 90306116966108) (num := 21740160) (den := 11073447) (q := 127) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 2782740480 1406327769) O213) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 127) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 98) (pw := 16129) (s := 16257) H214.down E215.down))) (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 14 99949 129 S225.down (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 1 99948 157 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 90306116966108) (num := 21740160) (den := 11073447) (q := 157) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 157) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 3434945280 1738531179) O219) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 157) (cap := 90306116966108) (num := 21740160) (den := 11073447) (n := 98) (pw := 24649) (s := 24807) H220.down E221.down))) (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 17 99931 159 S224.down (qloop_seg (gBB 3) 4 90306116966108 21740160 11073447 37 99894 193 S223.down T222.down))))))))))))

private def C231 : PLift (caseOK 2 1 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C232 : PLift (caseOK 2 1 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C233 : PLift (caseOK 2 1 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C234 : PLift (caseOK 2 1 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C235 : PLift (caseOK 2 1 1 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH236 : qsR 2 1 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 1 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C3.down
    · exact (caseOK_of (q := 29) (e := 2) O230)
    · exact C231.down
    · exact C232.down
    · exact C233.down
    · exact C234.down
    · exact C235.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 1 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS237 : PLift (qsR 2 1 1 1 31 39 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 2 1 1 1 = true) := ⟨box_of (qs_cutA 44 (qs_split 21 4 40 QS2.down (qs_split 29 1 39 QH236 QS237.down)) (by decide +kernel))⟩

private def X1 : PLift (boxOK 2 1 1 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X2 : PLift (boxOK 2 1 1 3 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 2 1 1 4 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 2 1 1 5 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 2 1 1 6 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 2 1 1 7 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 2 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 2 1 2 2 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 2 1 2 3 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 2 1 2 4 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 2 1 2 5 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 2 1 2 6 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 2 1 3 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 2 1 3 2 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 2 1 3 3 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 2 1 3 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 2 1 3 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 2 1 4 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 2 1 4 2 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 2 1 4 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 2 1 4 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 2 1 4 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 2 1 5 1 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 2 1 5 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 2 1 5 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 2 1 5 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 2 1 6 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 2 1 6 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 2 1 6 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 2 1 7 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 2 1 7 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 2 1 8 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 2 1 9 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 2 2 1 1 = true) := ⟨box_of (qs_cutA 71 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 2 2 1 2 = true) := ⟨box_of (qs_cutA 78 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 2 2 1 3 = true) := ⟨box_of (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 2 2 1 4 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 2 2 1 5 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 2 2 1 6 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 2 2 2 1 = true) := ⟨box_of (qs_cutA 94 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 2 2 2 2 = true) := ⟨box_of (qs_cut 84 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 2 2 2 3 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 2 2 2 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 2 2 2 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 2 2 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 2 2 3 1 = true) := ⟨box_of (qs_cut 93 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 2 2 3 2 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 2 2 3 3 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 2 2 3 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 2 2 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 2 2 4 1 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 2 2 4 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 2 2 4 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 2 2 4 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 2 2 5 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 2 2 5 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 2 2 5 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 2 2 6 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 2 2 6 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 2 2 7 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 2 2 7 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 2 2 8 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 2 3 1 1 = true) := ⟨box_of (qs_cutA 78 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 2 3 1 2 = true) := ⟨box_of (qs_cutA 85 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 2 3 1 3 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 2 3 1 4 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 2 3 1 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 2 3 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 2 3 2 1 = true) := ⟨box_of (qs_cut 102 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 2 3 2 2 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 2 3 2 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 2 3 2 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 2 3 2 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 2 3 3 1 = true) := ⟨box_of (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 2 3 3 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 2 3 3 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 2 3 3 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 2 3 4 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 2 3 4 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 2 3 4 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 2 3 5 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 2 3 5 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 2 3 5 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 2 3 6 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 2 3 6 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 2 3 7 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 2 4 1 1 = true) := ⟨box_of (qs_cutA 79 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 2 4 1 2 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 2 4 1 3 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 2 4 1 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 2 4 1 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 2 4 2 1 = true) := ⟨box_of (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 2 4 2 2 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 2 4 2 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 2 4 2 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 2 4 3 1 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 2 4 3 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 2 4 3 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 2 4 4 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 2 4 4 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 2 4 4 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 2 4 5 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 2 4 5 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 2 4 6 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 2 5 1 1 = true) := ⟨box_of (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 2 5 1 2 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 2 5 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 2 5 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 2 5 2 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 2 5 2 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 2 5 2 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 2 5 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 2 5 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 2 5 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 2 5 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 2 5 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 2 5 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 2 5 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 2 6 1 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 2 6 1 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 2 6 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 2 6 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 2 6 2 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 2 6 2 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 2 6 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 2 6 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 2 6 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 2 6 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 2 6 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 2 7 1 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 2 7 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 2 7 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 2 7 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 2 7 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 2 7 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 2 7 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 2 8 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 2 8 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 2 8 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 2 8 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 2 8 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 2 9 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 2 9 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 2 9 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 2 10 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def QS239 : PLift (qsR 3 1 1 1 21 19 = true) := ⟨by decide +kernel⟩
private def QS240 : PLift (qsR 3 1 1 1 59 6 = true) := ⟨by decide +kernel⟩
private def C241 : PLift (caseOK 3 1 1 1 71 1 = true) := ⟨by decide +kernel⟩
private def T242 : PLift (qloop (gBB 3) 4 99863 347 5021982699761 392678400 199124541 = true) := ⟨by decide +kernel⟩
private def S243 : PLift (segQ (gBB 3) 4 5021982699761 392678400 199124541 68 211 = true) := ⟨by decide +kernel⟩
private def S244 : PLift (segQ (gBB 3) 4 5021982699761 392678400 199124541 9 193 = true) := ⟨by decide +kernel⟩
private def S245 : PLift (segQ (gBB 3) 4 5021982699761 392678400 199124541 60 73 = true) := ⟨by decide +kernel⟩
private lemma O246 : gBB 4 73 5021982699761 392678400 199124541 = true :=
  gBB_succ (k := 3) (J := 73) (by decide +kernel) (qloop_seg (gBB 3) 4 5021982699761 392678400 199124541 60 99940 73 S245.down (qloop_seg (gBB 3) 4 5021982699761 392678400 199124541 9 99931 193 S244.down (qloop_seg (gBB 3) 4 5021982699761 392678400 199124541 68 99863 211 S243.down T242.down)))

private def C247 : PLift (caseOK 3 1 1 1 71 3 = true) := ⟨by decide +kernel⟩
private def C248 : PLift (caseOK 3 1 1 1 71 4 = true) := ⟨by decide +kernel⟩
private def C249 : PLift (caseOK 3 1 1 1 71 5 = true) := ⟨by decide +kernel⟩
private def C250 : PLift (caseOK 3 1 1 1 71 6 = true) := ⟨by decide +kernel⟩
private def C251 : PLift (caseOK 3 1 1 1 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH252 : qsR 3 1 1 1 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 1 1 1 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C241.down
    · exact (caseOK_of (q := 71) (e := 2) O246)
    · exact C247.down
    · exact C248.down
    · exact C249.down
    · exact C250.down
    · exact C251.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 3 1 1 1 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS253 : PLift (qsR 3 1 1 1 73 8 = true) := ⟨by decide +kernel⟩
private def C254 : PLift (caseOK 3 1 1 1 89 1 = true) := ⟨by decide +kernel⟩
private def T255 : PLift (qloop (gBB 2) 3 99899 367 19607593381 100900147200 51000649623 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 2) 3 19607593381 100900147200 51000649623 42 283 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 2) 3 19607593381 100900147200 51000649623 59 165 = true) := ⟨by decide +kernel⟩
private lemma O258 : gBB 3 165 19607593381 100900147200 51000649623 = true :=
  gBB_succ (k := 2) (J := 165) (by decide +kernel) (qloop_seg (gBB 2) 3 19607593381 100900147200 51000649623 59 99941 165 S257.down (qloop_seg (gBB 2) 3 19607593381 100900147200 51000649623 42 99899 283 S256.down T255.down))

private def E259 : PLift (eloop (gBB 3) 4 163 3196037721184 615244800 312887421 99 26569 26733 = true) := ⟨by decide +kernel⟩
private def T260 : PLift (qloop (gBB 3) 4 99899 293 3196037721184 615244800 312887421 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 3) 4 3196037721184 615244800 312887421 47 199 = true) := ⟨by decide +kernel⟩
private def S262 : PLift (segQ (gBB 3) 4 3196037721184 615244800 312887421 17 165 = true) := ⟨by decide +kernel⟩
private def S263 : PLift (segQ (gBB 3) 4 3196037721184 615244800 312887421 3 157 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 3) 4 3196037721184 615244800 312887421 33 91 = true) := ⟨by decide +kernel⟩
private lemma O265 : gBB 4 91 3196037721184 615244800 312887421 = true :=
  gBB_succ (k := 3) (J := 91) (by decide +kernel) (qloop_seg (gBB 3) 4 3196037721184 615244800 312887421 33 99967 91 S264.down (qloop_seg (gBB 3) 4 3196037721184 615244800 312887421 3 99964 157 S263.down (qloop_seg (gBB 3) 4 3196037721184 615244800 312887421 1 99963 163 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3196037721184) (num := 615244800) (den := 312887421) (q := 163) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 163) (cap := 3196037721184) (num := 615244800) (den := 312887421) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 100900147200 51000649623) O258) E259.down)) (qloop_seg (gBB 3) 4 3196037721184 615244800 312887421 17 99946 165 S262.down (qloop_seg (gBB 3) 4 3196037721184 615244800 312887421 47 99899 199 S261.down T260.down)))))

private def C266 : PLift (caseOK 3 1 1 1 89 3 = true) := ⟨by decide +kernel⟩
private def C267 : PLift (caseOK 3 1 1 1 89 4 = true) := ⟨by decide +kernel⟩
private def C268 : PLift (caseOK 3 1 1 1 89 5 = true) := ⟨by decide +kernel⟩
private def C269 : PLift (caseOK 3 1 1 1 89 6 = true) := ⟨by decide +kernel⟩
private def C270 : PLift (caseOK 3 1 1 1 89 7 = true) := ⟨by decide +kernel⟩
private lemma QH271 : qsR 3 1 1 1 89 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 1 1 1 89 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C254.down
    · exact (caseOK_of (q := 89) (e := 2) O265)
    · exact C266.down
    · exact C267.down
    · exact C268.down
    · exact C269.down
    · exact C270.down
  show (smallDiv 89 || (List.range' 1 7).all (fun e => caseOK 3 1 1 1 89 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS272 : PLift (qsR 3 1 1 1 91 59 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 94 (qs_split 21 19 75 QS239.down (qs_split 59 6 69 QS240.down (qs_split 71 1 68 QH252 (qs_split 73 8 60 QS253.down (qs_split 89 1 59 QH271 QS272.down))))) (by decide +kernel))⟩

private def X147 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 105 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 3 1 1 5 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 3 1 1 6 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 3 1 1 7 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 133 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cut 99 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 3 1 2 4 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 3 1 2 5 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 3 1 2 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 3 1 3 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 3 1 3 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cut 69 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 3 1 4 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 3 1 4 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 3 1 5 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 3 1 5 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 3 1 6 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 3 1 6 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 3 1 6 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 3 1 7 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 3 1 7 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 3 1 8 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cut 183 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cut 107 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 3 2 1 5 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 3 2 1 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cut 119 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 3 2 2 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 3 2 2 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 3 2 5 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 3 2 6 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 3 2 7 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cut 129 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 3 3 1 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 3 3 1 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 3 4 1 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 3 4 1 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 3 4 1 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 3 5 1 2 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 3 5 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 3 5 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 3 5 2 1 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 3 6 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 3 6 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 3 6 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 3 6 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 3 7 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 3 7 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 3 7 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 3 7 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 3 8 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 3 8 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 3 8 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 3 9 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 3 9 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 3 10 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 138 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cut 126 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 4 1 1 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 4 1 1 6 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cut 139 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 4 1 2 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 4 1 2 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 4 1 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 4 1 3 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 4 1 3 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 4 1 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 4 1 4 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 4 1 4 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 4 1 4 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 4 1 5 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 4 1 5 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 4 1 5 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 4 1 6 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 4 1 6 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 4 1 7 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 4 1 8 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cut 151 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 162 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 5 1 1 4 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 5 1 1 5 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 5 1 1 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 5 1 2 3 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 5 1 2 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 5 1 2 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 5 1 3 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 5 1 3 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 5 1 3 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 5 1 4 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 5 1 4 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 5 1 4 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 5 1 4 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 5 1 5 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 5 1 5 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 5 1 5 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 5 1 6 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 5 1 6 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 5 1 7 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def QS274 : PLift (qsR 6 1 1 1 21 86 = true) := ⟨by decide +kernel⟩
private def QS275 : PLift (qsR 6 1 1 1 193 39 = true) := ⟨by decide +kernel⟩
private def QS276 : PLift (qsR 6 1 1 1 271 19 = true) := ⟨by decide +kernel⟩
private def X278 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cut 144 (qs_split 21 86 58 QS274.down (qs_split 193 39 19 QS275.down QS276.down)) (by decide +kernel))⟩

private def X279 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 6 1 1 4 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 6 1 1 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 6 1 1 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 6 1 2 3 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 6 1 2 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 6 1 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 6 1 3 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 6 1 3 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 6 1 3 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 6 1 4 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 6 1 4 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 6 1 4 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 6 1 5 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 6 1 5 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 6 1 6 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 6 1 6 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 6 1 7 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cut 118 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 7 1 1 3 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 7 1 1 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 7 1 1 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 7 1 2 2 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 7 1 2 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 7 1 2 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 7 1 3 1 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 7 1 3 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 7 1 3 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 7 1 3 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 7 1 4 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 7 1 4 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 7 1 4 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 7 1 5 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 7 1 5 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 7 1 6 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cut 96 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 8 1 1 3 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 8 1 1 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 8 1 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 8 1 2 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 8 1 2 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 8 1 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 8 1 3 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 8 1 3 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 8 1 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 8 1 4 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 8 1 4 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 8 1 5 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 8 1 5 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 8 1 6 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 9 1 1 2 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 9 1 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 9 1 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 9 1 2 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 9 1 2 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 9 1 2 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 9 1 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 9 1 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 9 1 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 9 1 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 9 1 4 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 9 1 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 9 1 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 10 1 1 1 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 10 1 1 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 10 1 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 10 1 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 10 1 2 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 10 1 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 10 1 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 10 1 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 10 1 3 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 10 1 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 10 1 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 10 1 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 11 1 1 1 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 11 1 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 11 1 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 11 1 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 11 1 2 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 11 1 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 11 1 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 11 1 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 11 1 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 11 1 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 12 1 1 1 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 12 1 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 12 1 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 12 1 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 12 1 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 12 1 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 12 1 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 12 1 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 12 1 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 13 1 1 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 13 1 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 13 1 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 13 1 2 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 13 1 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 13 1 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 13 1 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 14 1 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 14 1 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 14 1 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 14 1 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 14 1 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 14 1 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 15 1 1 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 15 1 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 15 1 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 15 1 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 16 1 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 16 1 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 16 1 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 17 1 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 17 1 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 18 1 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 19 1 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3] => boxOK b0 b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3] => decide (PF b0 b1 b2 b3 * 293096475 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 1, 3], [2, 1, 1, 4], [2, 1, 1, 5], [2, 1, 1, 6], [2, 1, 1, 7], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 2, 3], [2, 1, 2, 4], [2, 1, 2, 5], [2, 1, 2, 6], [2, 1, 3, 1], [2, 1, 3, 2], [2, 1, 3, 3], [2, 1, 3, 4], [2, 1, 3, 5], [2, 1, 4, 1], [2, 1, 4, 2], [2, 1, 4, 3], [2, 1, 4, 4], [2, 1, 4, 5], [2, 1, 5, 1], [2, 1, 5, 2], [2, 1, 5, 3], [2, 1, 5, 4], [2, 1, 6, 1], [2, 1, 6, 2], [2, 1, 6, 3], [2, 1, 7, 1], [2, 1, 7, 2], [2, 1, 8, 1], [2, 1, 9, 1], [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 1, 3], [2, 2, 1, 4], [2, 2, 1, 5], [2, 2, 1, 6]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[2, 2, 2, 1], [2, 2, 2, 2], [2, 2, 2, 3], [2, 2, 2, 4], [2, 2, 2, 5], [2, 2, 2, 6], [2, 2, 3, 1], [2, 2, 3, 2], [2, 2, 3, 3], [2, 2, 3, 4], [2, 2, 3, 5], [2, 2, 4, 1], [2, 2, 4, 2], [2, 2, 4, 3], [2, 2, 4, 4], [2, 2, 5, 1], [2, 2, 5, 2], [2, 2, 5, 3], [2, 2, 6, 1], [2, 2, 6, 2], [2, 2, 7, 1], [2, 2, 7, 2], [2, 2, 8, 1], [2, 3, 1, 1], [2, 3, 1, 2], [2, 3, 1, 3], [2, 3, 1, 4], [2, 3, 1, 5], [2, 3, 1, 6], [2, 3, 2, 1], [2, 3, 2, 2], [2, 3, 2, 3], [2, 3, 2, 4], [2, 3, 2, 5], [2, 3, 3, 1], [2, 3, 3, 2], [2, 3, 3, 3], [2, 3, 3, 4], [2, 3, 4, 1], [2, 3, 4, 2]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[2, 3, 4, 3], [2, 3, 5, 1], [2, 3, 5, 2], [2, 3, 5, 3], [2, 3, 6, 1], [2, 3, 6, 2], [2, 3, 7, 1], [2, 4, 1, 1], [2, 4, 1, 2], [2, 4, 1, 3], [2, 4, 1, 4], [2, 4, 1, 5], [2, 4, 2, 1], [2, 4, 2, 2], [2, 4, 2, 3], [2, 4, 2, 4], [2, 4, 3, 1], [2, 4, 3, 2], [2, 4, 3, 3], [2, 4, 4, 1], [2, 4, 4, 2], [2, 4, 4, 3], [2, 4, 5, 1], [2, 4, 5, 2], [2, 4, 6, 1], [2, 5, 1, 1], [2, 5, 1, 2], [2, 5, 1, 3], [2, 5, 1, 4], [2, 5, 2, 1], [2, 5, 2, 2], [2, 5, 2, 3], [2, 5, 2, 4], [2, 5, 3, 1], [2, 5, 3, 2], [2, 5, 3, 3], [2, 5, 4, 1], [2, 5, 4, 2], [2, 5, 5, 1], [2, 6, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 6, 1, 2], [2, 6, 1, 3], [2, 6, 1, 4], [2, 6, 2, 1], [2, 6, 2, 2], [2, 6, 2, 3], [2, 6, 3, 1], [2, 6, 3, 2], [2, 6, 4, 1], [2, 6, 5, 1], [2, 7, 1, 1], [2, 7, 1, 2], [2, 7, 1, 3], [2, 7, 2, 1], [2, 7, 2, 2], [2, 7, 3, 1], [2, 7, 4, 1], [2, 8, 1, 1], [2, 8, 1, 2], [2, 8, 2, 1], [2, 8, 2, 2], [2, 8, 3, 1], [2, 9, 1, 1], [2, 9, 1, 2], [2, 9, 2, 1], [2, 10, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 9).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [2, b1, b2, b3])))

private def cover2 : PLift ((allB2).filter liveP = liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3)))) := ⟨by decide +kernel⟩

private lemma boxv2 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b1 b2 b3 < 2 * PF 2 b1 b2 b3) (hs : PF 2 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 2 b1 b2 b3 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 2 11 1 1 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 11 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 1 10 1 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 10 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 1 1 8 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 8 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [2, b1, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [2, b1, b2, b3] ∈ liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3))) := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [2, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC1 [2, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [2, b1, b2, b3] h
  exact LC3 [2, b1, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 1, 7], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 2, 6], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 3, 5], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 4, 4], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 5, 3], [3, 1, 6, 1], [3, 1, 6, 2], [3, 1, 6, 3], [3, 1, 7, 1], [3, 1, 7, 2], [3, 1, 8, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 1, 6], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL5 : List (List ℕ) :=
  [[3, 2, 2, 4], [3, 2, 2, 5], [3, 2, 3, 1], [3, 2, 4, 1], [3, 2, 5, 1], [3, 2, 6, 1], [3, 2, 7, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 2, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 1, 5], [3, 4, 2, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 1, 4], [3, 5, 2, 1], [3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 2, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 1, 3], [3, 7, 2, 1], [3, 8, 1, 1], [3, 8, 1, 2], [3, 8, 2, 1], [3, 9, 1, 1], [3, 9, 2, 1], [3, 10, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [3, b1, b2, b3])))

private def cover3 : PLift ((allB3).filter liveP = liveL4 ++ (liveL5)) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b1 b2 b3 < 2 * PF 3 b1 b2 b3) (hs : PF 3 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 3 b1 b2 b3 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 3 11 1 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 11 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 9 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 1 8 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 8 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [3, b1, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b1, b2, b3] ∈ liveL4 ++ (liveL5) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC4 [3, b1, b2, b3] h
  exact LC5 [3, b1, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 1, 6], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 2, 6], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 3, 5], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 4, 4], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 5, 3], [4, 1, 6, 1], [4, 1, 6, 2], [4, 1, 7, 1], [4, 1, 8, 1], [4, 2, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 8).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [4, b1, b2, b3])))

private def cover4 : PLift ((allB4).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b1 b2 b3 < 2 * PF 4 b1 b2 b3) (hs : PF 4 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 4 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 10 1 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 10 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 1 9 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 9 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 1 7 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 7 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [4, b1, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b1, b2, b3] ∈ liveL6 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [4, b1, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 1, 6], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 2, 5], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 3, 4], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 4, 3], [5, 1, 4, 4], [5, 1, 5, 1], [5, 1, 5, 2], [5, 1, 5, 3], [5, 1, 6, 1], [5, 1, 6, 2], [5, 1, 7, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [5, b1, b2, b3])))

private def cover5 : PLift ((allB5).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b1 b2 b3 < 2 * PF 5 b1 b2 b3) (hs : PF 5 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 5 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 5 10 1 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 10 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 1 8 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 8 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 1 7 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 7 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [5, b1, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b1, b2, b3] ∈ liveL7 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [5, b1, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 1, 6], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 2, 5], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 3, 4], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 4, 3], [6, 1, 5, 1], [6, 1, 5, 2], [6, 1, 6, 1], [6, 1, 6, 2], [6, 1, 7, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [6, b1, b2, b3])))

private def cover6 : PLift ((allB6).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b1 b2 b3 < 2 * PF 6 b1 b2 b3) (hs : PF 6 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 6 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 6 9 1 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 9 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 1 8 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 8 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 1 7 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 7 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [6, b1, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b1, b2, b3] ∈ liveL8 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [6, b1, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 1, 5], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 3, 4], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 4, 3], [7, 1, 5, 1], [7, 1, 5, 2], [7, 1, 6, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [7, b1, b2, b3])))

private def cover7 : PLift ((allB7).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b1 b2 b3 < 2 * PF 7 b1 b2 b3) (hs : PF 7 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 7 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 7 9 1 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 9 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 7 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 7 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 1 6 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 6 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [7, b1, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b1, b2, b3] ∈ liveL9 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [7, b1, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 1, 5], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 2, 4], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 3, 3], [8, 1, 4, 1], [8, 1, 4, 2], [8, 1, 5, 1], [8, 1, 5, 2], [8, 1, 6, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [8, b1, b2, b3])))

private def cover8 : PLift ((allB8).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b1 b2 b3 < 2 * PF 8 b1 b2 b3) (hs : PF 8 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 8 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 8 1 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 8 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 1 7 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 7 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 1 1 6 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 6 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [8, b1, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b1, b2, b3] ∈ liveL10 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [8, b1, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 2, 4], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 3, 3], [9, 1, 4, 1], [9, 1, 4, 2], [9, 1, 5, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b1, b2, b3])))

private def cover9 : PLift ((allB9).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b1 b2 b3 < 2 * PF 9 b1 b2 b3) (hs : PF 9 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 9 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 8 1 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 8 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 1 6 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 6 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 1 5 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 5 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [9, b1, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b1, b2, b3] ∈ liveL11 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [9, b1, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 1, 4], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 2, 3], [10, 1, 3, 1], [10, 1, 3, 2], [10, 1, 4, 1], [10, 1, 4, 2], [10, 1, 5, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [10, b1, b2, b3])))

private def cover10 : PLift ((allB10).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b1 b2 b3 < 2 * PF 10 b1 b2 b3) (hs : PF 10 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 10 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 7 1 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 7 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 1 6 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 6 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 1 1 5 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 5 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [10, b1, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b1, b2, b3] ∈ liveL12 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [10, b1, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 1, 4], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 2, 3], [11, 1, 3, 1], [11, 1, 3, 2], [11, 1, 4, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [11, b1, b2, b3])))

private def cover11 : PLift ((allB11).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b1 b2 b3 < 2 * PF 11 b1 b2 b3) (hs : PF 11 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 11 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 6 1 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 6 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 1 5 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 5 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 1 1 5 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 5 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [11, b1, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b1, b2, b3] ∈ liveL13 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [11, b1, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 1, 3], [12, 1, 2, 1], [12, 1, 2, 2], [12, 1, 2, 3], [12, 1, 3, 1], [12, 1, 3, 2], [12, 1, 4, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, List.forall_mem_cons.mpr ⟨X381.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [12, b1, b2, b3])))

private def cover12 : PLift ((allB12).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b1 b2 b3 < 2 * PF 12 b1 b2 b3) (hs : PF 12 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 12 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 6 1 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 6 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 1 5 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 5 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 1 4 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 4 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [12, b1, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b1, b2, b3] ∈ liveL14 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [12, b1, b2, b3] hlv

private def liveL15 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 1, 3], [13, 1, 2, 1], [13, 1, 2, 2], [13, 1, 3, 1], [13, 1, 4, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [13, b1, b2, b3])))

private def cover13 : PLift ((allB13).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b1 b2 b3 < 2 * PF 13 b1 b2 b3) (hs : PF 13 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 13 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 5 1 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 5 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 1 5 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 5 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 1 1 4 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 4 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [13, b1, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b1, b2, b3] ∈ liveL15 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [13, b1, b2, b3] hlv

private def liveL16 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 1, 3], [14, 1, 2, 1], [14, 1, 2, 2], [14, 1, 3, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [14, b1, b2, b3])))

private def cover14 : PLift ((allB14).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b1 b2 b3 < 2 * PF 14 b1 b2 b3) (hs : PF 14 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 14 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 5 1 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 5 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 1 4 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 4 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 1 1 4 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 4 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [14, b1, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b1, b2, b3] ∈ liveL16 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [14, b1, b2, b3] hlv

private def liveL17 : List (List ℕ) :=
  [[15, 1, 1, 1], [15, 1, 1, 2], [15, 1, 2, 1], [15, 1, 3, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [15, b1, b2, b3])))

private def cover15 : PLift ((allB15).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b1 b2 b3 < 2 * PF 15 b1 b2 b3) (hs : PF 15 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 15 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 4 1 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 4 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 1 4 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 4 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 1 3 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 3 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [15, b1, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b1, b2, b3] ∈ liveL17 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [15, b1, b2, b3] hlv

private def liveL18 : List (List ℕ) :=
  [[16, 1, 1, 1], [16, 1, 1, 2], [16, 1, 2, 1]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, fun _ h => nomatch h⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [16, b1, b2, b3])))

private def cover16 : PLift ((allB16).filter liveP = liveL18) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b1 b2 b3 < 2 * PF 16 b1 b2 b3) (hs : PF 16 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 16 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 4 1 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 4 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 1 3 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 3 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 1 1 3 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 3 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [16, b1, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b1, b2, b3] ∈ liveL18 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC18 [16, b1, b2, b3] hlv

private def liveL19 : List (List ℕ) :=
  [[17, 1, 1, 1], [17, 1, 2, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, fun _ h => nomatch h⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [17, b1, b2, b3])))

private def cover17 : PLift ((allB17).filter liveP = liveL19) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 17 b1 b2 b3 < 2 * PF 17 b1 b2 b3) (hs : PF 17 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 17 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 17 3 1 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 3 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 17 1 3 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 3 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 1 2 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 2 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [17, b1, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b1, b2, b3] ∈ liveL19 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC19 [17, b1, b2, b3] hlv

private def liveL20 : List (List ℕ) :=
  [[18, 1, 1, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X404.down, fun _ h => nomatch h⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [18, b1, b2, b3])))

private def cover18 : PLift ((allB18).filter liveP = liveL20) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 18 b1 b2 b3 < 2 * PF 18 b1 b2 b3) (hs : PF 18 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 18 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 2 1 1 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 2 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 1 2 1 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 2 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 1 1 2 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 2 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [18, b1, b2, b3] ∈ allB18 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [18, b1, b2, b3] ∈ liveL20 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC20 [18, b1, b2, b3] hlv

private def liveL21 : List (List ℕ) :=
  [[19, 1, 1, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X405.down, fun _ h => nomatch h⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [19, b1, b2, b3])))

private def cover19 : PLift ((allB19).filter liveP = liveL21) := ⟨by decide +kernel⟩

private lemma boxv19 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 19 b1 b2 b3 < 2 * PF 19 b1 b2 b3) (hs : PF 19 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK 19 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 19 2 1 1 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 2 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 19 1 2 1 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 2 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 19 1 1 2 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 1 2 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
    omega
  have hm : [19, b1, b2, b3] ∈ allB19 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [19, b1, b2, b3] ∈ liveL21 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC21 [19, b1, b2, b3] hlv

private lemma box_all {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b0 b1 b2 b3 * 293096475 < 10 ^ 21) : boxOK b0 b1 b2 b3 = true := by
  have u0 : b0 ≤ 19 := by
    by_contra hc
    have k1 : PF 20 1 1 1 ≤ PF b0 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 1 1 * 293096475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 293096475 k1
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
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 b3 q e : ℕ} (h : qsOK b0 b1 b2 b3 = true) (hq : q.Prime) (hlo : 21 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 13167 ≤ PF b0 b1 b2 b3) : caseOK b0 b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 645 := by
    by_contra hc
    have k1 : 646 * RQ 646 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 13167 * (q * RQ q) ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := by
      calc 13167 * (q * RQ q) = 13167 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 13167 * (646 * RQ 646) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 13167 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 21 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 13167 * 21 ^ 8 * RQ 21 ≤ PF b0 b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 13167 * 21 ^ 8 * RQ 21 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 21 313 2 := List.mem_range'.mpr ⟨(q - 21) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 q e : ℕ} (h : caseOK b0 b1 b2 b3 q e = true) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 q = false) :
    ((14 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) ∨ SF b0 b1 b2 b3 * tN q 5 ≤ 2 * PF b0 b1 b2 b3 * tD q 5 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 : ℕ} (h : boxOK b0 b1 b2 b3 = true) (hs : PF b0 b1 b2 b3 * 293096475 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3 ∨ qsOK b0 b1 b2 b3 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 21 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 b3 q1 = false)
    (hlt : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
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
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 31 ≤ q6 := by omega
  have hP := P0_le hb0 hb1 hb2 hb3
  have hPd := P0_dvd hb0 hb1 hb2 hb3
  have hPpos : 0 < PF b0 b1 b2 b3 := by omega
  have s0 : PF b0 b1 b2 b3 * 293096475 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * 293096475 = PF b0 b1 b2 b3 * (21 * 23 * 25 * 27 * 29 * 31) := by norm_num
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 21 ≤ q1 ^ f1 by omega)) (show 23 ≤ q2 ^ f2 by omega)) (show 25 ≤ q3 ^ f3 by omega)) (show 27 ≤ q4 ^ f4 by omega)) (show 29 ≤ q5 ^ f5 by omega)) (show 31 ≤ q6 ^ f6 by omega))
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
  have M1 : 13167 * 21 ≤ PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 21 ≤ q1 ^ f1 by omega)
  have M2 : 13167 * 21 * 23 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 23 ≤ q2 ^ f2 by omega)
  have M3 : 13167 * 21 * 23 * 25 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 25 ≤ q3 ^ f3 by omega)
  have M4 : 13167 * 21 * 23 * 25 * 27 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 27 ≤ q4 ^ f4 by omega)
  have M5 : 13167 * 21 * 23 * 25 * 27 * 29 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 29 ≤ q5 ^ f5 by omega)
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
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 651) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1294) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3542) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 18460) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 482649) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 651) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1294) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3542) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 18460) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 482649) sz4 M4 (by norm_num) (by norm_num)) f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b0 b1 b2 b3 * q1 ^ f1) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 651) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1294) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3542) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 18460) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 482649) sz4 M4 (by norm_num) (by norm_num)) f5
    have ht : tailC 5 q1 (PF b0 b1 b2 b3) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A199

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, prem2, prem3, prem4, prem5, prem6⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A199.covB b0 b1 b2 b3 q1 = true
  · simp only [Erdos470S223A199.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩
    · exact prem0 [(3, b0), (7, b1), (11, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 2 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx2
      exact prem2 [(3, b0), (7, b1), (11, b2), (19, b3), (61, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx1.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx2
      exact prem3 [(3, b0), (7, b1), (11, b2), (19, b3), (67, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx1.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx2
      exact prem4 [(3, b0), (7, b1), (11, b2), (19, b3), (73, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx1.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx2
      exact prem5 [(3, b0), (7, b1), (11, b2), (19, b3), (79, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx1.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem6 [(3, b0), (7, b1), (11, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx1.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A199.covB b0 b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A199.PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A199.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A199.mainC hb0 hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
