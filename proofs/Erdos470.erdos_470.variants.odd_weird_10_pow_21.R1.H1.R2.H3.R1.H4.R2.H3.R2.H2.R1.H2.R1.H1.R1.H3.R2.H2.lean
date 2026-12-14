import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R2

namespace Erdos470Band1549All

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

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

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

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



/- ### Part 5: The box for symbolic primes (A, B), checked by one Boolean certificate -/


private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private def smallF (m : ℕ) : Bool :=
  (List.range 64).any (fun d => decide (2 ≤ d) && decide (d < m) && decide (m % d = 0))

private lemma smallF_spec {m : ℕ} (hp : m.Prime) (h : smallF m = true) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hd2, hdq⟩, hdm⟩ := hd
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h | h <;> omega


private def divs1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def insDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y < x then x :: y :: ys else y :: insDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insDesc x (sortDesc xs)

private def genBase (A B e a : ℕ) : List ℕ :=
  sortDesc (((List.range (e + 1)).flatMap fun i => (List.range (a + 1)).flatMap fun j =>
    divs1155.map fun d => d * A ^ i * B ^ j).filter (fun d => decide (d ≠ 1155 * A ^ e * B ^ a)))


private def winBody (Q : ℕ) (Bs : List ℕ) (m : ℕ) : Bool :=
  decide (Q ≤ m) ||
  smallF m || Bs.contains m


private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


/- ### Part 8: Boxes with three free tail primes (all exponents of A and B forced to 1), with a congruence filter -/

private lemma ratio5 {p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4) (hb5 : 2 ≤ b5)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) (hp5 : b5 ≤ p5)
    (hconst : 2304 * b1 * b2 * b3 * b4 * b5 ≤
      2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) * 1155) :
    2304 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le hb4 hp4 e4
  have h5 := sigmaPE_mul_sub_lt_of_le hb5 hp5 e5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h5
  set s := sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4 * b5) := by
    calc s * M = sigmaPE p1 e1 * (b1 - 1) * (sigmaPE p2 e2 * (b2 - 1)) * (sigmaPE p3 e3 * (b3 - 1)) *
          (sigmaPE p4 e4 * (b4 - 1)) * (sigmaPE p5 e5 * (b5 - 1)) := by rw [hs, hM]; ring
      _ < p1 ^ e1 * b1 * (p2 ^ e2 * b2) * (p3 ^ e3 * b3) * (p4 ^ e4 * b4) * (p5 ^ e5 * b5) := hm
      _ = N * (b1 * b2 * b3 * b4 * b5) := by rw [hN]; ring
  have hMpos : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by omega)) (by omega)
  have hkey : 2304 * s * M ≤ 2 * 1155 * N * M := by
    calc 2304 * s * M = 2304 * (s * M) := by ring
      _ ≤ 2304 * (N * (b1 * b2 * b3 * b4 * b5)) := Nat.mul_le_mul_left _ hm'.le
      _ = N * (2304 * b1 * b2 * b3 * b4 * b5) := by ring
      _ ≤ N * (2 * M * 1155) := Nat.mul_le_mul_left _ hconst
      _ = 2 * 1155 * N * M := by ring
  have hfin := Nat.le_of_mul_le_mul_right hkey hMpos
  calc 2304 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5
        = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by rw [hN]; ring

private lemma sigma_tail3 {C p2 a2 p3 a3 p4 a4 : ℕ} (hC : 2 ≤ C)
    (hCC : C * C * C ≤ 2 * ((C - 1) * (C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) (hp4 : C ≤ p4) :
    sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hq2 := sigmaPE_mul_sub_lt_of_le hC hp2 a2
  have hq3 := sigmaPE_mul_sub_lt_of_le hC hp3 a3
  have hq4 := sigmaPE_mul_sub_lt_of_le hC hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq2 hq3) hq4
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((C - 1) * (C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((C - 1) * (C - 1) * (C - 1))
        = (sigmaPE p2 a2 * (C - 1)) * (sigmaPE p3 a3 * (C - 1)) * (sigmaPE p4 a4 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) * (p4 ^ a4 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) ≤
      (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C)
        ≤ (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * ((C - 1) * (C - 1) * (C - 1))) :=
          Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def filt (A B t : ℕ) : Bool :=
  (decide (t % 9 = 0) && decide (A % 3 ≠ 0) && decide (B % 3 ≠ 0)) ||
  (decide (sigmaPE A 1 * sigmaPE B 1 % 5 = 0) && decide (t % 5 ≠ 0)) ||
  (decide (sigmaPE A 1 * sigmaPE B 1 % 7 = 0) && decide (t % 7 ≠ 0)) ||
  (decide (sigmaPE A 1 * sigmaPE B 1 % 11 = 0) && decide (t % 11 ≠ 0))

/-- A value D = σ(n) - 2n with filt A B D = true is impossible: 9 divides σ(n) but not 2n, and a
prime q in {5, 7, 11} dividing σ(A)σ(B) divides both σ(n) and n but not D. -/
private lemma filt_spec {A B P Y D : ℕ} (hP3 : ¬ 3 ∣ P)
    (hD : D + 2 * (1155 * (A * B * P)) = 2304 * ((sigmaPE A 1 * sigmaPE B 1) * Y))
    (hf : filt A B D = true) : False := by
  simp only [filt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ((⟨⟨h9, hA3⟩, hB3⟩ | ⟨h5, h5'⟩) | ⟨h7, h7'⟩) | ⟨h11, h11'⟩
  · have hX : ¬ 3 ∣ A * B * P := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with hAB | hP
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hAB with hA | hB
        · omega
        · omega
      · exact hP3 hP
    generalize A * B * P = X at hD hX
    generalize sigmaPE A 1 * sigmaPE B 1 * Y = Z at hD
    omega
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h5
    rw [hc, mul_assoc 5 c Y] at hD
    generalize A * B * P = X at hD
    generalize c * Y = Z at hD
    omega
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h7
    rw [hc, mul_assoc 7 c Y] at hD
    generalize A * B * P = X at hD
    generalize c * Y = Z at hD
    omega
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h11
    rw [hc, mul_assoc 11 c Y] at hD
    generalize A * B * P = X at hD
    generalize c * Y = Z at hD
    omega


/-- One value y of the third tail prime on the equation route: either Q y ≤ P (y + 1), or the
forced fourth prime z = (P (y + 1) - t) / (Q y - P (y + 1)) is not a whole number above y. -/
private def eqY (a b t y : ℕ) : Bool :=
  Nat.ble a b || Nat.ble 1 ((b - t) % (a - b)) || Nat.ble ((b - t) / (a - b)) y

private lemma eqY_spec {P Q t y z : ℕ} (ht : t < P) (heq : P * (y + 1) * (z + 1) = Q * y * z + t)
    (hyz : y < z) (h : eqY (Q * y) (P * (y + 1)) t y = true) : False := by
  have htb : t < P * (y + 1) := lt_of_lt_of_le ht (Nat.le_mul_of_pos_right P (by omega))
  simp only [eqY, Bool.or_eq_true, Nat.ble_eq] at h
  generalize hb : P * (y + 1) = b at heq h htb
  generalize ha : Q * y = a at heq h
  have e1 : b * (z + 1) = b * z + b := by ring
  rcases Nat.lt_or_ge b a with hab | hab
  · obtain ⟨u, rfl⟩ : ∃ u, a = b + u := ⟨a - b, by omega⟩
    have e2 : (b + u) * z = b * z + u * z := by ring
    have hu : 0 < u := by omega
    have hw : b - t = u * z := by omega
    simp only [Nat.add_sub_cancel_left, hw, Nat.mul_mod_right, Nat.mul_div_cancel_left z hu] at h
    omega
  · have e2 : a * z ≤ b * z := Nat.mul_le_mul_right z hab
    omega

private lemma eqBig {P Q t y z : ℕ} (hPQ : P < Q)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) (hyz : y < z) (hy : (P + Q) / (Q - P) + 1 ≤ y) :
    False := by
  have hR : 0 < Q - P := by omega
  have h1 := Nat.lt_mul_div_succ (P + Q) hR
  have h2 : (Q - P) * ((P + Q) / (Q - P) + 1) ≤ (Q - P) * y := Nat.mul_le_mul_left _ hy
  have h3 : P + Q < (Q - P) * y := lt_of_lt_of_le h1 h2
  clear h1 h2 hy
  obtain ⟨R, rfl⟩ : ∃ R, Q = P + R := ⟨Q - P, by omega⟩
  rw [Nat.add_sub_cancel_left] at h3
  have h4 : (P + (P + R)) * z < R * y * z := Nat.mul_lt_mul_of_pos_right h3 (by omega)
  have e1 : P * (y + 1) * (z + 1) = P * y * z + P * y + P * z + P := by ring
  have e2 : (P + R) * y * z = P * y * z + R * y * z := by ring
  have e3 : (P + (P + R)) * z = P * z + P * z + R * z := by ring
  have e4 : P * (y + 1) ≤ P * z := Nat.mul_le_mul_left P (by omega)
  have e5 : P * (y + 1) = P * y + P := by ring
  omega

/-- The equation route for one excepted value t at second tail prime x: with every tail exponent 1,
σ(n) - 2n = t reads P (y + 1) (z + 1) = Q y z + t, and every odd y in [x + 2, cap3) below the
cut-off where z ≤ y is checked. -/
private def eqXPQ (P Q cap3 t x : ℕ) : Bool :=
  Nat.blt P Q && Nat.blt t P &&
  (List.range ((min cap3 ((P + Q) / (Q - P) + 1) - x) / 2)).all (fun k =>
    eqY (Q * (x + 2 + 2 * k)) (P * (x + 2 + 2 * k + 1)) t (x + 2 + 2 * k))

private lemma eqX_spec {P Q cap3 t x y z : ℕ} (h : eqXPQ P Q cap3 t x = true)
    (hx : Odd x) (hy : Odd y) (hxy : x + 2 ≤ y) (hyc : y < cap3) (hyz : y < z)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) : False := by
  simp only [eqXPQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hPQ, htP⟩, hall⟩ := h
  by_cases hbig : (P + Q) / (Q - P) + 1 ≤ y
  · exact eqBig hPQ heq hyz hbig
  · generalize (P + Q) / (Q - P) + 1 = M at hbig hall
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hk : j - i - 1 ∈ List.range ((min cap3 M - (2 * i + 1)) / 2) :=
      List.mem_range.mpr (by omega)
    have hj := List.all_eq_true.mp hall _ hk
    have hy' : 2 * i + 1 + 2 + 2 * (j - i - 1) = 2 * j + 1 := by omega
    rw [hy'] at hj
    exact eqY_spec htP heq hyz hj

private lemma four_le {c X2 X3 X4 : ℕ} (h2 : c ≤ X2) (h3 : c ≤ X3) (h4 : c ≤ X4)
    (hsq : c * c ≤ X2 ∨ c * c ≤ X3 ∨ c * c ≤ X4) : c * c * c * c ≤ X2 * X3 * X4 := by
  rcases hsq with h | h | h
  · exact Nat.mul_le_mul (Nat.mul_le_mul h h3) h4
  · calc c * c * c * c = c * (c * c) * c := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h) h4
  · calc c * c * c * c = c * c * (c * c) := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h

/-- smallF with a fast first test: a common factor with the product of the primes below 64 that is
smaller than m already shows m is not prime. -/
private def smallG (m : ℕ) : Bool :=
  Nat.blt 1 (Nat.gcd m 117288381359406970983270) &&
    (Nat.blt (Nat.gcd m 117288381359406970983270) m || smallF m)

private lemma smallG_spec {m : ℕ} (hp : m.Prime) (h : smallG m = true) : False := by
  simp only [smallG, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2 | h2⟩ := h
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m 117288381359406970983270) with h3 | h3 <;> omega
  · exact smallF_spec hp h2

/-- exOK with a fourth route: for the one value te, the second tail prime is in a listed group whose
equation check (eqXPQ) is proved in its own declaration. -/
private def exOKe (ivs : List (ℕ × ℕ)) (d1 C cap2 cap3 te t : ℕ) (eqss : List (List ℕ)) : Bool :=
  (List.range (cap2 - C)).all (fun i =>
    smallG (C + i) || (decide (C + i ≤ t) && covd ivs (t - (C + i))) ||
    (decide (cap3 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 ≤ t + 1 - cap3) && decide (t - (C + i) - 1 ≤ iv.2))) ||
    (decide (1000000000000000000000 ≤ d1 * C * C * C * C) && decide (t = te) &&
      eqss.any (fun xs => xs.any (fun x => decide (x = C + i)))))

private def checkPairG3 (A B LL K Smin cap2 cap3 te : ℕ) (eqss : List (List ℕ)) (exs : List ℕ)
    (L : List ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A * B
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE A 1 * sigmaPE B 1) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOKe ivs d1 (B + 2) cap2 cap3 te t eqss) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    exs.any (fun x => decide (t = x)) || filt A B t ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum3 (A B cap2 cap3 cap4 LL K Smin : ℕ) : Prop :=
  1150 < A ∧ A < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ 2 ≤ cap2 ∧
  2304 * A * B * cap2 * (cap2 + 2) * (cap2 + 4) ≤
    2 * ((A - 1) * (B - 1) * (cap2 - 1) * (cap2 + 2 - 1) * (cap2 + 4 - 1)) * 1155 ∧
  1000000000000000000000 ≤ 1155 * A * B * (B + 2) * cap3 * cap3 ∧
  1000000000000000000000 ≤ 1155 * A * B * (B + 2) * (B + 4) * cap4 ∧
  1000000000000000000000 ≤ 1155 * A ^ 2 * B * (B + 2) * (B + 4) * (B + 6) ∧
  1000000000000000000000 ≤ 1155 * A * B ^ 2 * (B + 2) * (B + 4) * (B + 6) ∧
  (B + 2) * (B + 2) * (B + 2) ≤ 2 * ((B + 2 - 1) * (B + 2 - 1) * (B + 2 - 1)) ∧
  2 ≤ LL ∧ LL ≤ 12 * K + 6 ∧
  2 * LL + cap2 * LL ≤ Smin + 1 ∧ 2 * LL + cap3 * LL ≤ Smin * (B + 2) + 1 ∧
  2 * LL + cap4 * LL ≤ Smin * (B + 2) * (B + 4) + 1

private def boxNum3D (A B cap2 cap3 cap4 LL K Smin : ℕ) :
    Decidable (boxNum3 A B cap2 cap3 cap4 LL K Smin) := by
  delta boxNum3; infer_instance

private def boxOK3 (A B cap2 cap3 cap4 LL K Smin te : ℕ) (eqss : List (List ℕ)) (exs L : List ℕ) : Bool :=
  @decide (boxNum3 A B cap2 cap3 cap4 LL K Smin) (boxNum3D A B cap2 cap3 cap4 LL K Smin) &&
  checkPairG3 A B LL K Smin cap2 cap3 te eqss exs L

private lemma boxG3E {A B cap2 cap3 cap4 LL K Smin te : ℕ} {eqss : List (List ℕ)} {exs L0 : List ℕ}
    (hok : boxOK3 A B cap2 cap3 cap4 LL K Smin te eqss exs L0 = true)
    (hE : ∀ xs ∈ eqss, xs.all (fun x =>
      eqXPQ (2304 * (A + 1) * (B + 1) * (x + 1)) (2 * (1155 * A * B) * x) cap3 te x) = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 3 (10^21) := by
  simp only [boxOK3, Bool.and_eq_true] at hok
  obtain ⟨hnumb, hck⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap2, hcap3, hcap4, hlimA, hlimB, hCCC,
    hLL2, hLLK, hstep2c, hstep3c, hstep4c⟩ :=
    @of_decide_eq_true _ (boxNum3D A B cap2 cap3 cap4 LL K Smin) hnumb
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt0 hweird _hPrim
  have hn_lt : n < 1000000000000000000000 := hn_lt0
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨A', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨B', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, hAeq, he_lo, _⟩
  rcases hB with ⟨_, hBeq, ha1_lo, _⟩
  change A = A' at hAeq
  change B = B' at hBeq
  subst A' B'
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_C, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos,
    hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hn_eq0 : n = 1155 * A ^ e * B ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq0 : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE A e * (sigmaPE B a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1))))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [hc]
  have hApos : 0 < A := by omega
  have hBpos : 0 < B := by omega
  have hp3_C2 : B + 4 ≤ p3 := by omega
  have hp4_C3 : B + 6 ≤ p4 := by omega
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hA_le_pow : A ≤ A ^ e := by simpa using Nat.pow_le_pow_right hApos he_lo
  have hB_le_pow : B ≤ B ^ a1 := by simpa using Nat.pow_le_pow_right hBpos ha1_lo
  have he1 : e = 1 := by
    by_contra hne
    have hq2 : A ^ 2 ≤ A ^ e := Nat.pow_le_pow_right hApos (by omega)
    have h1 : 1155 * A ^ 2 * B * (B + 2) * (B + 4) * (B + 6) ≤ n := by
      rw [hn_eq0]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hq2) hB_le_pow) (le_trans hp2_C hp2_le_pow))
        (le_trans hp3_C2 hp3_le_pow)) (le_trans hp4_C3 hp4_le_pow)
    omega
  have ha11 : a1 = 1 := by
    by_contra hne
    have hq2 : B ^ 2 ≤ B ^ a1 := Nat.pow_le_pow_right hBpos (by omega)
    have h1 : 1155 * A * B ^ 2 * (B + 2) * (B + 4) * (B + 6) ≤ n := by
      rw [hn_eq0]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hA_le_pow) hq2) (le_trans hp2_C hp2_le_pow))
        (le_trans hp3_C2 hp3_le_pow)) (le_trans hp4_C3 hp4_le_pow)
    omega
  subst he1; subst ha11
  have hn_eq : n = 1155 * A * B * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hn_eq0]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A 1 * sigmaPE B 1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := hsig_eq0
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    have h5 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (1155 * A ^ 1 * B ^ 1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE A 1 * sigmaPE B 1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq0, ← hsig_eq0]; exact hAb_div
  have hp2_lt : p2 < cap2 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio5 (b1 := A) (b2 := B) (b3 := cap2) (b4 := cap2 + 2)
      (b5 := cap2 + 4) (by omega) (by omega) hcap2_2 (by omega) (by omega) le_rfl le_rfl
      (by omega) (by omega) (by omega) hcap2))
  have hbase : 1155 * A * B * p2 * p3 * p4 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2_le_pow) hp3_le_pow) hp4_le_pow
  have hp3_lt : p3 < cap3 := by
    by_contra hge
    have h1 : 1155 * A * B * (B + 2) * cap3 * cap3 ≤ 1155 * A * B * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2_C) (by omega)) (by omega)
    omega
  have hp4_lt : p4 < cap4 := by
    by_contra hge
    have h1 : 1155 * A * B * (B + 2) * (B + 4) * cap4 ≤ 1155 * A * B * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2_C) hp3_C2) (by omega)
    omega
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    sigma_tail3 (C := B + 2) (by omega) hCCC hp2_C (by omega) (by omega)
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Nat.odd_iff.mpr hAodd)).mul
        (Nat.odd_iff.mpr hBodd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd) |>.mul (Odd.pow hp4_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  dsimp only [checkPairG3] at hck
  set S0 := L0.sum
  set d1 := 1155 * A * B with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hexs_all⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE A 1 * sigmaPE B 1 := of_decide_eq_true hsig_b
  have hd1_ge : LL ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : Smin ≤ S0 := of_decide_eq_true hS0_b
  set P := p2 ^ a2 * p3 ^ a3 * p4 ^ a4 with hP_def
  have hn_d1 : n = d1 * P := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by
    rw [hsig_eq, hsig_d1]; ring
  have hA0_cov_main : ∀ t, LL ≤ t → t ≤ (∑ d ∈ A0, d) - LL → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ LL := of_decide_eq_true hcond.1
    have hhi : S0 - LL ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)) (pow_pos hp4_p.pos a4)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → B + 2 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have h1 := Nat.le_of_dvd (by decide) h1155
        have h2 : p ≠ 1155 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
        omega
      · have := Nat.le_of_dvd hApos hA; omega
    · have := Nat.le_of_dvd hBpos hB; omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_C
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hndvd_d1_p4 : ¬ p4 ∣ d1 := hndvd_d1 p4 hp4_p (by omega)
  have hLLpos : 0 < LL := by omega
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : LL ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * LL + p2 * LL ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]
        have := Nat.mul_le_mul_right LL hp2_lt.le
        omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym hLLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hA1_div : ∀ d ∈ A1, d ∣ d1 * p2 ^ a2 ∧ d < d1 * p2 ^ a2 := by
        intro d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el d hd
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        refine ⟨Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj), ?_⟩
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j))
          (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj))
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : Smin * (B + 2) ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact Nat.mul_le_mul hS0_ge (le_trans hp2_C (le_trans hp2_le_pow (sigmaPE_ge_pow p2 a2)))
      have hstep3 : 2 * LL + p3 * LL ≤ (∑ d ∈ A1, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp3_lt.le
        omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym hLLpos (by omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_div : ∀ d ∈ A2, d ∣ d1 * p2 ^ a2 * p3 ^ a3 ∧ d < d1 * p2 ^ a2 * p3 ^ a3 := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨hy_dvd, hy_lt⟩ := hA1_div y hy
        refine ⟨Nat.mul_dvd_mul hy_dvd (Nat.pow_dvd_pow p3 hk), ?_⟩
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hy_lt (pow_pos hp3_p.pos k))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk))
      have hndvd_A2_p4 : ∀ d ∈ A2, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨y, hy, k, _, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el y hy
        rcases hp4_p.dvd_mul.mp hdiv with hxd | hp3d
        · rcases hp4_p.dvd_mul.mp hxd with hxd' | hp2d
          · exact hndvd_d1_p4 (dvd_trans hxd' (hA0_div x hx).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hS2_ge : Smin * (B + 2) * (B + 4) ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]
        exact Nat.mul_le_mul hS1_ge (le_trans hp3_C2 (le_trans hp3_le_pow (sigmaPE_ge_pow p3 a3)))
      have hstep4 : 2 * LL + p4 * LL ≤ (∑ d ∈ A2, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp4_lt.le
        omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym hLLpos (by omega) hndvd_A2_p4 hstep4
          (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a4
      have hA3_sub_n : A3 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨z, hz, l, hl, rfl⟩ := hA3_el d hd
        obtain ⟨hz_dvd, hz_lt⟩ := hA2_div z hz
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']; exact Nat.mul_dvd_mul hz_dvd (Nat.pow_dvd_pow p4 hl)
        · rw [hn_d1']
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hz_lt (pow_pos hp4_p.pos l))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hl))
      have hS3_eq : (∑ d ∈ A2, d) * sigmaPE p4 a4 =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by
        rw [hA2_sum, hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) + d1 ≤ 2 * (d1 * P) := by
        have h := Nat.mul_le_mul_left d1
          (show sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 + 1 ≤ 2 * P from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 + 1) := by ring
          _ ≤ d1 * (2 * P) := h
          _ = 2 * (d1 * P) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) +
            d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE p4 a4 - LL := by
        rw [hS3_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS, hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA3_sub_n, hs⟩
    · set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range K := List.mem_range.mpr (by clear * - hDel_big hDel_mod12 hLLK; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexf | hcov_direct
      · rcases Bool.or_eq_true_iff.mp hexf with hexcept | hfilt
        swap
        · exfalso
          have hP3 : ¬ 3 ∣ P := by
            rw [hP_def]
            intro h
            rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h12 | h4
            · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h12 with h2 | h3
              · rcases hp2_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h2) with h | h
                · exact absurd h (by decide)
                · clear * - h hp2_C hA1155 hAB; omega
              · rcases hp3_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h3) with h | h
                · exact absurd h (by decide)
                · clear * - h hp3_C2 hA1155 hAB; omega
            · rcases hp4_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h4) with h | h
              · exact absurd h (by decide)
              · clear * - h hp4_C3 hA1155 hAB; omega
          have hD : Δ + 2 * (1155 * (A * B * P)) =
              2304 * ((sigmaPE A 1 * sigmaPE B 1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) := by
            have h2 : n = 1155 * (A * B * P) := by rw [hn_d1, hd1_def]; ring
            have h3 : ∑ d ∈ n.divisors, d =
                2304 * ((sigmaPE A 1 * sigmaPE B 1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) := by
              rw [hsig_eq]; ring
            have h1 := hAb_div
            dsimp only [Δ]
            clear * - h1 h2 h3
            omega
          exact filt_spec hP3 hD hfilt
        obtain ⟨t0, ht0, hDt⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = t0 := of_decide_eq_true hDt
        have hex : exOKe ivs0 d1 (B + 2) cap2 cap3 te t0 eqss = true := List.all_eq_true.mp hexs_all t0 ht0
        have hins : ∀ q, q.Prime → B + 2 ≤ q → q ∣ P → ∀ x,
            (∃ T ⊆ A0, ∑ d ∈ T, d = x) → x + q = Δ → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
          intro q hq hqB hqd x ⟨T, hT, hs⟩ hx
          have hq_notMem : q ∉ T := fun hmem => hndvd_d1 q hq hqB (hA0_div q (hT hmem)).1
          have hq_prop : q ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors]
            have hq_ge : q ≤ P := Nat.le_of_dvd hq_pos hqd
            have h2 : 2 * P ≤ d1 * P := Nat.mul_le_mul_right _ (by clear * - hd1_ge hLL2; omega)
            refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hqd d1), ?_⟩
            rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
          refine ⟨insert q T, Finset.insert_subset hq_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
          rw [Finset.sum_insert hq_notMem, hs]; omega
        have hp2_dvd : p2 ∣ P :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _
        have hp3_dvd : p3 ∣ P :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p3 (by clear * - ha3_pos; omega)) _) _
        have hi : p2 - (B + 2) ∈ List.range (cap2 - (B + 2)) := List.mem_range.mpr (by omega)
        have hexi := List.all_eq_true.mp hex _ hi
        have hpi : B + 2 + (p2 - (B + 2)) = p2 := by omega
        simp only [hpi, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hexi
        rcases hexi with ((hsm | ⟨hpt, hcv⟩) | ⟨hc3, hcv3⟩) | ⟨⟨hbig21, hte⟩, hmem⟩
        · exact (smallG_spec hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec hvalid0 (by rw [hD]; exact hcv))
            (by clear * - hpt hD; omega)
        · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcv3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3)
            (by clear * - hcond hc3 hp3_lt hD; omega) (by clear * - hcond hp23 hp3_lt hc3 hD; omega)
          exact hins p3 hp3_p (by omega) hp3_dvd (Δ - p3) ⟨T, hT, hs⟩ (by clear * - hc3 hp3_lt hD; omega)
        · have hsqp : ∀ {p a : ℕ}, p.Prime → B + 2 ≤ p → 2 ≤ a → (B + 2) * (B + 2) ≤ p ^ a :=
            fun hp hc ha => le_trans (Nat.mul_le_mul hc hc)
              (by rw [← sq]; exact Nat.pow_le_pow_right hp.pos ha)
          have hexp : a2 = 1 ∧ a3 = 1 ∧ a4 = 1 := by
            by_contra hne
            have hsq : (B + 2) * (B + 2) ≤ p2 ^ a2 ∨ (B + 2) * (B + 2) ≤ p3 ^ a3 ∨
                (B + 2) * (B + 2) ≤ p4 ^ a4 := by
              by_cases h2 : 2 ≤ a2
              · exact Or.inl (hsqp hp2_p hp2_C h2)
              by_cases h3 : 2 ≤ a3
              · exact Or.inr (Or.inl (hsqp hp3_p (by omega) h3))
              by_cases h4 : 2 ≤ a4
              · exact Or.inr (Or.inr (hsqp hp4_p (by omega) h4))
              exact absurd ⟨by omega, by omega, by omega⟩ hne
            have h4 := four_le (le_trans hp2_C hp2_le_pow) (le_trans (by omega) hp3_le_pow)
              (le_trans (by omega) hp4_le_pow) hsq
            have h5 : d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) ≤ n := by
              rw [hn_d1, hP_def]; exact Nat.mul_le_mul_left d1 h4
            have h6 : d1 * (B + 2) * (B + 2) * (B + 2) * (B + 2) =
                d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) := by ring
            omega
          obtain ⟨rfl, rfl, rfl⟩ := hexp
          have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by
            show sigmaPE p 0 + p ^ (0 + 1) = p + 1
            simp [sigmaPE, add_comm]
          have e1 : ∑ d ∈ n.divisors, d = (S0 + d1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
            rw [hsig_d1', hs1, hs1, hs1]; ring
          have e2 : 2 * n = 2 * d1 * p2 * p3 * p4 := by rw [hn_d1, hP_def]; ring
          have hΔ : Δ = (∑ d ∈ n.divisors, d) - 2 * n := rfl
          have heq : (S0 + d1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * d1 * p2 * p3 * p4 + t0 := by
            have h1 := hAb_div
            omega
          obtain ⟨xs, hxs, hxa⟩ := List.any_eq_true.mp hmem
          obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hxa
          have hxp : x = p2 := by simpa using hxe
          subst hxp
          have heqx := List.all_eq_true.mp (hE xs hxs) x hx
          rw [hsig_d1, hs1, hs1, hd1_def, hte] at heq
          exact (eqX_spec heqx hp2_odd hp3_odd (by omega) hp3_lt (by omega) heq).elim
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

private lemma boxG3 {A B cap2 cap3 cap4 LL K Smin : ℕ} {exs L0 : List ℕ}
    (hok : boxOK3 A B cap2 cap3 cap4 LL K Smin 0 [] exs L0 = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 3 (10^21) :=
  boxG3E hok (by simp)

private def certOK3E (A te : ℕ) (eqss : List (List ℕ)) (c : List ℕ) : Bool :=
  boxOK3 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    te eqss (c.drop 7) (genBase A (c.getD 0 0) 1 1)

private def certOK3 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK3 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    0 [] (c.drop 7) (genBase A (c.getD 0 0) 1 1)

private def tailNum4 (A Q : ℕ) : Prop :=
  1150 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
  2304 * A * Q * (Q + 2) * (Q + 4) * (Q + 6) ≤
    2 * ((A - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1) * (Q + 6 - 1)) * 1155

private def tailNum4D (A Q : ℕ) : Decidable (tailNum4 A Q) := by
  delta tailNum4; infer_instance

private def tailOK4 (A Q : ℕ) : Bool := @decide (tailNum4 A Q) (tailNum4D A Q)

private lemma tailG4 {A Q : ℕ} (hok : tailOK4 A Q = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] Q 4 (10^21) := by
  obtain ⟨hA1155, _, hQ2, hc⟩ := @of_decide_eq_true _ (tailNum4D A Q) hok
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n _hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨A', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, hAeq, _, _⟩
  change A = A' at hAeq
  subst A'
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨q1, b1⟩, _ | ⟨⟨q2, b2⟩, _ | ⟨⟨q3, b3⟩, _ | ⟨⟨q4, b4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1, _, hq1p, _, _, hq12, _, hq2p, _, _, hq23, _, hq3p, _, _, hq34, _, hq4p, _, _, _⟩
  have hn_eq : n = 1155 * A ^ e * q1 ^ b1 * q2 ^ b2 * q3 ^ b3 * q4 ^ b4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 * sigmaPE q4 b4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE A e * (sigmaPE q1 b1 * (sigmaPE q2 b2 * (sigmaPE q3 b3 * (sigmaPE q4 b4 * 1))))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 * sigmaPE q4 b4 := by ring
      _ = 2304 * sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 * sigmaPE q4 b4 := by
        rw [hc]
  have hApos : 0 < A := by omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos hApos e
    have h2 := pow_pos hq1p.pos b1
    have h3 := pow_pos hq2p.pos b2
    have h4 := pow_pos hq3p.pos b3
    have h5 := pow_pos hq4p.pos b4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (1155 * A ^ e * q1 ^ b1 * q2 ^ b2 * q3 ^ b3 * q4 ^ b4) <
      2304 * sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 * sigmaPE q4 b4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  exact absurd hAb_raw (not_lt.mpr (ratio5 (b1 := A) (b2 := Q) (b3 := Q + 2) (b4 := Q + 4)
    (b5 := Q + 6) (by omega) hQ2 (by omega) (by omega) (by omega) le_rfl hq1 (by omega) (by omega)
    (by omega) hc))

private def windowOK4 (A HI Q : ℕ) (Bs : List ℕ) : Bool :=
  tailOK4 A Q && decide (HI % 2 = 1) &&
  (List.range ((Q - HI) / 2 + 1)).all (fun k => winBody Q Bs (HI + 2 * k))

private lemma linkG4 {A HI Q : ℕ} {Bs : List ℕ} (hok : windowOK4 A HI Q Bs = true)
    (hbox : ∀ q ∈ Bs, Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q,1,false)]
      (q + 2) 3 (10^21)) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 4 (10^21) := by
  simp only [windowOK4, Bool.and_eq_true] at hok
  obtain ⟨⟨htail, hHIodd⟩, hwin⟩ := hok
  have hHI : HI % 2 = 1 := of_decide_eq_true hHIodd
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : Q ≤ q
  · exact tailG4 htail xs [(q, a), y2, y3, y4] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  obtain ⟨j, hj⟩ := hqodd
  have hk : (q - HI) / 2 ∈ List.range ((Q - HI) / 2 + 1) := List.mem_range.mpr (by omega)
  have hm : HI + 2 * ((q - HI) / 2) = q := by omega
  have hck := List.all_eq_true.mp hwin _ hk
  rw [hm] at hck
  simp only [winBody, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) hbig
  · exact (smallF_spec hqp hsmall).elim
  · have key0 := hbox q (by simpa using hcert)
    have hR : (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (q, 1, false) (q, a) :=
      ⟨hqp, rfl, ha, by intro h; cases h⟩
    have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3, y4], x.1.Prime) ∧
        (xs ++ [(q, a)] ++ [y2, y3, y4]).Pairwise (fun x y => x.1 < y.1) := by
      rw [List.append_assoc]; exact hpp
    have key := key0 (xs ++ [(q, a)]) [y2, y3, y4] ⟨forall₂_snoc hxs hR, hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key


/- ### Part 9: The band step: the first of five tail primes lies in [LO, HI) -/

private def WCloses (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def bandOK (LO HI : ℕ) (As : List ℕ) : Bool :=
  decide (0 < HI) && decide (LO % 2 = 1) &&
  (List.range ((HI - LO) / 2 + 1)).all (fun k => winBody HI As (LO + 2 * k))

private lemma bandG5 {LO HI : ℕ} {As : List ℕ} (hok : bandOK LO HI As = true)
    (hA : ∀ q ∈ As, Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
      (q + 2) 4 (10^21)) :
    WCloses [(3,1,true),(5,1,true),(7,1,true),(11,1,true)] LO HI 5 (10^21) := by
  simp only [bandOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hHIpos, hLOodd⟩, hwin⟩ := hok
  have hLO : LO % 2 = 1 := of_decide_eq_true hLOodd
  have hHI0 : 0 < HI := of_decide_eq_true hHIpos
  intro xs ys hup ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  have hqHI : q < HI := by
    rcases hup with h0 | h
    · omega
    · exact h (q, a) (by simp)
  obtain ⟨j, hj⟩ := hqodd
  have hk : (q - LO) / 2 ∈ List.range ((HI - LO) / 2 + 1) := List.mem_range.mpr (by omega)
  have hm : LO + 2 * ((q - LO) / 2) = q := by omega
  have hck := List.all_eq_true.mp hwin _ hk
  rw [hm] at hck
  simp only [winBody, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) (by omega)
  · exact (smallF_spec hqp hsmall).elim
  · have key0 := hA q (by simpa using hcert)
    have hR : (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (q, 1, false) (q, a) :=
      ⟨hqp, rfl, ha, by intro h; cases h⟩
    have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3, y4, y5], x.1.Prime) ∧
        (xs ++ [(q, a)] ++ [y2, y3, y4, y5]).Pairwise (fun x y => x.1 < y.1) := by
      rw [List.append_assoc]; exact hpp
    have key := key0 (xs ++ [(q, a)]) [y2, y3, y4, y5] ⟨forall₂_snoc hxs hR, hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key



private lemma mem_append_all {A : ℕ} {l1 l2 : List (List ℕ)}
    (h1 : ∀ c ∈ l1, certOK3 A c = true) (h2 : ∀ c ∈ l2, certOK3 A c = true) :
    ∀ c ∈ l1 ++ l2, certOK3 A c = true := fun c hc =>
  (List.mem_append.mp hc).elim (h1 c) (h2 c)

private lemma linkG4_certs {A HI Q : ℕ} {cs : List (List ℕ)}
    (hwin : windowOK4 A HI Q (cs.map (fun c => c.getD 0 0)) = true)
    (hcs : ∀ c ∈ cs, certOK3 A c = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 4 (10^21) := by
  refine linkG4 hwin ?_
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  exact boxG3 (hcs c hc)

private lemma linkG4_certs_cons {A HI Q q0 : ℕ} {cs : List (List ℕ)}
    (hwin : windowOK4 A HI Q (q0 :: cs.map (fun c => c.getD 0 0)) = true)
    (hq0 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q0,1,false)] (q0 + 2) 3 (10^21))
    (hcs : ∀ c ∈ cs, certOK3 A c = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 4 (10^21) := by
  refine linkG4 hwin ?_
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hrest
  · exact hq0
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrest
    exact boxG3 (hcs c hc)


private def eq1657_1663_0C : PLift ([1667].all (fun x =>
    eqXPQ (2304 * (1657 + 1) * (1663 + 1) * (x + 1)) (2 * (1155 * 1657 * 1663) * x) 13738 2814 x) = true) := ⟨by decide +kernel⟩
private lemma eq1657_1663 : ∀ xs ∈ [[1667]], xs.all (fun x =>
    eqXPQ (2304 * (1657 + 1) * (1663 + 1) * (x + 1)) (2 * (1155 * 1657 * 1663) * x) 13738 2814 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exact eq1657_1663_0C.down
private def ok1657_1663C : PLift (certOK3E 1657 2814 [[1667]] [1663, 2149, 13738, 113202, 4478, 373, 3173825643, 2814, 4470] = true) := ⟨by decide +kernel⟩

private def ch_1549_0 : List (List ℕ) := [[1553, 2288, 15214, 148654, 4260, 355, 2771180265], [1559, 2283, 15156, 146947, 4266, 355, 2781872895], [1567, 2278, 15078, 144710, 4274, 356, 2796129735], [1571, 2275, 15040, 143609, 4278, 356, 2803258155], [1579, 2269, 14964, 141440, 4286, 357, 2817514995], [1583, 2266, 14926, 140372, 4290, 357, 2824643415]]
private def ok_1549_0 : PLift (ch_1549_0.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_1 : List (List ℕ) := [[1597, 2257, 14795, 136717, 4304, 359, 2849592885], [1601, 2254, 14758, 135696, 4308, 359, 2856721305], [1607, 2250, 14703, 134184, 4314, 359, 2867413935], [1609, 2249, 14685, 133685, 4316, 360, 2870978145], [1613, 2246, 14649, 132694, 4320, 360, 2878106565], [1619, 2243, 14594, 131226, 4326, 360, 2888799195]]
private def ok_1549_1 : PLift (ch_1549_1.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_2 : List (List ℕ) := [[1621, 2241, 14576, 130741, 4328, 361, 2892363405], [1627, 2238, 14523, 129302, 4334, 361, 2903056035], [1637, 2231, 14434, 126950, 4344, 362, 2920877085], [1657, 2219, 14260, 122414, 4364, 364, 2956519185], [1663, 2215, 14208, 121095, 4370, 364, 2967211815], [1667, 2213, 14174, 120226, 4374, 364, 2974340235]]
private def ok_1549_2 : PLift (ch_1549_2.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_3 : List (List ℕ) := [[1669, 2212, 14157, 119795, 4376, 365, 2977904445], [1693, 2198, 13957, 114778, 4400, 367, 3020674965], [1697, 2196, 13924, 113970, 4404, 367, 3027803385], [1699, 2195, 13908, 113568, 4406, 367, 3031367595], [1709, 2189, 13826, 111588, 4416, 368, 3049188645], [1721, 2183, 13730, 109273, 4428, 369, 3070573905]]
private def ok_1549_3 : PLift (ch_1549_3.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_4 : List (List ℕ) := [[1723, 2182, 13714, 108893, 4430, 369, 3074138115], [1733, 2176, 13635, 107021, 4440, 370, 3091959165], [1741, 2172, 13572, 105555, 4448, 371, 3106216005], [1747, 2169, 13526, 104472, 4454, 371, 3116908635], [1753, 2166, 13479, 103404, 4460, 372, 3127601265], [1759, 2163, 13433, 102351, 4466, 372, 3138293895]]
private def ok_1549_4 : PLift (ch_1549_4.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_5 : List (List ℕ) := [[1777, 2154, 13297, 99275, 4484, 374, 3170371785], [1783, 2151, 13253, 98278, 4490, 374, 3181064415], [1787, 2149, 13223, 97620, 4494, 374, 3188192835], [1789, 2148, 13208, 97293, 4496, 375, 3191757045], [1801, 2142, 13120, 95364, 4508, 376, 3213142305], [1811, 2138, 13048, 93794, 4518, 376, 3230963355]]
private def ok_1549_5 : PLift (ch_1549_5.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_6 : List (List ℕ) := [[1823, 2132, 12962, 91956, 4530, 377, 3252348615], [1831, 2129, 12905, 90757, 4538, 378, 3266605455, 4530], [1847, 2121, 12794, 88422, 4554, 379, 3295119135], [1861, 2115, 12698, 86443, 4568, 381, 3320068605], [1867, 2113, 12657, 85613, 4574, 381, 3330761235], [1871, 2111, 12630, 85066, 4578, 381, 3337889655]]
private def ok_1549_6 : PLift (ch_1549_6.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_7 : List (List ℕ) := [[1873, 2110, 12616, 84794, 4580, 382, 3341453865], [1877, 2109, 12589, 84254, 4584, 382, 3348582285], [1879, 2108, 12576, 83985, 4586, 382, 3352146495], [1889, 2104, 12509, 82660, 4596, 383, 3369967545], [1901, 2099, 12431, 81106, 4608, 384, 3391352805], [1907, 2096, 12391, 80344, 4614, 384, 3402045435]]
private def ok_1549_7 : PLift (ch_1549_7.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_8 : List (List ℕ) := [[1913, 2094, 12353, 79591, 4620, 385, 3412738065], [1931, 2087, 12238, 77388, 4638, 386, 3444815955], [1933, 2086, 12225, 77148, 5802, 483, 3448380165], [1949, 2080, 12125, 75266, 5805, 484, 3476893845], [1951, 2079, 12112, 75035, 1158, 96, 3480458055], [1973, 2071, 11977, 72555, 1158, 96, 3519664365]]
private def ok_1549_8 : PLift (ch_1549_8.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_9 : List (List ℕ) := [[1979, 2069, 11941, 71898, 1158, 96, 3530356995], [1987, 2066, 11893, 71034, 1158, 96, 3544613835], [1993, 2064, 11857, 70395, 1158, 96, 3555306465], [1997, 2062, 11833, 69973, 1158, 96, 3562434885], [1999, 2061, 11821, 69764, 1158, 96, 3565999095], [2003, 2060, 11798, 69347, 1158, 96, 3573127515]]
private def ok_1549_9 : PLift (ch_1549_9.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def ch_1549_10 : List (List ℕ) := [[2011, 2057, 11751, 68523, 1158, 96, 3587384355], [2017, 2055, 11716, 67914, 1158, 96, 3598076985], [2027, 2052, 11658, 66915, 1158, 96, 3615898035], [2029, 2051, 11647, 66718, 1158, 96, 3619462245], [2039, 2048, 11590, 65742, 1158, 96, 3637283295]]
private def ok_1549_10 : PLift (ch_1549_10.all (certOK3 1549) = true) := ⟨by decide +kernel⟩
private def cs_1549 : List (List ℕ) := ch_1549_0 ++ ch_1549_1 ++ ch_1549_2 ++ ch_1549_3 ++ ch_1549_4 ++ ch_1549_5 ++ ch_1549_6 ++ ch_1549_7 ++ ch_1549_8 ++ ch_1549_9 ++ ch_1549_10
private def win_1549 : PLift (windowOK4 1549 1551 2044 (cs_1549.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1549 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1549,1,false)] (1549 + 2) 4 (10^21) :=
  linkG4_certs win_1549.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1549_0.down) (List.all_eq_true.mp ok_1549_1.down)) (List.all_eq_true.mp ok_1549_2.down)) (List.all_eq_true.mp ok_1549_3.down)) (List.all_eq_true.mp ok_1549_4.down)) (List.all_eq_true.mp ok_1549_5.down)) (List.all_eq_true.mp ok_1549_6.down)) (List.all_eq_true.mp ok_1549_7.down)) (List.all_eq_true.mp ok_1549_8.down)) (List.all_eq_true.mp ok_1549_9.down)) (List.all_eq_true.mp ok_1549_10.down))
private def ch_1553_0 : List (List ℕ) := [[1559, 2280, 15136, 146568, 4270, 356, 2789047275], [1567, 2275, 15059, 144338, 4278, 356, 2803340883], [1571, 2272, 15021, 143239, 4282, 357, 2810487687], [1579, 2266, 14944, 141076, 4290, 357, 2824781295], [1583, 2264, 14907, 140011, 4294, 358, 2831928099], [1597, 2254, 14776, 136365, 4308, 359, 2856941913]]
private def ok_1553_0 : PLift (ch_1553_0.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_1 : List (List ℕ) := [[1601, 2251, 14739, 135347, 4312, 359, 2864088717], [1607, 2248, 14684, 133838, 4318, 360, 2874808923], [1609, 2246, 14666, 133341, 4320, 360, 2878382325], [1613, 2244, 14630, 132352, 4324, 360, 2885529129], [1619, 2240, 14575, 130888, 4330, 361, 2896249335], [1621, 2239, 14558, 130405, 4332, 361, 2899822737, 4326]]
private def ok_1553_1 : PLift (ch_1553_1.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_2 : List (List ℕ) := [[1627, 2235, 14504, 128969, 4338, 361, 2910542943], [1637, 2228, 14415, 126623, 4348, 362, 2928409953], [1657, 2216, 14241, 122098, 4368, 364, 2964143973], [1663, 2213, 14190, 120783, 4374, 364, 2974864179], [1667, 2210, 14156, 119917, 4378, 365, 2982010983], [1669, 2209, 14139, 119487, 4380, 365, 2985584385]]
private def ok_1553_2 : PLift (ch_1553_2.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_3 : List (List ℕ) := [[1693, 2195, 13939, 114483, 4404, 367, 3028465209], [1697, 2193, 13906, 113676, 4408, 367, 3035612013], [1699, 2192, 13890, 113276, 4410, 367, 3039185415], [1709, 2187, 13808, 111301, 4420, 368, 3057052425], [1721, 2180, 13712, 108992, 4432, 369, 3078492837], [1723, 2179, 13696, 108613, 4434, 369, 3082066239]]
private def ok_1553_3 : PLift (ch_1553_3.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_4 : List (List ℕ) := [[1733, 2174, 13617, 106746, 4444, 370, 3099933249], [1741, 2170, 13555, 105283, 4452, 371, 3114226857], [1747, 2166, 13508, 104203, 4458, 371, 3124947063], [1753, 2163, 13462, 103138, 4464, 372, 3135667269], [1759, 2160, 13416, 102087, 4470, 372, 3146387475], [1777, 2151, 13280, 99020, 4488, 374, 3178548093]]
private def ok_1553_4 : PLift (ch_1553_4.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_5 : List (List ℕ) := [[1783, 2149, 13236, 98025, 4494, 374, 3189268299], [1787, 2147, 13206, 97368, 4498, 375, 3196415103, 4494], [1789, 2146, 13191, 97043, 4500, 375, 3199988505], [1801, 2140, 13103, 95118, 4512, 376, 3221428917], [1811, 2135, 13031, 93553, 4522, 377, 3239295927], [1823, 2130, 12945, 91719, 4534, 378, 3260736339]]
private def ok_1553_5 : PLift (ch_1553_5.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_6 : List (List ℕ) := [[1831, 2126, 12889, 90524, 4542, 378, 3275029947], [1847, 2119, 12777, 88194, 4558, 380, 3303617163], [1861, 2113, 12681, 86221, 4572, 381, 3328630977], [1867, 2110, 12640, 85393, 4578, 381, 3339351183], [1871, 2109, 12613, 84847, 4582, 382, 3346497987, 4578], [1873, 2108, 12600, 84576, 4584, 382, 3350071389, 4578]]
private def ok_1553_6 : PLift (ch_1553_6.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_7 : List (List ℕ) := [[1877, 2106, 12573, 84037, 4588, 382, 3357218193], [1879, 2105, 12560, 83769, 4590, 382, 3360791595], [1889, 2101, 12493, 82447, 4600, 383, 3378658605], [1901, 2096, 12415, 80897, 4612, 384, 3400099017], [1907, 2094, 12375, 80137, 4618, 385, 3410819223], [1913, 2091, 12337, 79386, 4624, 385, 3421539429]]
private def ok_1553_7 : PLift (ch_1553_7.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_8 : List (List ℕ) := [[1931, 2084, 12222, 77189, 4642, 387, 3453700047], [1933, 2084, 12209, 76950, 4644, 387, 3457273449], [1949, 2077, 12109, 75072, 5817, 485, 3485860665], [1951, 2077, 12097, 74842, 5817, 485, 3489434067], [1973, 2068, 11962, 72368, 1158, 96, 3528741489], [1979, 2066, 11925, 71713, 1158, 96, 3539461695]]
private def ok_1553_8 : PLift (ch_1553_8.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_9 : List (List ℕ) := [[1987, 2063, 11878, 70851, 1158, 96, 3553755303], [1993, 2061, 11842, 70214, 1158, 96, 3564475509], [1997, 2060, 11818, 69793, 1158, 96, 3571622313], [1999, 2059, 11806, 69584, 1158, 96, 3575195715], [2003, 2058, 11783, 69168, 1158, 96, 3582342519], [2011, 2055, 11736, 68347, 1158, 96, 3596636127]]
private def ok_1553_9 : PLift (ch_1553_9.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def ch_1553_10 : List (List ℕ) := [[2017, 2053, 11701, 67739, 1158, 96, 3607356333], [2027, 2049, 11643, 66743, 1158, 96, 3625223343], [2029, 2049, 11632, 66546, 1158, 96, 3628796745], [2039, 2045, 11575, 65572, 1158, 96, 3646663755]]
private def ok_1553_10 : PLift (ch_1553_10.all (certOK3 1553) = true) := ⟨by decide +kernel⟩
private def cs_1553 : List (List ℕ) := ch_1553_0 ++ ch_1553_1 ++ ch_1553_2 ++ ch_1553_3 ++ ch_1553_4 ++ ch_1553_5 ++ ch_1553_6 ++ ch_1553_7 ++ ch_1553_8 ++ ch_1553_9 ++ ch_1553_10
private def win_1553 : PLift (windowOK4 1553 1555 2042 (cs_1553.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1553 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1553,1,false)] (1553 + 2) 4 (10^21) :=
  linkG4_certs win_1553.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1553_0.down) (List.all_eq_true.mp ok_1553_1.down)) (List.all_eq_true.mp ok_1553_2.down)) (List.all_eq_true.mp ok_1553_3.down)) (List.all_eq_true.mp ok_1553_4.down)) (List.all_eq_true.mp ok_1553_5.down)) (List.all_eq_true.mp ok_1553_6.down)) (List.all_eq_true.mp ok_1553_7.down)) (List.all_eq_true.mp ok_1553_8.down)) (List.all_eq_true.mp ok_1553_9.down)) (List.all_eq_true.mp ok_1553_10.down))
private def ch_1559_0 : List (List ℕ) := [[1567, 2270, 15030, 143782, 4284, 357, 2814157605], [1571, 2268, 14992, 142688, 4288, 357, 2821331985], [1579, 2262, 14916, 140533, 4296, 358, 2835680745, 4290], [1583, 2259, 14878, 139472, 4300, 358, 2842855125], [1597, 2250, 14748, 135840, 4314, 359, 2867965455], [1601, 2247, 14711, 134826, 4318, 360, 2875139835]]
private def ok_1559_0 : PLift (ch_1559_0.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_1 : List (List ℕ) := [[1607, 2243, 14656, 133323, 4324, 360, 2885901405], [1609, 2242, 14638, 132827, 4326, 360, 2889488595], [1613, 2240, 14601, 131843, 4330, 361, 2896662975], [1619, 2236, 14547, 130384, 4336, 361, 2907424545], [1621, 2234, 14529, 129903, 4338, 361, 2911011735], [1627, 2231, 14476, 128473, 4344, 362, 2921773305]]
private def ok_1559_1 : PLift (ch_1559_1.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_2 : List (List ℕ) := [[1637, 2224, 14388, 126136, 4354, 363, 2939709255], [1657, 2212, 14214, 121628, 4374, 364, 2975581155], [1663, 2209, 14163, 120318, 4380, 365, 2986342725], [1667, 2206, 14129, 119455, 4384, 365, 2993517105], [1669, 2205, 14112, 119027, 4386, 365, 2997104295], [1693, 2192, 13912, 114042, 4410, 367, 3040150575]]
private def ok_1559_2 : PLift (ch_1559_2.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_3 : List (List ℕ) := [[1697, 2189, 13879, 113239, 4414, 368, 3047324955], [1699, 2188, 13863, 112840, 4416, 368, 3050912145], [1709, 2183, 13782, 110873, 4426, 369, 3068848095], [1721, 2176, 13686, 108572, 4438, 370, 3090371235], [1723, 2175, 13670, 108195, 4440, 370, 3093958425], [1733, 2170, 13591, 106335, 4450, 371, 3111894375]]
private def ok_1559_3 : PLift (ch_1559_3.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_4 : List (List ℕ) := [[1741, 2166, 13529, 104878, 4458, 371, 3126243135], [1747, 2163, 13482, 103802, 4464, 372, 3137004705], [1753, 2160, 13436, 102741, 4470, 372, 3147766275], [1759, 2157, 13390, 101694, 4476, 373, 3158527845], [1777, 2148, 13255, 98639, 4494, 374, 3190812555], [1783, 2145, 13210, 97647, 4500, 375, 3201574125]]
private def ok_1559_4 : PLift (ch_1559_4.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_5 : List (List ℕ) := [[1787, 2143, 13181, 96994, 4504, 375, 3208748505], [1789, 2142, 13166, 96669, 4506, 375, 3212335695], [1801, 2136, 13078, 94752, 4518, 376, 3233858835], [1811, 2131, 13006, 93193, 4528, 377, 3251794785], [1823, 2126, 12920, 91366, 4540, 378, 3273317925], [1831, 2122, 12864, 90175, 4548, 379, 3287666685]]
private def ok_1559_5 : PLift (ch_1559_5.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_6 : List (List ℕ) := [[1847, 2115, 12753, 87855, 4564, 380, 3316364205], [1861, 2109, 12657, 85889, 4578, 381, 3341474535], [1867, 2107, 12616, 85064, 4584, 382, 3352236105], [1871, 2105, 12589, 84520, 4588, 382, 3359410485], [1873, 2104, 12576, 84250, 4590, 382, 3362997675], [1877, 2102, 12549, 83713, 4594, 383, 3370172055]]
private def ok_1559_6 : PLift (ch_1559_6.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_7 : List (List ℕ) := [[1879, 2102, 12536, 83447, 4596, 383, 3373759245], [1889, 2097, 12469, 82130, 4606, 384, 3391695195], [1901, 2093, 12391, 80586, 4618, 385, 3413218335], [1907, 2090, 12352, 79828, 4624, 385, 3423979905], [1913, 2088, 12313, 79080, 4630, 386, 3434741475], [1931, 2081, 12198, 76892, 4648, 387, 3467026185]]
private def ok_1559_7 : PLift (ch_1559_7.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_8 : List (List ℕ) := [[1933, 2080, 12186, 76654, 4650, 387, 3470613375], [1949, 2074, 12086, 74783, 5835, 486, 3499310895], [1951, 2073, 12073, 74554, 5835, 486, 3502898085], [1973, 2065, 11939, 72090, 5835, 486, 3542357175], [1979, 2063, 11903, 71437, 1158, 96, 3553118745], [1987, 2060, 11855, 70578, 1158, 96, 3567467505]]
private def ok_1559_8 : PLift (ch_1559_8.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_9 : List (List ℕ) := [[1993, 2058, 11819, 69943, 1158, 96, 3578229075], [1997, 2056, 11795, 69524, 1158, 96, 3585403455], [1999, 2056, 11784, 69316, 1158, 96, 3588990645], [2003, 2054, 11760, 68902, 1158, 96, 3596165025], [2011, 2051, 11713, 68084, 1158, 96, 3610513785], [2017, 2049, 11678, 67479, 1158, 96, 3621275355]]
private def ok_1559_9 : PLift (ch_1559_9.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def ch_1559_10 : List (List ℕ) := [[2027, 2046, 11621, 66486, 1158, 96, 3639211305], [2029, 2045, 11609, 66290, 1158, 96, 3642798495], [2039, 2042, 11552, 65320, 1158, 96, 3660734445]]
private def ok_1559_10 : PLift (ch_1559_10.all (certOK3 1559) = true) := ⟨by decide +kernel⟩
private def cs_1559 : List (List ℕ) := ch_1559_0 ++ ch_1559_1 ++ ch_1559_2 ++ ch_1559_3 ++ ch_1559_4 ++ ch_1559_5 ++ ch_1559_6 ++ ch_1559_7 ++ ch_1559_8 ++ ch_1559_9 ++ ch_1559_10
private def win_1559 : PLift (windowOK4 1559 1561 2040 (cs_1559.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1559 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1559,1,false)] (1559 + 2) 4 (10^21) :=
  linkG4_certs win_1559.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1559_0.down) (List.all_eq_true.mp ok_1559_1.down)) (List.all_eq_true.mp ok_1559_2.down)) (List.all_eq_true.mp ok_1559_3.down)) (List.all_eq_true.mp ok_1559_4.down)) (List.all_eq_true.mp ok_1559_5.down)) (List.all_eq_true.mp ok_1559_6.down)) (List.all_eq_true.mp ok_1559_7.down)) (List.all_eq_true.mp ok_1559_8.down)) (List.all_eq_true.mp ok_1559_9.down)) (List.all_eq_true.mp ok_1559_10.down))
private def ch_1567_0 : List (List ℕ) := [[1571, 2262, 14953, 141960, 4296, 358, 2835791049], [1579, 2257, 14878, 139816, 4304, 359, 2850213345], [1583, 2254, 14840, 138760, 4308, 359, 2857424493], [1597, 2244, 14710, 135147, 4322, 360, 2882663511], [1601, 2242, 14673, 134138, 4326, 360, 2889874659], [1607, 2238, 14619, 132643, 4332, 361, 2900691381, 4326]]
private def ok_1567_0 : PLift (ch_1567_0.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_1 : List (List ℕ) := [[1609, 2237, 14600, 132149, 4334, 361, 2904296955], [1613, 2234, 14564, 131170, 4338, 361, 2911508103], [1619, 2230, 14510, 129719, 4344, 362, 2922324825], [1621, 2229, 14492, 129240, 4346, 362, 2925930399], [1627, 2225, 14439, 127817, 4352, 363, 2936747121], [1637, 2219, 14351, 125492, 4362, 363, 2954774991]]
private def ok_1567_1 : PLift (ch_1567_1.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_2 : List (List ℕ) := [[1657, 2207, 14178, 121007, 4382, 365, 2990830731], [1663, 2203, 14127, 119704, 4388, 366, 3001647453], [1667, 2201, 14093, 118845, 4392, 366, 3008858601], [1669, 2200, 14076, 118419, 4394, 366, 3012464175], [1693, 2186, 13876, 113460, 4418, 368, 3055731063], [1697, 2184, 13844, 112660, 4422, 368, 3062942211]]
private def ok_1567_2 : PLift (ch_1567_2.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_3 : List (List ℕ) := [[1699, 2183, 13827, 112264, 4424, 369, 3066547785], [1709, 2177, 13747, 110307, 4434, 369, 3084575655], [1721, 2171, 13651, 108018, 4446, 370, 3106209099], [1723, 2170, 13635, 107643, 4448, 371, 3109814673], [1733, 2165, 13556, 105792, 4458, 371, 3127842543], [1741, 2161, 13494, 104342, 4466, 372, 3142264839]]
private def ok_1567_3 : PLift (ch_1567_3.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_4 : List (List ℕ) := [[1747, 2158, 13448, 103272, 4472, 373, 3153081561], [1753, 2154, 13402, 102216, 4478, 373, 3163898283], [1759, 2151, 13356, 101175, 4484, 374, 3174715005], [1777, 2143, 13221, 98135, 4502, 375, 3207165171, 4494], [1783, 2140, 13176, 97149, 4508, 376, 3217981893], [1787, 2138, 13147, 96499, 4512, 376, 3225193041]]
private def ok_1567_4 : PLift (ch_1567_4.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_5 : List (List ℕ) := [[1789, 2137, 13132, 96176, 4514, 376, 3228798615], [1801, 2131, 13045, 94268, 4526, 377, 3250432059], [1811, 2127, 12973, 92717, 4536, 378, 3268459929], [1823, 2121, 12887, 90900, 4548, 379, 3290093373], [1831, 2117, 12831, 89715, 4556, 380, 3304515669], [1847, 2110, 12720, 87406, 4572, 381, 3333360261]]
private def ok_1567_5 : PLift (ch_1567_5.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_6 : List (List ℕ) := [[1861, 2104, 12624, 85450, 4586, 382, 3358599279, 4578], [1867, 2102, 12584, 84630, 4592, 383, 3369416001], [1871, 2100, 12557, 84089, 4596, 383, 3376627149], [1873, 2099, 12544, 83820, 4598, 383, 3380232723], [1877, 2098, 12517, 83286, 4602, 383, 3387443871], [1879, 2097, 12504, 83021, 4604, 384, 3391049445]]
private def ok_1567_6 : PLift (ch_1567_6.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_7 : List (List ℕ) := [[1889, 2093, 12437, 81710, 4614, 384, 3409077315], [1901, 2088, 12359, 80174, 4626, 385, 3430710759], [1907, 2085, 12320, 79421, 4632, 386, 3441527481], [1913, 2083, 12281, 78677, 4638, 386, 3452344203], [1931, 2076, 12167, 76499, 4656, 388, 3484794369], [1933, 2075, 12154, 76262, 4658, 388, 3488399943]]
private def ok_1567_7 : PLift (ch_1567_7.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_8 : List (List ℕ) := [[1949, 2069, 12055, 74401, 4674, 389, 3517244535], [1951, 2068, 12042, 74173, 5856, 488, 3520850109], [1973, 2060, 11908, 71722, 5859, 488, 3560511423], [1979, 2058, 11872, 71072, 5859, 488, 3571328145], [1987, 2055, 11824, 70218, 1158, 96, 3585750441], [1993, 2053, 11789, 69586, 1158, 96, 3596567163]]
private def ok_1567_8 : PLift (ch_1567_8.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_9 : List (List ℕ) := [[1997, 2052, 11765, 69169, 1158, 96, 3603778311], [1999, 2051, 11753, 68962, 1158, 96, 3607383885], [2003, 2050, 11730, 68550, 1158, 96, 3614595033], [2011, 2047, 11683, 67736, 1158, 96, 3629017329], [2017, 2045, 11649, 67134, 1158, 96, 3639834051], [2027, 2041, 11591, 66146, 1158, 96, 3657861921]]
private def ok_1567_9 : PLift (ch_1567_9.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def ch_1567_10 : List (List ℕ) := [[2029, 2041, 11580, 65951, 1158, 96, 3661467495]]
private def ok_1567_10 : PLift (ch_1567_10.all (certOK3 1567) = true) := ⟨by decide +kernel⟩
private def cs_1567 : List (List ℕ) := ch_1567_0 ++ ch_1567_1 ++ ch_1567_2 ++ ch_1567_3 ++ ch_1567_4 ++ ch_1567_5 ++ ch_1567_6 ++ ch_1567_7 ++ ch_1567_8 ++ ch_1567_9 ++ ch_1567_10
private def win_1567 : PLift (windowOK4 1567 1569 2036 (cs_1567.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1567 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1567,1,false)] (1567 + 2) 4 (10^21) :=
  linkG4_certs win_1567.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1567_0.down) (List.all_eq_true.mp ok_1567_1.down)) (List.all_eq_true.mp ok_1567_2.down)) (List.all_eq_true.mp ok_1567_3.down)) (List.all_eq_true.mp ok_1567_4.down)) (List.all_eq_true.mp ok_1567_5.down)) (List.all_eq_true.mp ok_1567_6.down)) (List.all_eq_true.mp ok_1567_7.down)) (List.all_eq_true.mp ok_1567_8.down)) (List.all_eq_true.mp ok_1567_9.down)) (List.all_eq_true.mp ok_1567_10.down))
private def ch_1571_0 : List (List ℕ) := [[1579, 2254, 14859, 139460, 4308, 359, 2857479645], [1583, 2251, 14821, 138406, 4312, 359, 2864709177], [1597, 2242, 14691, 134803, 4326, 360, 2890012539], [1601, 2239, 14655, 133796, 4330, 361, 2897242071, 4326], [1607, 2235, 14600, 132305, 4336, 361, 2908086369], [1609, 2234, 14582, 131813, 4338, 361, 2911701135]]
private def ok_1571_0 : PLift (ch_1571_0.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_1 : List (List ℕ) := [[1613, 2231, 14546, 130836, 4342, 362, 2918930667], [1619, 2228, 14492, 129388, 4348, 362, 2929774965], [1621, 2226, 14474, 128911, 4350, 362, 2933389731], [1627, 2223, 14421, 127491, 4356, 363, 2944234029], [1637, 2216, 14333, 125172, 4366, 364, 2962307859], [1657, 2204, 14160, 120699, 4386, 365, 2998455519]]
private def ok_1571_1 : PLift (ch_1571_1.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_2 : List (List ℕ) := [[1663, 2201, 14109, 119399, 4392, 366, 3009299817, 4386], [1667, 2198, 14075, 118543, 4396, 366, 3016529349], [1669, 2197, 14058, 118118, 4398, 366, 3020144115], [1693, 2184, 13859, 113171, 4422, 368, 3063521307], [1697, 2181, 13826, 112374, 4426, 369, 3070750839, 4422], [1699, 2180, 13810, 111978, 4428, 369, 3074365605]]
private def ok_1571_2 : PLift (ch_1571_2.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_3 : List (List ℕ) := [[1709, 2175, 13729, 110026, 4438, 370, 3092439435], [1721, 2168, 13633, 107743, 4450, 371, 3114128031], [1723, 2167, 13618, 107369, 4452, 371, 3117742797], [1733, 2162, 13539, 105523, 4462, 372, 3135816627, 4458], [1741, 2158, 13477, 104076, 4470, 372, 3150275691], [1747, 2155, 13431, 103009, 4476, 373, 3161119989, 4470]]
private def ok_1571_3 : PLift (ch_1571_3.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_4 : List (List ℕ) := [[1753, 2152, 13385, 101956, 4482, 373, 3171964287], [1759, 2149, 13339, 100917, 4488, 374, 3182808585], [1777, 2140, 13204, 97885, 4506, 375, 3215341479], [1783, 2137, 13160, 96901, 4512, 376, 3226185777, 4506], [1787, 2135, 13130, 96253, 4516, 376, 3233415309], [1789, 2134, 13115, 95931, 4518, 376, 3237030075]]
private def ok_1571_4 : PLift (ch_1571_4.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_5 : List (List ℕ) := [[1801, 2129, 13028, 94028, 4530, 377, 3258718671], [1811, 2124, 12956, 92481, 4540, 378, 3276792501], [1823, 2119, 12871, 90668, 4552, 379, 3298481097], [1831, 2115, 12815, 89486, 4560, 380, 3312940161], [1847, 2108, 12704, 87183, 4576, 381, 3341858289], [1861, 2102, 12608, 85233, 4590, 382, 3367161651]]
private def ok_1571_5 : PLift (ch_1571_5.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_6 : List (List ℕ) := [[1867, 2099, 12568, 84414, 4596, 383, 3378005949], [1871, 2098, 12541, 83875, 4600, 383, 3385235481], [1873, 2097, 12528, 83607, 4602, 383, 3388850247], [1877, 2095, 12501, 83074, 4606, 384, 3396079779, 4602], [1879, 2094, 12488, 82809, 4608, 384, 3399694545], [1889, 2090, 12422, 81502, 4618, 385, 3417768375]]
private def ok_1571_6 : PLift (ch_1571_6.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_7 : List (List ℕ) := [[1901, 2085, 12343, 79970, 4630, 386, 3439456971], [1907, 2083, 12304, 79219, 4636, 386, 3450301269], [1913, 2081, 12266, 78476, 4642, 387, 3461145567], [1931, 2074, 12152, 76304, 4660, 388, 3493678461], [1933, 2073, 12139, 76068, 4662, 388, 3497293227], [1949, 2067, 12039, 74212, 4678, 390, 3526211355]]
private def ok_1571_7 : PLift (ch_1571_7.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_8 : List (List ℕ) := [[1951, 2066, 12027, 73984, 4680, 390, 3529826121, 4674], [1973, 2058, 11893, 71539, 5871, 489, 3569588547], [1979, 2056, 11857, 70891, 5871, 489, 3580432845], [1987, 2053, 11809, 70039, 5871, 489, 3594891909], [1993, 2051, 11774, 69409, 5871, 489, 3605736207], [1997, 2049, 11750, 68993, 5871, 489, 3612965739]]
private def ok_1571_8 : PLift (ch_1571_8.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def ch_1571_9 : List (List ℕ) := [[1999, 2049, 11738, 68787, 1158, 96, 3616580505], [2003, 2047, 11715, 68376, 1158, 96, 3623810037], [2011, 2044, 11668, 67564, 1158, 96, 3638269101], [2017, 2042, 11634, 66963, 1158, 96, 3649113399], [2027, 2039, 11576, 65978, 1158, 96, 3667187229], [2029, 2038, 11565, 65783, 1158, 96, 3670801995]]
private def ok_1571_9 : PLift (ch_1571_9.all (certOK3 1571) = true) := ⟨by decide +kernel⟩
private def cs_1571 : List (List ℕ) := ch_1571_0 ++ ch_1571_1 ++ ch_1571_2 ++ ch_1571_3 ++ ch_1571_4 ++ ch_1571_5 ++ ch_1571_6 ++ ch_1571_7 ++ ch_1571_8 ++ ch_1571_9
private def win_1571 : PLift (windowOK4 1571 1573 2035 (cs_1571.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1571 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1571,1,false)] (1571 + 2) 4 (10^21) :=
  linkG4_certs win_1571.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1571_0.down) (List.all_eq_true.mp ok_1571_1.down)) (List.all_eq_true.mp ok_1571_2.down)) (List.all_eq_true.mp ok_1571_3.down)) (List.all_eq_true.mp ok_1571_4.down)) (List.all_eq_true.mp ok_1571_5.down)) (List.all_eq_true.mp ok_1571_6.down)) (List.all_eq_true.mp ok_1571_7.down)) (List.all_eq_true.mp ok_1571_8.down)) (List.all_eq_true.mp ok_1571_9.down))
private def ch_1579_0 : List (List ℕ) := [[1583, 2246, 14784, 137705, 4320, 360, 2879278545], [1597, 2236, 14654, 134120, 4334, 361, 2904710595], [1601, 2234, 14617, 133118, 4338, 361, 2911976895], [1607, 2230, 14563, 131635, 4344, 362, 2922876345], [1609, 2229, 14545, 131145, 4346, 362, 2926509495], [1613, 2226, 14509, 130173, 4350, 362, 2933775795]]
private def ok_1579_0 : PLift (ch_1579_0.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_1 : List (List ℕ) := [[1619, 2222, 14455, 128733, 4356, 363, 2944675245, 4350], [1621, 2221, 14437, 128257, 4358, 363, 2948308395, 4350], [1627, 2217, 14384, 126845, 4364, 364, 2959207845], [1637, 2211, 14296, 124538, 4374, 364, 2977373595], [1657, 2199, 14124, 120088, 4394, 366, 3013705095], [1663, 2196, 14073, 118794, 4400, 367, 3024604545]]
private def ok_1579_1 : PLift (ch_1579_1.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_2 : List (List ℕ) := [[1667, 2193, 14039, 117942, 4404, 367, 3031870845], [1669, 2192, 14022, 117519, 4406, 367, 3035503995], [1693, 2179, 13824, 112598, 4430, 369, 3079101795], [1697, 2176, 13791, 111804, 4434, 369, 3086368095], [1699, 2175, 13775, 111410, 4436, 370, 3090001245], [1709, 2170, 13694, 109468, 4446, 370, 3108166995]]
private def ok_1579_2 : PLift (ch_1579_2.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_3 : List (List ℕ) := [[1721, 2163, 13599, 107197, 4458, 371, 3129965895], [1723, 2162, 13583, 106825, 4460, 372, 3133599045], [1733, 2157, 13505, 104988, 4470, 372, 3151764795], [1741, 2153, 13443, 103549, 4478, 373, 3166297395, 4470], [1747, 2150, 13397, 102487, 4484, 374, 3177196845], [1753, 2147, 13351, 101440, 4490, 374, 3188096295]]
private def ok_1579_3 : PLift (ch_1579_3.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_4 : List (List ℕ) := [[1759, 2144, 13305, 100406, 4496, 375, 3198995745], [1777, 2135, 13171, 97389, 4514, 376, 3231694095], [1783, 2132, 13126, 96410, 4520, 377, 3242593545], [1787, 2130, 13097, 95765, 4524, 377, 3249859845], [1789, 2129, 13082, 95445, 4526, 377, 3253492995], [1801, 2124, 12995, 93552, 4538, 378, 3275291895, 4530]]
private def ok_1579_4 : PLift (ch_1579_4.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_5 : List (List ℕ) := [[1811, 2119, 12923, 92012, 4548, 379, 3293457645], [1823, 2114, 12838, 90209, 4560, 380, 3315256545], [1831, 2110, 12782, 89033, 4568, 381, 3329789145], [1847, 2103, 12672, 86742, 4584, 382, 3358854345], [1861, 2097, 12576, 84801, 4598, 383, 3384286395], [1867, 2095, 12536, 83987, 4604, 384, 3395185845]]
private def ok_1579_5 : PLift (ch_1579_5.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_6 : List (List ℕ) := [[1871, 2093, 12509, 83450, 4608, 384, 3402452145], [1873, 2092, 12496, 83183, 4610, 384, 3406085295], [1877, 2091, 12469, 82653, 4614, 384, 3413351595], [1879, 2090, 12456, 82390, 4616, 385, 3416984745], [1889, 2086, 12390, 81089, 4626, 385, 3435150495], [1901, 2081, 12312, 79565, 4638, 386, 3456949395]]
private def ok_1579_6 : PLift (ch_1579_6.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_7 : List (List ℕ) := [[1907, 2078, 12273, 78817, 4644, 387, 3467848845], [1913, 2076, 12235, 78079, 4650, 387, 3478748295], [1931, 2069, 12121, 75918, 4668, 389, 3511446645], [1933, 2068, 12108, 75683, 4670, 389, 3515079795], [1949, 2062, 12009, 73836, 4686, 390, 3544144995], [1951, 2061, 11997, 73609, 4688, 391, 3547778145]]
private def ok_1579_7 : PLift (ch_1579_7.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_8 : List (List ℕ) := [[1973, 2053, 11863, 71177, 5895, 491, 3587742795], [1979, 2051, 11827, 70532, 5895, 491, 3598642245], [1987, 2048, 11779, 69684, 5895, 491, 3613174845], [1993, 2046, 11744, 69057, 5895, 491, 3624074295], [1997, 2045, 11720, 68644, 5895, 491, 3631340595], [1999, 2044, 11709, 68438, 5895, 491, 3634973745]]
private def ok_1579_8 : PLift (ch_1579_8.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def ch_1579_9 : List (List ℕ) := [[2003, 2043, 11685, 68029, 5895, 491, 3642240045], [2011, 2040, 11639, 67222, 1158, 96, 3656772645], [2017, 2038, 11604, 66624, 1158, 96, 3667672095], [2027, 2035, 11547, 65644, 1158, 96, 3685837845], [2029, 2034, 11536, 65450, 1158, 96, 3689470995]]
private def ok_1579_9 : PLift (ch_1579_9.all (certOK3 1579) = true) := ⟨by decide +kernel⟩
private def cs_1579 : List (List ℕ) := ch_1579_0 ++ ch_1579_1 ++ ch_1579_2 ++ ch_1579_3 ++ ch_1579_4 ++ ch_1579_5 ++ ch_1579_6 ++ ch_1579_7 ++ ch_1579_8 ++ ch_1579_9
private def win_1579 : PLift (windowOK4 1579 1581 2031 (cs_1579.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1579 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1579,1,false)] (1579 + 2) 4 (10^21) :=
  linkG4_certs win_1579.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1579_0.down) (List.all_eq_true.mp ok_1579_1.down)) (List.all_eq_true.mp ok_1579_2.down)) (List.all_eq_true.mp ok_1579_3.down)) (List.all_eq_true.mp ok_1579_4.down)) (List.all_eq_true.mp ok_1579_5.down)) (List.all_eq_true.mp ok_1579_6.down)) (List.all_eq_true.mp ok_1579_7.down)) (List.all_eq_true.mp ok_1579_8.down)) (List.all_eq_true.mp ok_1579_9.down))
private def ch_1583_0 : List (List ℕ) := [[1597, 2234, 14635, 133781, 4338, 361, 2912059623], [1601, 2231, 14599, 132782, 4342, 362, 2919344307], [1607, 2227, 14544, 131302, 4348, 362, 2930271333], [1609, 2226, 14526, 130814, 4350, 362, 2933913675], [1613, 2223, 14490, 129844, 4354, 363, 2941198359], [1619, 2220, 14437, 128408, 4360, 363, 2952125385]]
private def ok_1583_0 : PLift (ch_1583_0.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_1 : List (List ℕ) := [[1621, 2218, 14419, 127933, 4362, 363, 2955767727], [1627, 2215, 14366, 126525, 4368, 364, 2966694753], [1637, 2208, 14278, 124223, 4378, 365, 2984906463], [1657, 2197, 14106, 119784, 4398, 366, 3021329883], [1663, 2193, 14055, 118494, 4404, 367, 3032256909], [1667, 2191, 14021, 117644, 4408, 367, 3039541593]]
private def ok_1583_1 : PLift (ch_1583_1.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_2 : List (List ℕ) := [[1669, 2190, 14005, 117222, 4410, 367, 3043183935], [1693, 2176, 13806, 112313, 4434, 369, 3086892039], [1697, 2174, 13774, 111522, 4438, 370, 3094176723], [1699, 2173, 13757, 111129, 4440, 370, 3097819065], [1709, 2167, 13677, 109192, 4450, 371, 3116030775], [1721, 2161, 13582, 106926, 4462, 372, 3137884827]]
private def ok_1583_2 : PLift (ch_1583_2.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_3 : List (List ℕ) := [[1723, 2160, 13566, 106555, 4464, 372, 3141527169], [1733, 2155, 13488, 104723, 4474, 373, 3159738879], [1741, 2151, 13426, 103287, 4482, 373, 3174308247], [1747, 2148, 13380, 102228, 4488, 374, 3185235273], [1753, 2145, 13334, 101183, 4494, 374, 3196162299], [1759, 2142, 13288, 100152, 4500, 375, 3207089325]]
private def ok_1583_3 : PLift (ch_1583_3.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_4 : List (List ℕ) := [[1777, 2133, 13154, 97143, 4518, 376, 3239870403], [1783, 2130, 13110, 96167, 4524, 377, 3250797429], [1787, 2128, 13080, 95523, 4528, 377, 3258082113], [1789, 2127, 13066, 95204, 4530, 377, 3261724455], [1801, 2121, 12979, 93315, 4542, 378, 3283578507], [1811, 2117, 12907, 91780, 4552, 379, 3301790217]]
private def ok_1583_4 : PLift (ch_1583_4.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_5 : List (List ℕ) := [[1823, 2111, 12822, 89981, 4564, 380, 3323644269], [1831, 2108, 12766, 88808, 4572, 381, 3338213637], [1847, 2101, 12656, 86523, 4588, 382, 3367352373], [1861, 2095, 12560, 84587, 4602, 383, 3392848767], [1867, 2092, 12520, 83775, 4608, 384, 3403775793], [1871, 2091, 12493, 83239, 4612, 384, 3411060477]]
private def ok_1583_5 : PLift (ch_1583_5.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_6 : List (List ℕ) := [[1873, 2090, 12480, 82973, 4614, 384, 3414702819], [1877, 2088, 12453, 82444, 4618, 385, 3421987503], [1879, 2087, 12440, 82181, 4620, 385, 3425629845], [1889, 2083, 12374, 80885, 4630, 386, 3443841555], [1901, 2078, 12296, 79364, 4642, 387, 3465695607], [1907, 2076, 12258, 78618, 4648, 387, 3476622633]]
private def ok_1583_6 : PLift (ch_1583_6.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_7 : List (List ℕ) := [[1913, 2074, 12219, 77881, 4654, 388, 3487549659], [1931, 2067, 12105, 75726, 4672, 389, 3520330737], [1933, 2066, 12093, 75491, 4674, 389, 3523973079], [1949, 2060, 11994, 73649, 4690, 391, 3553111815], [1951, 2059, 11981, 73423, 4692, 391, 3556754157, 4686], [1973, 2051, 11848, 70997, 5907, 492, 3596819919]]
private def ok_1583_7 : PLift (ch_1583_7.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_8 : List (List ℕ) := [[1979, 2049, 11812, 70354, 5907, 492, 3607746945], [1987, 2046, 11764, 69508, 5907, 492, 3622316313], [1993, 2044, 11729, 68883, 5907, 492, 3633243339], [1997, 2043, 11706, 68470, 5907, 492, 3640528023], [1999, 2042, 11694, 68265, 5907, 492, 3644170365], [2003, 2041, 11671, 67857, 5907, 492, 3651455049]]
private def ok_1583_8 : PLift (ch_1583_8.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def ch_1583_9 : List (List ℕ) := [[2011, 2038, 11624, 67052, 5907, 492, 3666024417], [2017, 2036, 11590, 66456, 5907, 492, 3676951443], [2027, 2032, 11532, 65478, 1158, 96, 3695163153], [2029, 2032, 11521, 65285, 1158, 96, 3698805495]]
private def ok_1583_9 : PLift (ch_1583_9.all (certOK3 1583) = true) := ⟨by decide +kernel⟩
private def cs_1583 : List (List ℕ) := ch_1583_0 ++ ch_1583_1 ++ ch_1583_2 ++ ch_1583_3 ++ ch_1583_4 ++ ch_1583_5 ++ ch_1583_6 ++ ch_1583_7 ++ ch_1583_8 ++ ch_1583_9
private def win_1583 : PLift (windowOK4 1583 1585 2030 (cs_1583.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1583 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1583,1,false)] (1583 + 2) 4 (10^21) :=
  linkG4_certs win_1583.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1583_0.down) (List.all_eq_true.mp ok_1583_1.down)) (List.all_eq_true.mp ok_1583_2.down)) (List.all_eq_true.mp ok_1583_3.down)) (List.all_eq_true.mp ok_1583_4.down)) (List.all_eq_true.mp ok_1583_5.down)) (List.all_eq_true.mp ok_1583_6.down)) (List.all_eq_true.mp ok_1583_7.down)) (List.all_eq_true.mp ok_1583_8.down)) (List.all_eq_true.mp ok_1583_9.down))
private def ch_1597_0 : List (List ℕ) := [[1601, 2222, 14535, 131618, 4356, 363, 2945130249, 4350], [1607, 2218, 14481, 130151, 4362, 363, 2956153791], [1609, 2217, 14463, 129667, 4364, 364, 2959828305], [1613, 2214, 14427, 128706, 4368, 364, 2967177333, 4362], [1619, 2210, 14373, 127282, 4374, 364, 2978200875], [1621, 2209, 14356, 126812, 4376, 365, 2981875389]]
private def ok_1597_0 : PLift (ch_1597_0.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_1 : List (List ℕ) := [[1627, 2206, 14303, 125416, 4382, 365, 2992898931], [1637, 2199, 14215, 123134, 4392, 366, 3011271501], [1657, 2188, 14044, 118734, 4412, 368, 3048016641], [1663, 2184, 13993, 117455, 4418, 368, 3059040183], [1667, 2182, 13960, 116613, 4422, 368, 3066389211], [1669, 2181, 13943, 116195, 4424, 369, 3070063725]]
private def ok_1597_1 : PLift (ch_1597_1.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_2 : List (List ℕ) := [[1693, 2167, 13745, 111329, 4448, 371, 3114157893], [1697, 2165, 13713, 110544, 4452, 371, 3121506921], [1699, 2164, 13697, 110155, 4454, 371, 3125181435], [1709, 2159, 13617, 108234, 4464, 372, 3143554005], [1721, 2152, 13522, 105989, 4476, 373, 3165601089], [1723, 2151, 13506, 105621, 4478, 373, 3169275603, 4470]]
private def ok_1597_2 : PLift (ch_1597_2.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_3 : List (List ℕ) := [[1733, 2146, 13428, 103805, 4488, 374, 3187648173], [1741, 2142, 13367, 102382, 4496, 375, 3202346229], [1747, 2139, 13321, 101332, 4502, 375, 3213369771, 4494], [1753, 2136, 13275, 100296, 4508, 376, 3224393313], [1759, 2133, 13230, 99275, 4514, 376, 3235416855], [1777, 2124, 13096, 96292, 4532, 378, 3268487481]]
private def ok_1597_3 : PLift (ch_1597_3.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_4 : List (List ℕ) := [[1783, 2122, 13052, 95324, 4538, 378, 3279511023, 4530], [1787, 2120, 13023, 94686, 4542, 378, 3286860051], [1789, 2119, 13008, 94369, 4544, 379, 3290534565], [1801, 2113, 12922, 92497, 4556, 380, 3312581649], [1811, 2109, 12850, 90975, 4566, 380, 3330954219], [1823, 2103, 12766, 89192, 4578, 381, 3353001303]]
private def ok_1597_4 : PLift (ch_1597_4.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_5 : List (List ℕ) := [[1831, 2100, 12710, 88030, 4586, 382, 3367699359, 4578], [1847, 2093, 12600, 85764, 4602, 383, 3397095471], [1861, 2087, 12505, 83845, 4616, 385, 3422817069], [1867, 2084, 12465, 83040, 4622, 385, 3433840611, 4614], [1871, 2083, 12439, 82509, 4626, 385, 3441189639], [1873, 2082, 12425, 82246, 4628, 386, 3444864153]]
private def ok_1597_5 : PLift (ch_1597_5.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_6 : List (List ℕ) := [[1877, 2080, 12399, 81721, 4632, 386, 3452213181], [1879, 2079, 12386, 81461, 4634, 386, 3455887695], [1889, 2075, 12320, 80176, 4644, 387, 3474260265], [1901, 2070, 12242, 78668, 4656, 388, 3496307349, 4650], [1907, 2068, 12204, 77929, 4662, 388, 3507330891], [1913, 2066, 12166, 77199, 4668, 389, 3518354433]]
private def ok_1597_6 : PLift (ch_1597_6.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_7 : List (List ℕ) := [[1931, 2059, 12052, 75062, 4686, 390, 3551425059], [1933, 2058, 12040, 74830, 4688, 391, 3555099573], [1949, 2052, 11941, 73004, 4704, 392, 3584495685], [1951, 2051, 11929, 72780, 4706, 392, 3588170199], [1973, 2043, 11796, 70375, 4728, 394, 3628589853], [1979, 2041, 11760, 69737, 4734, 394, 3639613395]]
private def ok_1597_7 : PLift (ch_1597_7.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_8 : List (List ℕ) := [[1987, 2038, 11713, 68899, 5949, 496, 3654311451], [1993, 2036, 11678, 68279, 5949, 496, 3665334993], [1997, 2035, 11654, 67870, 5949, 496, 3672684021, 4746], [1999, 2034, 11642, 67667, 5949, 496, 3676358535], [2003, 2033, 11619, 67263, 5949, 496, 3683707563], [2011, 2030, 11573, 66464, 5949, 496, 3698405619, 4758]]
private def ok_1597_8 : PLift (ch_1597_8.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def ch_1597_9 : List (List ℕ) := [[2017, 2028, 11539, 65873, 5949, 496, 3709429161]]
private def ok_1597_9 : PLift (ch_1597_9.all (certOK3 1597) = true) := ⟨by decide +kernel⟩
private def cs_1597 : List (List ℕ) := ch_1597_0 ++ ch_1597_1 ++ ch_1597_2 ++ ch_1597_3 ++ ch_1597_4 ++ ch_1597_5 ++ ch_1597_6 ++ ch_1597_7 ++ ch_1597_8 ++ ch_1597_9
private def win_1597 : PLift (windowOK4 1597 1599 2024 (cs_1597.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1597 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1597,1,false)] (1597 + 2) 4 (10^21) :=
  linkG4_certs win_1597.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1597_0.down) (List.all_eq_true.mp ok_1597_1.down)) (List.all_eq_true.mp ok_1597_2.down)) (List.all_eq_true.mp ok_1597_3.down)) (List.all_eq_true.mp ok_1597_4.down)) (List.all_eq_true.mp ok_1597_5.down)) (List.all_eq_true.mp ok_1597_6.down)) (List.all_eq_true.mp ok_1597_7.down)) (List.all_eq_true.mp ok_1597_8.down)) (List.all_eq_true.mp ok_1597_9.down))
private def ch_1601_0 : List (List ℕ) := [[1607, 2215, 14462, 129826, 4366, 364, 2963548779, 4362], [1609, 2214, 14445, 129343, 4368, 364, 2967232485], [1613, 2212, 14409, 128384, 4372, 364, 2974599897], [1619, 2208, 14355, 126964, 4378, 365, 2985651015], [1621, 2207, 14338, 126495, 4380, 365, 2989334721], [1627, 2203, 14285, 125102, 4386, 365, 3000385839]]
private def ok_1601_0 : PLift (ch_1601_0.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_1 : List (List ℕ) := [[1637, 2197, 14198, 122827, 4396, 366, 3018804369], [1657, 2185, 14026, 118438, 4416, 368, 3055641429], [1663, 2182, 13976, 117162, 4422, 368, 3066692547], [1667, 2179, 13942, 116322, 4426, 369, 3074059959, 4422], [1669, 2178, 13926, 115904, 4428, 369, 3077743665], [1693, 2165, 13728, 111050, 4452, 371, 3121948137]]
private def ok_1601_1 : PLift (ch_1601_1.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_2 : List (List ℕ) := [[1697, 2163, 13696, 110268, 4456, 371, 3129315549], [1699, 2162, 13680, 109879, 4458, 371, 3132999255], [1709, 2156, 13600, 107964, 4468, 372, 3151417785], [1721, 2150, 13505, 105724, 4480, 373, 3173520021], [1723, 2149, 13489, 105357, 4482, 373, 3177203727], [1733, 2144, 13412, 103545, 4492, 374, 3195622257]]
private def ok_1601_2 : PLift (ch_1601_2.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_3 : List (List ℕ) := [[1741, 2140, 13350, 102126, 4500, 375, 3210357081, 4494], [1747, 2137, 13304, 101079, 4506, 375, 3221408199], [1753, 2134, 13259, 100046, 4512, 376, 3232459317, 4506], [1759, 2131, 13213, 99026, 4518, 376, 3243510435], [1777, 2122, 13080, 96051, 4536, 378, 3276663789], [1783, 2119, 13036, 95086, 4542, 378, 3287714907]]
private def ok_1601_3 : PLift (ch_1601_3.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_4 : List (List ℕ) := [[1787, 2117, 13007, 94449, 4546, 379, 3295082319, 4542], [1789, 2116, 12992, 94133, 4548, 379, 3298766025], [1801, 2111, 12906, 92266, 4560, 380, 3320868261], [1811, 2106, 12834, 90748, 4570, 381, 3339286791, 4566], [1823, 2101, 12750, 88969, 4582, 382, 3361389027, 4578], [1831, 2097, 12694, 87810, 4590, 382, 3376123851]]
private def ok_1601_4 : PLift (ch_1601_4.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_5 : List (List ℕ) := [[1847, 2090, 12584, 85550, 4606, 384, 3405593499], [1861, 2085, 12490, 83636, 4620, 385, 3431379441], [1867, 2082, 12450, 82833, 4626, 385, 3442430559], [1871, 2080, 12423, 82303, 4630, 386, 3449797971], [1873, 2080, 12410, 82040, 4632, 386, 3453481677], [1877, 2078, 12383, 81517, 4636, 386, 3460849089]]
private def ok_1601_5 : PLift (ch_1601_5.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_6 : List (List ℕ) := [[1879, 2077, 12370, 81258, 4638, 386, 3464532795], [1889, 2073, 12305, 79975, 4648, 387, 3482951325], [1901, 2068, 12227, 78472, 4660, 388, 3505053561], [1907, 2066, 12189, 77734, 4666, 389, 3516104679], [1913, 2064, 12150, 77006, 4672, 389, 3527155797], [1931, 2057, 12037, 74875, 4690, 391, 3560309151]]
private def ok_1601_6 : PLift (ch_1601_6.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_7 : List (List ℕ) := [[1933, 2056, 12025, 74643, 4692, 391, 3563992857, 4686], [1949, 2050, 11926, 72821, 4708, 392, 3593462505], [1951, 2049, 11914, 72598, 4710, 392, 3597146211], [1973, 2041, 11781, 70199, 4732, 394, 3637666977], [1979, 2039, 11745, 69563, 4738, 395, 3648718095], [1987, 2036, 11698, 68727, 5961, 497, 3663452919]]
private def ok_1601_7 : PLift (ch_1601_7.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def ch_1601_8 : List (List ℕ) := [[1993, 2034, 11663, 68109, 5961, 497, 3674504037, 4746], [1997, 2033, 11640, 67701, 5961, 497, 3681871449], [1999, 2032, 11628, 67498, 5961, 497, 3685555155], [2003, 2031, 11605, 67095, 5961, 497, 3692922567, 4758], [2011, 2028, 11559, 66298, 5961, 497, 3707657391], [2017, 2026, 11524, 65708, 5961, 497, 3718708509]]
private def ok_1601_8 : PLift (ch_1601_8.all (certOK3 1601) = true) := ⟨by decide +kernel⟩
private def cs_1601 : List (List ℕ) := ch_1601_0 ++ ch_1601_1 ++ ch_1601_2 ++ ch_1601_3 ++ ch_1601_4 ++ ch_1601_5 ++ ch_1601_6 ++ ch_1601_7 ++ ch_1601_8
private def win_1601 : PLift (windowOK4 1601 1603 2022 (cs_1601.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1601 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1601,1,false)] (1601 + 2) 4 (10^21) :=
  linkG4_certs win_1601.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1601_0.down) (List.all_eq_true.mp ok_1601_1.down)) (List.all_eq_true.mp ok_1601_2.down)) (List.all_eq_true.mp ok_1601_3.down)) (List.all_eq_true.mp ok_1601_4.down)) (List.all_eq_true.mp ok_1601_5.down)) (List.all_eq_true.mp ok_1601_6.down)) (List.all_eq_true.mp ok_1601_7.down)) (List.all_eq_true.mp ok_1601_8.down))
private def ch_1607_0 : List (List ℕ) := [[1609, 2210, 14418, 128860, 5979, 498, 2978338755], [1613, 2208, 14382, 127905, 4378, 365, 2985733743], [1619, 2204, 14329, 126490, 4384, 365, 2996826225], [1621, 2203, 14311, 126023, 4386, 365, 3000523719], [1627, 2199, 14258, 124635, 4392, 366, 3011616201], [1637, 2193, 14171, 122368, 4402, 367, 3030103671]]
private def ok_1607_0 : PLift (ch_1607_0.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_1 : List (List ℕ) := [[1657, 2181, 14000, 117996, 4422, 368, 3067078611], [1663, 2178, 13950, 116724, 4428, 369, 3078171093, 4422], [1667, 2176, 13916, 115887, 4432, 369, 3085566081], [1669, 2175, 13900, 115472, 4434, 369, 3089263575], [1693, 2161, 13703, 110636, 4458, 371, 3133633503], [1697, 2159, 13670, 109856, 4462, 372, 3141028491, 4458]]
private def ok_1607_1 : PLift (ch_1607_1.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_2 : List (List ℕ) := [[1699, 2158, 13654, 109469, 4464, 372, 3144725985], [1709, 2153, 13574, 107561, 4474, 373, 3163213455, 4470], [1721, 2146, 13480, 105329, 4486, 374, 3185398419], [1723, 2145, 13464, 104963, 4488, 374, 3189095913], [1733, 2140, 13387, 103159, 4498, 375, 3207583383, 4494], [1741, 2136, 13325, 101745, 4506, 375, 3222373359]]
private def ok_1607_2 : PLift (ch_1607_2.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_3 : List (List ℕ) := [[1747, 2133, 13279, 100701, 4512, 376, 3233465841, 4506], [1753, 2130, 13234, 99672, 4518, 376, 3244558323], [1759, 2127, 13189, 98657, 4524, 377, 3255650805], [1777, 2119, 13055, 95692, 4542, 378, 3288928251], [1783, 2116, 13011, 94731, 4548, 379, 3300020733, 4542], [1787, 2114, 12982, 94097, 4552, 379, 3307415721]]
private def ok_1607_3 : PLift (ch_1607_3.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_4 : List (List ℕ) := [[1789, 2113, 12968, 93782, 4554, 379, 3311113215], [1801, 2107, 12881, 91922, 4566, 380, 3333298179], [1811, 2103, 12810, 90409, 4576, 381, 3351785649], [1823, 2097, 12726, 88637, 4588, 382, 3373970613], [1831, 2094, 12670, 87482, 4596, 383, 3388760589], [1847, 2087, 12561, 85230, 4612, 384, 3418340541]]
private def ok_1607_4 : PLift (ch_1607_4.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_5 : List (List ℕ) := [[1861, 2081, 12466, 83323, 4626, 385, 3444222999], [1867, 2079, 12426, 82523, 4632, 386, 3455315481], [1871, 2077, 12400, 81996, 4636, 386, 3462710469], [1873, 2076, 12387, 81734, 4638, 386, 3466407963], [1877, 2075, 12360, 81213, 4642, 387, 3473802951, 4638], [1879, 2074, 12347, 80954, 4644, 387, 3477500445]]
private def ok_1607_5 : PLift (ch_1607_5.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_6 : List (List ℕ) := [[1889, 2070, 12282, 79677, 4654, 388, 3495987915], [1901, 2065, 12204, 78179, 4666, 389, 3518172879], [1907, 2063, 12166, 77444, 4672, 389, 3529265361], [1913, 2060, 12128, 76718, 4678, 390, 3540357843], [1931, 2053, 12015, 74595, 4696, 391, 3573635289], [1933, 2053, 12002, 74364, 4698, 391, 3577332783]]
private def ok_1607_6 : PLift (ch_1607_6.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_7 : List (List ℕ) := [[1949, 2047, 11904, 72549, 4714, 393, 3606912735, 4710], [1951, 2046, 11892, 72327, 4716, 393, 3610610229, 4710], [1973, 2038, 11759, 69937, 4738, 395, 3651282663], [1979, 2036, 11723, 69303, 4744, 395, 3662375145], [1987, 2033, 11676, 68470, 4752, 396, 3677165121, 4746], [1993, 2031, 11641, 67854, 5979, 498, 3688257603]]
private def ok_1607_7 : PLift (ch_1607_7.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def ch_1607_8 : List (List ℕ) := [[1997, 2030, 11618, 67448, 5979, 498, 3695652591, 4758], [1999, 2029, 11606, 67246, 5979, 498, 3699350085], [2003, 2027, 11583, 66844, 5979, 498, 3706745073], [2011, 2025, 11537, 66050, 5979, 498, 3721535049], [2017, 2023, 11503, 65463, 5979, 498, 3732627531]]
private def ok_1607_8 : PLift (ch_1607_8.all (certOK3 1607) = true) := ⟨by decide +kernel⟩
private def cs_1607 : List (List ℕ) := ch_1607_0 ++ ch_1607_1 ++ ch_1607_2 ++ ch_1607_3 ++ ch_1607_4 ++ ch_1607_5 ++ ch_1607_6 ++ ch_1607_7 ++ ch_1607_8
private def win_1607 : PLift (windowOK4 1607 1609 2020 (cs_1607.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1607 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1607,1,false)] (1607 + 2) 4 (10^21) :=
  linkG4_certs win_1607.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1607_0.down) (List.all_eq_true.mp ok_1607_1.down)) (List.all_eq_true.mp ok_1607_2.down)) (List.all_eq_true.mp ok_1607_3.down)) (List.all_eq_true.mp ok_1607_4.down)) (List.all_eq_true.mp ok_1607_5.down)) (List.all_eq_true.mp ok_1607_6.down)) (List.all_eq_true.mp ok_1607_7.down)) (List.all_eq_true.mp ok_1607_8.down))
private def ch_1609_0 : List (List ℕ) := [[1613, 2207, 14373, 127746, 4380, 365, 2989445025], [1619, 2203, 14320, 126333, 4386, 365, 3000551295], [1621, 2202, 14302, 125866, 4388, 366, 3004253385], [1627, 2198, 14249, 124480, 4394, 366, 3015359655], [1637, 2192, 14162, 122216, 4404, 367, 3033870105], [1657, 2180, 13991, 117849, 4424, 369, 3070891005]]
private def ok_1609_0 : PLift (ch_1609_0.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_1 : List (List ℕ) := [[1663, 2177, 13941, 116579, 4430, 369, 3081997275], [1667, 2174, 13908, 115743, 4434, 369, 3089401455], [1669, 2173, 13891, 115328, 4436, 370, 3093103545], [1693, 2160, 13694, 110498, 4460, 372, 3137528625], [1697, 2158, 13662, 109720, 4464, 372, 3144932805], [1699, 2157, 13646, 109333, 4466, 372, 3148634895]]
private def ok_1609_1 : PLift (ch_1609_1.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_2 : List (List ℕ) := [[1709, 2151, 13566, 107427, 4476, 373, 3167145345], [1721, 2145, 13471, 105198, 4488, 374, 3189357885], [1723, 2144, 13456, 104833, 4490, 374, 3193059975], [1733, 2139, 13378, 103031, 4500, 375, 3211570425], [1741, 2135, 13317, 101618, 4508, 376, 3226378785], [1747, 2132, 13271, 100576, 4514, 376, 3237485055]]
private def ok_1609_2 : PLift (ch_1609_2.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_3 : List (List ℕ) := [[1753, 2129, 13226, 99548, 4520, 377, 3248591325], [1759, 2126, 13181, 98534, 4526, 377, 3259697595], [1777, 2117, 13047, 95573, 4544, 379, 3293016405], [1783, 2115, 13003, 94613, 4550, 379, 3304122675], [1787, 2113, 12974, 93980, 4554, 379, 3311526855], [1789, 2112, 12960, 93665, 4556, 380, 3315228945]]
private def ok_1609_3 : PLift (ch_1609_3.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_4 : List (List ℕ) := [[1801, 2106, 12873, 91807, 4568, 381, 3337441485], [1811, 2102, 12802, 90297, 4578, 381, 3355951935], [1823, 2096, 12718, 88527, 4590, 382, 3378164475], [1831, 2093, 12663, 87373, 4598, 383, 3392972835], [1847, 2086, 12553, 85124, 4614, 384, 3422589555], [1861, 2080, 12459, 83220, 4628, 386, 3448504185]]
private def ok_1609_4 : PLift (ch_1609_4.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_5 : List (List ℕ) := [[1867, 2078, 12419, 82421, 4634, 386, 3459610455], [1871, 2076, 12392, 81894, 4638, 386, 3467014635], [1873, 2075, 12379, 81632, 4640, 387, 3470716725], [1877, 2073, 12352, 81112, 4644, 387, 3478120905], [1879, 2073, 12339, 80853, 4646, 387, 3481822995], [1889, 2069, 12274, 79578, 4656, 388, 3500333445]]
private def ok_1609_5 : PLift (ch_1609_5.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_6 : List (List ℕ) := [[1901, 2064, 12197, 78082, 4668, 389, 3522545985], [1907, 2061, 12158, 77348, 4674, 389, 3533652255], [1913, 2059, 12120, 76623, 4680, 390, 3544758525], [1931, 2052, 12007, 74502, 4698, 391, 3578077335], [1933, 2052, 11995, 74272, 4700, 392, 3581779425], [1949, 2046, 11896, 72459, 4716, 393, 3611396145]]
private def ok_1609_6 : PLift (ch_1609_6.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_7 : List (List ℕ) := [[1951, 2045, 11884, 72237, 4718, 393, 3615098235], [1973, 2037, 11752, 69850, 4740, 395, 3655821225], [1979, 2035, 11716, 69217, 4746, 395, 3666927495], [1987, 2032, 11669, 68385, 4754, 396, 3681735855], [1993, 2030, 11634, 67770, 5982, 498, 3692842125], [1997, 2028, 11611, 67364, 5985, 499, 3700246305]]
private def ok_1609_7 : PLift (ch_1609_7.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def ch_1609_8 : List (List ℕ) := [[1999, 2028, 11599, 67162, 5985, 499, 3703948395], [2003, 2026, 11576, 66761, 5985, 499, 3711352575], [2011, 2024, 11530, 65968, 5985, 499, 3726160935], [2017, 2022, 11496, 65382, 5985, 499, 3737267205]]
private def ok_1609_8 : PLift (ch_1609_8.all (certOK3 1609) = true) := ⟨by decide +kernel⟩
private def cs_1609 : List (List ℕ) := ch_1609_0 ++ ch_1609_1 ++ ch_1609_2 ++ ch_1609_3 ++ ch_1609_4 ++ ch_1609_5 ++ ch_1609_6 ++ ch_1609_7 ++ ch_1609_8
private def win_1609 : PLift (windowOK4 1609 1611 2019 (cs_1609.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1609 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1609,1,false)] (1609 + 2) 4 (10^21) :=
  linkG4_certs win_1609.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1609_0.down) (List.all_eq_true.mp ok_1609_1.down)) (List.all_eq_true.mp ok_1609_2.down)) (List.all_eq_true.mp ok_1609_3.down)) (List.all_eq_true.mp ok_1609_4.down)) (List.all_eq_true.mp ok_1609_5.down)) (List.all_eq_true.mp ok_1609_6.down)) (List.all_eq_true.mp ok_1609_7.down)) (List.all_eq_true.mp ok_1609_8.down))
private def ch_1613_0 : List (List ℕ) := [[1619, 2200, 14302, 126019, 4390, 366, 3008001435], [1621, 2199, 14284, 125554, 4392, 366, 3011712717, 4386], [1627, 2196, 14232, 124172, 4398, 366, 3022846563], [1637, 2189, 14145, 121913, 4408, 367, 3041402973], [1657, 2178, 13974, 117557, 4428, 369, 3078515793, 4422], [1663, 2174, 13924, 116290, 4434, 369, 3089649639]]
private def ok_1613_0 : PLift (ch_1613_0.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_1 : List (List ℕ) := [[1667, 2172, 13890, 115456, 4438, 370, 3097072203, 4434], [1669, 2171, 13874, 115042, 4440, 370, 3100783485], [1693, 2158, 13677, 110224, 4464, 372, 3145318869], [1697, 2155, 13645, 109448, 4468, 372, 3152741433], [1699, 2154, 13629, 109062, 4470, 372, 3156452715], [1709, 2149, 13549, 107161, 4480, 373, 3175009125]]
private def ok_1613_1 : PLift (ch_1613_1.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_2 : List (List ℕ) := [[1721, 2143, 13455, 104937, 4492, 374, 3197276817], [1723, 2142, 13439, 104573, 4494, 374, 3200988099], [1733, 2137, 13362, 102775, 4504, 375, 3219544509], [1741, 2133, 13300, 101366, 4512, 376, 3234389637, 4506], [1747, 2130, 13255, 100327, 4518, 376, 3245523483], [1753, 2127, 13209, 99301, 4524, 377, 3256657329]]
private def ok_1613_2 : PLift (ch_1613_2.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_3 : List (List ℕ) := [[1759, 2124, 13164, 98290, 4530, 377, 3267791175], [1777, 2115, 13031, 95336, 4548, 379, 3301192713], [1783, 2112, 12987, 94378, 4554, 379, 3312326559], [1787, 2110, 12958, 93747, 4558, 380, 3319749123], [1789, 2109, 12944, 93433, 4560, 380, 3323460405], [1801, 2104, 12857, 91580, 4572, 381, 3345728097, 4566]]
private def ok_1613_3 : PLift (ch_1613_3.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_4 : List (List ℕ) := [[1811, 2099, 12786, 90073, 4582, 382, 3364284507, 4578], [1823, 2094, 12702, 88308, 4594, 383, 3386552199], [1831, 2091, 12647, 87156, 4602, 383, 3401397327], [1847, 2084, 12537, 84913, 4618, 385, 3431087583], [1861, 2078, 12443, 83013, 4632, 386, 3457066557], [1867, 2075, 12403, 82216, 4638, 386, 3468200403]]
private def ok_1613_4 : PLift (ch_1613_4.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_5 : List (List ℕ) := [[1871, 2074, 12377, 81691, 4642, 387, 3475622967, 4638], [1873, 2073, 12363, 81430, 4644, 387, 3479334249, 4638], [1877, 2071, 12337, 80911, 4648, 387, 3486756813], [1879, 2070, 12324, 80653, 4650, 387, 3490468095], [1889, 2066, 12259, 79380, 4660, 388, 3509024505], [1901, 2062, 12181, 77888, 4672, 389, 3531292197]]
private def ok_1613_5 : PLift (ch_1613_5.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_6 : List (List ℕ) := [[1907, 2059, 12143, 77156, 4678, 390, 3542426043, 4674], [1913, 2057, 12105, 76433, 4684, 390, 3553559889], [1931, 2050, 11992, 74318, 4702, 392, 3586961427], [1933, 2049, 11980, 74087, 4704, 392, 3590672709], [1949, 2043, 11882, 72280, 4720, 393, 3620362965], [1951, 2043, 11869, 72058, 4722, 393, 3624074247]]
private def ok_1613_6 : PLift (ch_1613_6.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_7 : List (List ℕ) := [[1973, 2035, 11737, 69676, 4744, 395, 3664898349], [1979, 2033, 11702, 69045, 4750, 396, 3676032195], [1987, 2030, 11655, 68215, 4758, 396, 3690877323], [1993, 2028, 11619, 67602, 4764, 397, 3702011169, 4758], [1997, 2026, 11596, 67197, 5994, 499, 3709433733], [1999, 2026, 11585, 66996, 5997, 500, 3713145015]]
private def ok_1613_7 : PLift (ch_1613_7.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def ch_1613_8 : List (List ℕ) := [[2003, 2024, 11561, 66595, 5997, 500, 3720567579], [2011, 2022, 11515, 65805, 5997, 500, 3735412707], [2017, 2020, 11481, 65220, 5997, 500, 3746546553, 4782]]
private def ok_1613_8 : PLift (ch_1613_8.all (certOK3 1613) = true) := ⟨by decide +kernel⟩
private def cs_1613 : List (List ℕ) := ch_1613_0 ++ ch_1613_1 ++ ch_1613_2 ++ ch_1613_3 ++ ch_1613_4 ++ ch_1613_5 ++ ch_1613_6 ++ ch_1613_7 ++ ch_1613_8
private def win_1613 : PLift (windowOK4 1613 1615 2018 (cs_1613.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1613 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1613,1,false)] (1613 + 2) 4 (10^21) :=
  linkG4_certs win_1613.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1613_0.down) (List.all_eq_true.mp ok_1613_1.down)) (List.all_eq_true.mp ok_1613_2.down)) (List.all_eq_true.mp ok_1613_3.down)) (List.all_eq_true.mp ok_1613_4.down)) (List.all_eq_true.mp ok_1613_5.down)) (List.all_eq_true.mp ok_1613_6.down)) (List.all_eq_true.mp ok_1613_7.down)) (List.all_eq_true.mp ok_1613_8.down))
private def ch_1619_0 : List (List ℕ) := [[1621, 2195, 14258, 125089, 6015, 501, 3022901715], [1627, 2192, 14205, 123712, 4404, 367, 3034076925], [1637, 2186, 14118, 121461, 4414, 368, 3052702275], [1657, 2174, 13948, 117121, 4434, 369, 3089952975], [1663, 2171, 13898, 115859, 4440, 370, 3101128185], [1667, 2168, 13865, 115028, 4444, 370, 3108578325]]
private def ok_1619_0 : PLift (ch_1619_0.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_1 : List (List ℕ) := [[1669, 2167, 13848, 114616, 4446, 370, 3112303395], [1693, 2154, 13652, 109816, 4470, 372, 3157004235], [1697, 2152, 13620, 109042, 4474, 373, 3164454375, 4470], [1699, 2151, 13604, 108658, 4476, 373, 3168179445, 4470], [1709, 2146, 13524, 106764, 4486, 374, 3186804795], [1721, 2139, 13430, 104549, 4498, 375, 3209155215]]
private def ok_1619_1 : PLift (ch_1619_1.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_2 : List (List ℕ) := [[1723, 2138, 13414, 104185, 4500, 375, 3212880285], [1733, 2133, 13337, 102394, 4510, 376, 3231505635], [1741, 2129, 13276, 100991, 4518, 376, 3246405915], [1747, 2126, 13230, 99955, 4524, 377, 3257581125], [1753, 2123, 13185, 98933, 4530, 377, 3268756335], [1759, 2120, 13140, 97926, 4536, 378, 3279931545]]
private def ok_1619_2 : PLift (ch_1619_2.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_3 : List (List ℕ) := [[1777, 2112, 13007, 94983, 4554, 379, 3313457175], [1783, 2109, 12963, 94028, 4560, 380, 3324632385], [1787, 2107, 12934, 93399, 4564, 380, 3332082525], [1789, 2106, 12920, 93087, 4566, 380, 3335807595], [1801, 2101, 12834, 91240, 4578, 381, 3358158015], [1811, 2096, 12763, 89739, 4588, 382, 3376783365]]
private def ok_1619_3 : PLift (ch_1619_3.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_4 : List (List ℕ) := [[1823, 2091, 12679, 87980, 4600, 383, 3399133785], [1831, 2087, 12623, 86833, 4608, 384, 3414034065], [1847, 2080, 12514, 84599, 4624, 385, 3443834625], [1861, 2075, 12420, 82706, 4638, 386, 3469910115], [1867, 2072, 12380, 81912, 4644, 387, 3481085325], [1871, 2070, 12354, 81388, 4648, 387, 3488535465]]
private def ok_1619_4 : PLift (ch_1619_4.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_5 : List (List ℕ) := [[1873, 2070, 12341, 81128, 4650, 387, 3492260535], [1877, 2068, 12314, 80611, 4654, 388, 3499710675, 4650], [1879, 2067, 12301, 80354, 4656, 388, 3503435745, 4650], [1889, 2063, 12236, 79086, 4666, 389, 3522061095], [1901, 2058, 12159, 77599, 4678, 390, 3544411515], [1907, 2056, 12121, 76870, 4684, 390, 3555586725]]
private def ok_1619_5 : PLift (ch_1619_5.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_6 : List (List ℕ) := [[1913, 2054, 12083, 76150, 4690, 391, 3566761935], [1931, 2047, 11970, 74042, 4708, 392, 3600287565], [1933, 2046, 11958, 73813, 4710, 392, 3604012635], [1949, 2040, 11860, 72012, 4726, 394, 3633813195], [1951, 2039, 11847, 71791, 4728, 394, 3637538265], [1973, 2032, 11715, 69418, 4750, 396, 3678514035]]
private def ok_1619_6 : PLift (ch_1619_6.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_7 : List (List ℕ) := [[1979, 2029, 11680, 68789, 4756, 396, 3689689245], [1987, 2027, 11633, 67963, 4764, 397, 3704589525], [1993, 2025, 11598, 67351, 4770, 397, 3715764735], [1997, 2023, 11575, 66948, 4774, 398, 3723214875], [1999, 2023, 11563, 66747, 4776, 398, 3726939945], [2003, 2021, 11540, 66349, 6012, 501, 3734390085]]
private def ok_1619_7 : PLift (ch_1619_7.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def ch_1619_8 : List (List ℕ) := [[2011, 2018, 11494, 65561, 6015, 501, 3749290365]]
private def ok_1619_8 : PLift (ch_1619_8.all (certOK3 1619) = true) := ⟨by decide +kernel⟩
private def cs_1619 : List (List ℕ) := ch_1619_0 ++ ch_1619_1 ++ ch_1619_2 ++ ch_1619_3 ++ ch_1619_4 ++ ch_1619_5 ++ ch_1619_6 ++ ch_1619_7 ++ ch_1619_8
private def win_1619 : PLift (windowOK4 1619 1621 2015 (cs_1619.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1619 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1619,1,false)] (1619 + 2) 4 (10^21) :=
  linkG4_certs win_1619.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1619_0.down) (List.all_eq_true.mp ok_1619_1.down)) (List.all_eq_true.mp ok_1619_2.down)) (List.all_eq_true.mp ok_1619_3.down)) (List.all_eq_true.mp ok_1619_4.down)) (List.all_eq_true.mp ok_1619_5.down)) (List.all_eq_true.mp ok_1619_6.down)) (List.all_eq_true.mp ok_1619_7.down)) (List.all_eq_true.mp ok_1619_8.down))
private def ch_1621_0 : List (List ℕ) := [[1627, 2191, 14196, 123559, 4406, 367, 3037820379], [1637, 2185, 14110, 121311, 4416, 368, 3056468709], [1657, 2173, 13940, 116976, 4436, 370, 3093765369], [1663, 2169, 13889, 115716, 4442, 370, 3104954367, 4434], [1667, 2167, 13856, 114886, 4446, 370, 3112413699], [1669, 2166, 13839, 114474, 4448, 371, 3116143365]]
private def ok_1621_0 : PLift (ch_1621_0.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_1 : List (List ℕ) := [[1693, 2153, 13643, 109680, 4472, 373, 3160899357], [1697, 2151, 13611, 108907, 4476, 373, 3168358689, 4470], [1699, 2150, 13595, 108524, 4478, 373, 3172088355, 4470], [1709, 2144, 13516, 106632, 4488, 374, 3190736685], [1721, 2138, 13421, 104420, 4500, 375, 3213114681, 4494], [1723, 2137, 13406, 104057, 4502, 375, 3216844347, 4494]]
private def ok_1621_1 : PLift (ch_1621_1.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_2 : List (List ℕ) := [[1733, 2132, 13329, 102268, 4512, 376, 3235492677, 4506], [1741, 2128, 13267, 100866, 4520, 377, 3250411341], [1747, 2125, 13222, 99832, 4526, 377, 3261600339], [1753, 2122, 13177, 98811, 4532, 378, 3272789337], [1759, 2119, 13132, 97805, 4538, 378, 3283978335], [1777, 2111, 12999, 94866, 4556, 380, 3317545329]]
private def ok_1621_2 : PLift (ch_1621_2.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_3 : List (List ℕ) := [[1783, 2108, 12955, 93912, 4562, 380, 3328734327], [1787, 2106, 12926, 93284, 4566, 380, 3336193659], [1789, 2105, 12912, 92972, 4568, 381, 3339923325], [1801, 2099, 12826, 91128, 4580, 382, 3362301321], [1811, 2095, 12755, 89628, 4590, 382, 3380949651], [1823, 2090, 12671, 87872, 4602, 383, 3403327647]]
private def ok_1621_3 : PLift (ch_1621_3.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_4 : List (List ℕ) := [[1831, 2086, 12616, 86726, 4610, 384, 3418246311, 4602], [1847, 2079, 12506, 84494, 4626, 385, 3448083639], [1861, 2073, 12412, 82604, 4640, 387, 3474191301], [1867, 2071, 12373, 81811, 4646, 387, 3485380299, 4638], [1871, 2069, 12346, 81288, 4650, 387, 3492839631], [1873, 2068, 12333, 81028, 4652, 388, 3496569297]]
private def ok_1621_4 : PLift (ch_1621_4.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_5 : List (List ℕ) := [[1877, 2067, 12307, 80511, 4656, 388, 3504028629, 4650], [1879, 2066, 12294, 80255, 4658, 388, 3507758295, 4650], [1889, 2062, 12229, 78988, 4668, 389, 3526406625], [1901, 2057, 12151, 77504, 4680, 390, 3548784621, 4674], [1907, 2055, 12113, 76775, 4686, 390, 3559973619], [1913, 2053, 12075, 76056, 4692, 391, 3571162617, 4686]]
private def ok_1621_5 : PLift (ch_1621_5.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_6 : List (List ℕ) := [[1931, 2046, 11963, 73951, 4710, 392, 3604729611], [1933, 2045, 11950, 73722, 4712, 393, 3608459277], [1949, 2039, 11852, 71923, 4728, 394, 3638296605], [1951, 2038, 11840, 71702, 4730, 394, 3642026271, 4722], [1973, 2031, 11708, 69333, 4752, 396, 3683052597, 4746], [1979, 2028, 11673, 68704, 4758, 396, 3694241595]]
private def ok_1621_6 : PLift (ch_1621_6.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def ch_1621_7 : List (List ℕ) := [[1987, 2026, 11626, 67879, 4766, 397, 3709160259], [1993, 2024, 11591, 67268, 4772, 398, 3720349257], [1997, 2022, 11568, 66865, 4776, 398, 3727808589], [1999, 2022, 11556, 66665, 4778, 398, 3731538255], [2003, 2020, 11533, 66267, 4782, 398, 3738997587], [2011, 2017, 11487, 65480, 6021, 502, 3753916251, 4782]]
private def ok_1621_7 : PLift (ch_1621_7.all (certOK3 1621) = true) := ⟨by decide +kernel⟩
private def cs_1621 : List (List ℕ) := ch_1621_0 ++ ch_1621_1 ++ ch_1621_2 ++ ch_1621_3 ++ ch_1621_4 ++ ch_1621_5 ++ ch_1621_6 ++ ch_1621_7
private def win_1621 : PLift (windowOK4 1621 1623 2014 (cs_1621.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1621 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1621,1,false)] (1621 + 2) 4 (10^21) :=
  linkG4_certs win_1621.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1621_0.down) (List.all_eq_true.mp ok_1621_1.down)) (List.all_eq_true.mp ok_1621_2.down)) (List.all_eq_true.mp ok_1621_3.down)) (List.all_eq_true.mp ok_1621_4.down)) (List.all_eq_true.mp ok_1621_5.down)) (List.all_eq_true.mp ok_1621_6.down)) (List.all_eq_true.mp ok_1621_7.down))
private def ch_1627_0 : List (List ℕ) := [[1637, 2181, 14084, 120864, 4422, 368, 3067768011], [1657, 2169, 13914, 116545, 4442, 370, 3105202551], [1663, 2166, 13864, 115290, 4448, 371, 3116432913], [1667, 2164, 13830, 114463, 4452, 371, 3123919821], [1669, 2163, 13814, 114052, 4454, 371, 3127663275], [1693, 2149, 13618, 109276, 4478, 373, 3172584723]]
private def ok_1627_0 : PLift (ch_1627_0.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_1 : List (List ℕ) := [[1697, 2147, 13586, 108506, 4482, 373, 3180071631], [1699, 2146, 13570, 108124, 4484, 374, 3183815085], [1709, 2141, 13491, 106239, 4494, 374, 3202532355], [1721, 2135, 13397, 104034, 4506, 375, 3224993079], [1723, 2134, 13381, 103673, 4508, 376, 3228736533], [1733, 2129, 13304, 101891, 4518, 376, 3247453803]]
private def ok_1627_1 : PLift (ch_1627_1.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_2 : List (List ℕ) := [[1741, 2125, 13243, 100494, 4526, 377, 3262427619], [1747, 2122, 13197, 99464, 4532, 378, 3273657981], [1753, 2119, 13152, 98447, 4538, 378, 3284888343], [1759, 2116, 13107, 97444, 4544, 379, 3296118705], [1777, 2107, 12975, 94516, 4562, 380, 3329809791], [1783, 2104, 12931, 93566, 4568, 381, 3341040153]]
private def ok_1627_2 : PLift (ch_1627_2.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_3 : List (List ℕ) := [[1787, 2102, 12902, 92940, 4572, 381, 3348527061], [1789, 2102, 12888, 92629, 4574, 381, 3352270515], [1801, 2096, 12802, 90792, 4586, 382, 3374731239], [1811, 2092, 12731, 89298, 4596, 383, 3393448509], [1823, 2086, 12648, 87548, 4608, 384, 3415909233], [1831, 2083, 12592, 86406, 4616, 385, 3430883049]]
private def ok_1627_3 : PLift (ch_1627_3.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_4 : List (List ℕ) := [[1847, 2076, 12483, 84183, 4632, 386, 3460830681], [1861, 2070, 12389, 82299, 4646, 387, 3487034859], [1867, 2068, 12350, 81509, 4652, 388, 3498265221], [1871, 2066, 12323, 80988, 4656, 388, 3505752129], [1873, 2065, 12310, 80729, 4658, 388, 3509495583], [1877, 2064, 12284, 80215, 4662, 388, 3516982491]]
private def ok_1627_4 : PLift (ch_1627_4.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_5 : List (List ℕ) := [[1879, 2063, 12271, 79959, 4664, 389, 3520725945], [1889, 2059, 12206, 78697, 4674, 389, 3539443215], [1901, 2054, 12129, 77218, 4686, 390, 3561903939], [1907, 2052, 12091, 76492, 4692, 391, 3573134301, 4686], [1913, 2049, 12053, 75775, 4698, 391, 3584364663], [1931, 2043, 11941, 73678, 4716, 393, 3618055749]]
private def ok_1627_5 : PLift (ch_1627_5.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_6 : List (List ℕ) := [[1933, 2042, 11928, 73450, 4718, 393, 3621799203], [1949, 2036, 11830, 71658, 4734, 394, 3651746835], [1951, 2035, 11818, 71438, 4736, 395, 3655490289], [1973, 2027, 11687, 69077, 4758, 396, 3696668283], [1979, 2025, 11651, 68451, 4764, 397, 3707898645], [1987, 2023, 11604, 67629, 4772, 398, 3722872461]]
private def ok_1627_6 : PLift (ch_1627_6.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def ch_1627_7 : List (List ℕ) := [[1993, 2020, 11569, 67020, 4778, 398, 3734102823], [1997, 2019, 11546, 66619, 4782, 398, 3741589731], [1999, 2018, 11535, 66419, 4784, 399, 3745333185], [2003, 2017, 11512, 66022, 4788, 399, 3752820093], [2011, 2014, 11466, 65238, 6036, 503, 3767793909]]
private def ok_1627_7 : PLift (ch_1627_7.all (certOK3 1627) = true) := ⟨by decide +kernel⟩
private def cs_1627 : List (List ℕ) := ch_1627_0 ++ ch_1627_1 ++ ch_1627_2 ++ ch_1627_3 ++ ch_1627_4 ++ ch_1627_5 ++ ch_1627_6 ++ ch_1627_7
private def win_1627 : PLift (windowOK4 1627 1629 2012 (cs_1627.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1627 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1627,1,false)] (1627 + 2) 4 (10^21) :=
  linkG4_certs win_1627.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1627_0.down) (List.all_eq_true.mp ok_1627_1.down)) (List.all_eq_true.mp ok_1627_2.down)) (List.all_eq_true.mp ok_1627_3.down)) (List.all_eq_true.mp ok_1627_4.down)) (List.all_eq_true.mp ok_1627_5.down)) (List.all_eq_true.mp ok_1627_6.down)) (List.all_eq_true.mp ok_1627_7.down))
private def ch_1637_0 : List (List ℕ) := [[1657, 2163, 13871, 115833, 4452, 371, 3124264521], [1663, 2160, 13821, 114585, 4458, 371, 3135563823], [1667, 2158, 13788, 113763, 4462, 372, 3143096691], [1669, 2157, 13772, 113355, 4464, 372, 3146863125], [1693, 2144, 13576, 108608, 4488, 374, 3192060333], [1697, 2141, 13545, 107843, 4492, 374, 3199593201]]
private def ok_1637_0 : PLift (ch_1637_0.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_1 : List (List ℕ) := [[1699, 2140, 13529, 107463, 4494, 374, 3203359635], [1709, 2135, 13449, 105590, 4504, 375, 3222191805], [1721, 2129, 13356, 103399, 4516, 376, 3244790409], [1723, 2128, 13340, 103040, 4518, 376, 3248556843], [1733, 2123, 13263, 101268, 4528, 377, 3267389013], [1741, 2119, 13202, 99880, 4536, 378, 3282454749]]
private def ok_1637_1 : PLift (ch_1637_1.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_2 : List (List ℕ) := [[1747, 2116, 13157, 98856, 4542, 378, 3293754051], [1753, 2113, 13112, 97845, 4548, 379, 3305053353], [1759, 2110, 13067, 96849, 4554, 379, 3316352655], [1777, 2102, 12935, 93939, 4572, 381, 3350250561], [1783, 2099, 12892, 92995, 4578, 381, 3361549863], [1787, 2097, 12863, 92372, 4582, 382, 3369082731, 4578]]
private def ok_1637_2 : PLift (ch_1637_2.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_3 : List (List ℕ) := [[1789, 2096, 12848, 92063, 4584, 382, 3372849165], [1801, 2091, 12763, 90237, 4596, 383, 3395447769], [1811, 2086, 12692, 88752, 4606, 384, 3414279939], [1823, 2081, 12609, 87013, 4618, 385, 3436878543], [1831, 2077, 12554, 85879, 4626, 385, 3451944279], [1847, 2071, 12445, 83668, 4642, 387, 3482075751]]
private def ok_1637_3 : PLift (ch_1637_3.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_4 : List (List ℕ) := [[1861, 2065, 12352, 81796, 4656, 388, 3508440789], [1867, 2062, 12312, 81011, 4662, 388, 3519740091], [1871, 2061, 12286, 80493, 4666, 389, 3527272959], [1873, 2060, 12272, 80236, 4668, 389, 3531039393], [1877, 2058, 12246, 79725, 4672, 389, 3538572261], [1879, 2057, 12233, 79471, 4674, 389, 3542338695]]
private def ok_1637_4 : PLift (ch_1637_4.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_5 : List (List ℕ) := [[1889, 2054, 12169, 78216, 4684, 390, 3561170865], [1901, 2049, 12092, 76746, 4696, 391, 3583769469], [1907, 2047, 12054, 76025, 4702, 392, 3595068771], [1913, 2044, 12016, 75312, 4708, 392, 3606368073], [1931, 2037, 11904, 73228, 4726, 394, 3640265979], [1933, 2037, 11892, 73001, 4728, 394, 3644032413]]
private def ok_1637_5 : PLift (ch_1637_5.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_6 : List (List ℕ) := [[1949, 2031, 11794, 71220, 4744, 395, 3674163885], [1951, 2030, 11782, 71001, 4746, 395, 3677930319], [1973, 2022, 11651, 68655, 4768, 397, 3719361093], [1979, 2020, 11616, 68033, 4774, 398, 3730660395], [1987, 2017, 11569, 67215, 4782, 398, 3745726131], [1993, 2015, 11534, 66611, 4788, 399, 3757025433]]
private def ok_1637_6 : PLift (ch_1637_6.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def ch_1637_7 : List (List ℕ) := [[1997, 2014, 11511, 66212, 4792, 399, 3764558301], [1999, 2013, 11499, 66013, 4794, 399, 3768324735], [2003, 2012, 11476, 65619, 4798, 400, 3775857603]]
private def ok_1637_7 : PLift (ch_1637_7.all (certOK3 1637) = true) := ⟨by decide +kernel⟩
private def cs_1637 : List (List ℕ) := ch_1637_0 ++ ch_1637_1 ++ ch_1637_2 ++ ch_1637_3 ++ ch_1637_4 ++ ch_1637_5 ++ ch_1637_6 ++ ch_1637_7
private def win_1637 : PLift (windowOK4 1637 1639 2008 (cs_1637.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1637 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1637,1,false)] (1637 + 2) 4 (10^21) :=
  linkG4_certs win_1637.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1637_0.down) (List.all_eq_true.mp ok_1637_1.down)) (List.all_eq_true.mp ok_1637_2.down)) (List.all_eq_true.mp ok_1637_3.down)) (List.all_eq_true.mp ok_1637_4.down)) (List.all_eq_true.mp ok_1637_5.down)) (List.all_eq_true.mp ok_1637_6.down)) (List.all_eq_true.mp ok_1637_7.down))
private def ch_1657_0 : List (List ℕ) := [[1667, 2146, 13705, 112390, 4482, 373, 3181450431, 2814], [1669, 2145, 13688, 111987, 4484, 374, 3185262825], [1693, 2132, 13494, 107297, 4508, 376, 3231011553], [1697, 2130, 13463, 106541, 4512, 376, 3238636341, 4506], [1699, 2129, 13447, 106166, 4514, 376, 3242448735], [1709, 2124, 13368, 104315, 4524, 377, 3261510705]]
private def ok_1657_0 : PLift (ch_1657_0.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def ch_1657_1 : List (List ℕ) := [[1721, 2118, 13275, 102151, 4536, 378, 3284385069], [1723, 2117, 13259, 101796, 4538, 378, 3288197463, 4530], [1733, 2112, 13183, 100046, 4548, 379, 3307259433, 4542], [1741, 2108, 13122, 98675, 4556, 380, 3322509009], [1747, 2105, 13077, 97663, 4562, 380, 3333946191], [1753, 2102, 13033, 96664, 4568, 381, 3345383373]]
private def ok_1657_1 : PLift (ch_1657_1.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def ch_1657_2 : List (List ℕ) := [[1759, 2099, 12988, 95680, 4574, 381, 3356820555], [1777, 2091, 12857, 92805, 4592, 383, 3391132101], [1783, 2088, 12814, 91872, 4598, 383, 3402569283], [1787, 2086, 12785, 91257, 4602, 383, 3410194071], [1789, 2085, 12771, 90952, 4604, 384, 3414006465], [1801, 2080, 12686, 89148, 4616, 385, 3436880829]]
private def ok_1657_2 : PLift (ch_1657_2.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def ch_1657_3 : List (List ℕ) := [[1811, 2075, 12616, 87681, 4626, 385, 3455942799], [1823, 2070, 12533, 85963, 4638, 386, 3478817163], [1831, 2067, 12478, 84842, 4646, 387, 3494066739, 4638], [1847, 2060, 12370, 82659, 4662, 388, 3524565891], [1861, 2054, 12277, 80809, 4676, 390, 3551252649], [1867, 2052, 12237, 80033, 4682, 390, 3562689831, 4674]]
private def ok_1657_3 : PLift (ch_1657_3.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def ch_1657_4 : List (List ℕ) := [[1871, 2050, 12211, 79522, 4686, 390, 3570314619], [1873, 2050, 12198, 79267, 4688, 391, 3574127013], [1877, 2048, 12172, 78762, 4692, 391, 3581751801, 4686], [1879, 2047, 12159, 78511, 4694, 391, 3585564195], [1889, 2043, 12095, 77272, 4704, 392, 3604626165], [1901, 2039, 12019, 75820, 4716, 393, 3627500529, 4710]]
private def ok_1657_4 : PLift (ch_1657_4.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def ch_1657_5 : List (List ℕ) := [[1907, 2036, 11981, 75107, 4722, 393, 3638937711], [1913, 2034, 11943, 74403, 4728, 394, 3650374893], [1931, 2027, 11832, 72344, 4746, 395, 3684686439], [1933, 2027, 11820, 72120, 4748, 396, 3688498833], [1949, 2021, 11723, 70360, 4764, 397, 3718997985], [1951, 2020, 11711, 70144, 4766, 397, 3722810379, 4758]]
private def ok_1657_5 : PLift (ch_1657_5.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def ch_1657_6 : List (List ℕ) := [[1973, 2012, 11580, 67826, 4788, 399, 3764746713], [1979, 2010, 11545, 67212, 4794, 399, 3776183895], [1987, 2007, 11499, 66404, 4802, 400, 3791433471], [1993, 2005, 11464, 65807, 4808, 401, 3802870653], [1997, 2004, 11441, 65413, 4812, 401, 3810495441], [1999, 2003, 11430, 65217, 4814, 401, 3814307835]]
private def ok_1657_6 : PLift (ch_1657_6.all (certOK3 1657) = true) := ⟨by decide +kernel⟩
private def cs_1657 : List (List ℕ) := ch_1657_0 ++ ch_1657_1 ++ ch_1657_2 ++ ch_1657_3 ++ ch_1657_4 ++ ch_1657_5 ++ ch_1657_6
private def win_1657 : PLift (windowOK4 1657 1659 2001 (1663 :: cs_1657.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1657 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1657,1,false)] (1657 + 2) 4 (10^21) :=
  linkG4_certs_cons win_1657.down (boxG3E ok1657_1663C.down eq1657_1663) (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1657_0.down) (List.all_eq_true.mp ok_1657_1.down)) (List.all_eq_true.mp ok_1657_2.down)) (List.all_eq_true.mp ok_1657_3.down)) (List.all_eq_true.mp ok_1657_4.down)) (List.all_eq_true.mp ok_1657_5.down)) (List.all_eq_true.mp ok_1657_6.down))
private def ch_1663_0 : List (List ℕ) := [[1667, 2143, 13680, 111985, 4488, 374, 3192956553, 2814], [1669, 2142, 13664, 111583, 4490, 374, 3196782735], [1693, 2129, 13470, 106910, 4514, 376, 3242696919], [1697, 2127, 13438, 106157, 4518, 376, 3250349283], [1699, 2126, 13422, 105783, 4520, 377, 3254175465], [1709, 2121, 13344, 103939, 4530, 377, 3273306375]]
private def ok_1663_0 : PLift (ch_1663_0.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def ch_1663_1 : List (List ℕ) := [[1721, 2115, 13251, 101782, 4542, 378, 3296263467], [1723, 2114, 13236, 101429, 4544, 379, 3300089649], [1733, 2109, 13159, 99685, 4554, 379, 3319220559], [1741, 2105, 13099, 98319, 4562, 380, 3334525287], [1747, 2102, 13054, 97310, 4568, 381, 3346003833], [1753, 2099, 13009, 96316, 4574, 381, 3357482379, 4566]]
private def ok_1663_1 : PLift (ch_1663_1.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def ch_1663_2 : List (List ℕ) := [[1759, 2096, 12965, 95335, 4580, 382, 3368960925], [1777, 2088, 12834, 92470, 4598, 383, 3403396563], [1783, 2085, 12790, 91541, 4604, 384, 3414875109], [1787, 2083, 12762, 90928, 4608, 384, 3422527473, 4602], [1789, 2082, 12748, 90624, 4610, 384, 3426353655], [1801, 2077, 12663, 88826, 4622, 385, 3449310747, 4614]]
private def ok_1663_2 : PLift (ch_1663_2.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def ch_1663_3 : List (List ℕ) := [[1811, 2072, 12593, 87365, 4632, 386, 3468441657], [1823, 2067, 12510, 85653, 4644, 387, 3491398749, 4638], [1831, 2064, 12455, 84536, 4652, 388, 3506703477], [1847, 2057, 12347, 82360, 4668, 389, 3537312933], [1861, 2051, 12255, 80518, 4682, 390, 3564096207], [1867, 2049, 12215, 79745, 4688, 391, 3575574753]]
private def ok_1663_3 : PLift (ch_1663_3.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def ch_1663_4 : List (List ℕ) := [[1871, 2047, 12189, 79235, 4692, 391, 3583227117, 4686], [1873, 2046, 12176, 78981, 4694, 391, 3587053299, 4686], [1877, 2045, 12150, 78478, 4698, 391, 3594705663], [1879, 2044, 12137, 78228, 4700, 392, 3598531845], [1889, 2040, 12073, 76994, 4710, 392, 3617662755], [1901, 2036, 11997, 75546, 4722, 393, 3640619847]]
private def ok_1663_4 : PLift (ch_1663_4.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def ch_1663_5 : List (List ℕ) := [[1907, 2033, 11959, 74836, 4728, 394, 3652098393, 4722], [1913, 2031, 11922, 74135, 4734, 394, 3663576939], [1931, 2024, 11811, 72083, 4752, 396, 3698012577, 4746], [1933, 2024, 11798, 71860, 4754, 396, 3701838759, 4746], [1949, 2018, 11702, 70106, 4770, 397, 3732448215], [1951, 2017, 11690, 69891, 4772, 398, 3736274397]]
private def ok_1663_5 : PLift (ch_1663_5.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def ch_1663_6 : List (List ℕ) := [[1973, 2009, 11559, 67582, 4794, 399, 3778362399], [1979, 2007, 11524, 66969, 4800, 400, 3789840945], [1987, 2005, 11478, 66165, 4808, 401, 3805145673], [1993, 2002, 11443, 65569, 4814, 401, 3816624219], [1997, 2001, 11421, 65177, 4818, 401, 3824276583]]
private def ok_1663_6 : PLift (ch_1663_6.all (certOK3 1663) = true) := ⟨by decide +kernel⟩
private def cs_1663 : List (List ℕ) := ch_1663_0 ++ ch_1663_1 ++ ch_1663_2 ++ ch_1663_3 ++ ch_1663_4 ++ ch_1663_5 ++ ch_1663_6
private def win_1663 : PLift (windowOK4 1663 1665 1999 (cs_1663.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1663 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1663,1,false)] (1663 + 2) 4 (10^21) :=
  linkG4_certs win_1663.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1663_0.down) (List.all_eq_true.mp ok_1663_1.down)) (List.all_eq_true.mp ok_1663_2.down)) (List.all_eq_true.mp ok_1663_3.down)) (List.all_eq_true.mp ok_1663_4.down)) (List.all_eq_true.mp ok_1663_5.down)) (List.all_eq_true.mp ok_1663_6.down))
private def ch_1667_0 : List (List ℕ) := [[1669, 2140, 13647, 111315, 6159, 513, 3204462675], [1693, 2127, 13454, 106654, 4518, 376, 3250487163], [1697, 2125, 13422, 105902, 4522, 377, 3258157911], [1699, 2124, 13406, 105529, 4524, 377, 3261993285], [1709, 2119, 13328, 103690, 4534, 378, 3281170155, 4530], [1721, 2112, 13235, 101538, 4546, 379, 3304182399]]
private def ok_1667_0 : PLift (ch_1667_0.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def ch_1667_1 : List (List ℕ) := [[1723, 2111, 13220, 101185, 4548, 379, 3308017773, 4542], [1733, 2106, 13143, 99446, 4558, 380, 3327194643], [1741, 2103, 13083, 98083, 4566, 380, 3342536139], [1747, 2100, 13038, 97077, 4572, 381, 3354042261, 4566], [1753, 2097, 12994, 96085, 4578, 381, 3365548383], [1759, 2094, 12949, 95106, 4584, 382, 3377054505]]
private def ok_1667_1 : PLift (ch_1667_1.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def ch_1667_2 : List (List ℕ) := [[1777, 2085, 12818, 92248, 4602, 383, 3411572871], [1783, 2083, 12775, 91321, 4608, 384, 3423078993, 4602], [1787, 2081, 12746, 90710, 4612, 384, 3430749741], [1789, 2080, 12732, 90406, 4614, 384, 3434585115], [1801, 2075, 12647, 88613, 4626, 385, 3457597359], [1811, 2070, 12578, 87155, 4636, 386, 3476774229]]
private def ok_1667_2 : PLift (ch_1667_2.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def ch_1667_3 : List (List ℕ) := [[1823, 2065, 12495, 85447, 4648, 387, 3499786473], [1831, 2062, 12440, 84333, 4656, 388, 3515127969, 4650], [1847, 2055, 12333, 82163, 4672, 389, 3545810961], [1861, 2049, 12240, 80324, 4686, 390, 3572658579], [1867, 2047, 12201, 79553, 4692, 391, 3584164701, 4686], [1871, 2045, 12175, 79045, 4696, 391, 3591835449]]
private def ok_1667_3 : PLift (ch_1667_3.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def ch_1667_4 : List (List ℕ) := [[1873, 2044, 12162, 78792, 4698, 391, 3595670823], [1877, 2043, 12136, 78290, 4702, 392, 3603341571], [1879, 2042, 12123, 78040, 4704, 392, 3607176945], [1889, 2038, 12059, 76809, 4714, 393, 3626353815], [1901, 2034, 11983, 75365, 4726, 394, 3649366059, 4722], [1907, 2031, 11945, 74657, 4732, 394, 3660872181]]
private def ok_1667_4 : PLift (ch_1667_4.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def ch_1667_5 : List (List ℕ) := [[1913, 2029, 11907, 73957, 4738, 395, 3672378303], [1931, 2022, 11796, 71910, 4756, 396, 3706896669], [1933, 2022, 11784, 71687, 4758, 396, 3710732043], [1949, 2016, 11688, 69938, 4774, 398, 3741415035], [1951, 2015, 11676, 69724, 4776, 398, 3745250409], [1973, 2007, 11546, 67419, 4798, 400, 3787439523]]
private def ok_1667_5 : PLift (ch_1667_5.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def ch_1667_6 : List (List ℕ) := [[1979, 2005, 11511, 66809, 4804, 400, 3798945645], [1987, 2003, 11464, 66006, 4812, 401, 3814287141], [1993, 2001, 11430, 65412, 4818, 401, 3825793263]]
private def ok_1667_6 : PLift (ch_1667_6.all (certOK3 1667) = true) := ⟨by decide +kernel⟩
private def cs_1667 : List (List ℕ) := ch_1667_0 ++ ch_1667_1 ++ ch_1667_2 ++ ch_1667_3 ++ ch_1667_4 ++ ch_1667_5 ++ ch_1667_6
private def win_1667 : PLift (windowOK4 1667 1669 1997 (cs_1667.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1667 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1667,1,false)] (1667 + 2) 4 (10^21) :=
  linkG4_certs win_1667.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1667_0.down) (List.all_eq_true.mp ok_1667_1.down)) (List.all_eq_true.mp ok_1667_2.down)) (List.all_eq_true.mp ok_1667_3.down)) (List.all_eq_true.mp ok_1667_4.down)) (List.all_eq_true.mp ok_1667_5.down)) (List.all_eq_true.mp ok_1667_6.down))
private def ch_1669_0 : List (List ℕ) := [[1693, 2126, 13446, 106526, 4520, 377, 3254382285], [1697, 2124, 13414, 105775, 4524, 377, 3262062225], [1699, 2123, 13398, 105403, 4526, 377, 3265902195], [1709, 2117, 13320, 103565, 4536, 378, 3285102045, 4530], [1721, 2111, 13227, 101416, 4548, 379, 3308141865], [1723, 2110, 13212, 101064, 4550, 379, 3311981835]]
private def ok_1669_0 : PLift (ch_1669_0.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def ch_1669_1 : List (List ℕ) := [[1733, 2105, 13136, 99327, 4560, 380, 3331181685], [1741, 2101, 13075, 97965, 4568, 381, 3346541565], [1747, 2099, 13030, 96961, 4574, 381, 3358061475], [1753, 2096, 12986, 95969, 4580, 382, 3369581385], [1759, 2093, 12942, 94992, 4586, 382, 3381101295], [1777, 2084, 12811, 92138, 4604, 384, 3415661025]]
private def ok_1669_1 : PLift (ch_1669_1.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def ch_1669_2 : List (List ℕ) := [[1783, 2082, 12767, 91212, 4610, 384, 3427180935], [1787, 2080, 12739, 90601, 4614, 384, 3434860875], [1789, 2079, 12725, 90298, 4616, 385, 3438700845], [1801, 2074, 12640, 88507, 4628, 386, 3461740665], [1811, 2069, 12570, 87051, 4638, 386, 3480940515], [1823, 2064, 12487, 85345, 4650, 387, 3503980335]]
private def ok_1669_2 : PLift (ch_1669_2.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def ch_1669_3 : List (List ℕ) := [[1831, 2061, 12433, 84232, 4658, 388, 3519340215, 4650], [1847, 2054, 12325, 82064, 4674, 389, 3550059975], [1861, 2048, 12233, 80228, 4688, 391, 3576939765], [1867, 2046, 12193, 79458, 4694, 391, 3588459675], [1871, 2044, 12167, 78950, 4698, 391, 3596139615], [1873, 2043, 12154, 78698, 4700, 392, 3599979585]]
private def ok_1669_3 : PLift (ch_1669_3.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def ch_1669_4 : List (List ℕ) := [[1877, 2042, 12128, 78196, 4704, 392, 3607659525], [1879, 2041, 12115, 77947, 4706, 392, 3611499495], [1889, 2037, 12051, 76717, 4716, 393, 3630699345], [1901, 2033, 11975, 75275, 4728, 394, 3653739165], [1907, 2030, 11938, 74567, 4734, 394, 3665259075], [1913, 2028, 11900, 73868, 4740, 395, 3676778985]]
private def ok_1669_4 : PLift (ch_1669_4.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def ch_1669_5 : List (List ℕ) := [[1931, 2021, 11789, 71824, 4758, 396, 3711338715], [1933, 2021, 11777, 71602, 4760, 397, 3715178685], [1949, 2015, 11681, 69854, 4776, 398, 3745898445], [1951, 2014, 11669, 69640, 4778, 398, 3749738415], [1973, 2006, 11539, 67339, 4800, 400, 3791978085], [1979, 2004, 11504, 66729, 4806, 400, 3803497995]]
private def ok_1669_5 : PLift (ch_1669_5.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def ch_1669_6 : List (List ℕ) := [[1987, 2002, 11457, 65927, 4814, 401, 3818857875], [1993, 2000, 11423, 65334, 4820, 402, 3830377785]]
private def ok_1669_6 : PLift (ch_1669_6.all (certOK3 1669) = true) := ⟨by decide +kernel⟩
private def cs_1669 : List (List ℕ) := ch_1669_0 ++ ch_1669_1 ++ ch_1669_2 ++ ch_1669_3 ++ ch_1669_4 ++ ch_1669_5 ++ ch_1669_6
private def win_1669 : PLift (windowOK4 1669 1671 1997 (cs_1669.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1669 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1669,1,false)] (1669 + 2) 4 (10^21) :=
  linkG4_certs win_1669.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1669_0.down) (List.all_eq_true.mp ok_1669_1.down)) (List.all_eq_true.mp ok_1669_2.down)) (List.all_eq_true.mp ok_1669_3.down)) (List.all_eq_true.mp ok_1669_4.down)) (List.all_eq_true.mp ok_1669_5.down)) (List.all_eq_true.mp ok_1669_6.down))
private def ch_1693_0 : List (List ℕ) := [[1697, 2111, 13319, 104276, 4548, 379, 3308913993], [1699, 2110, 13303, 103908, 4550, 379, 3312809115], [1709, 2105, 13225, 102097, 4560, 380, 3332284725], [1721, 2099, 13133, 99979, 4572, 381, 3355655457], [1723, 2098, 13118, 99631, 4574, 381, 3359550579], [1733, 2093, 13042, 97919, 4584, 382, 3379026189]]
private def ok_1693_0 : PLift (ch_1693_0.all (certOK3 1693) = true) := ⟨by decide +kernel⟩
private def ch_1693_1 : List (List ℕ) := [[1741, 2089, 12982, 96577, 4592, 383, 3394606677], [1747, 2086, 12938, 95586, 4598, 383, 3406292043], [1753, 2083, 12893, 94609, 4604, 384, 3417977409], [1759, 2080, 12849, 93645, 4610, 384, 3429662775], [1777, 2072, 12719, 90831, 4628, 386, 3464718873], [1783, 2069, 12677, 89919, 4634, 386, 3476404239]]
private def ok_1693_1 : PLift (ch_1693_1.all (certOK3 1693) = true) := ⟨by decide +kernel⟩
private def ch_1693_2 : List (List ℕ) := [[1787, 2068, 12648, 89317, 4638, 386, 3484194483], [1789, 2067, 12634, 89018, 4640, 387, 3488089605], [1801, 2062, 12550, 87252, 4652, 388, 3511460337], [1811, 2057, 12481, 85816, 4662, 388, 3530935947], [1823, 2052, 12399, 84135, 4674, 389, 3554306679], [1831, 2049, 12344, 83038, 4682, 390, 3569887167]]
private def ok_1693_2 : PLift (ch_1693_2.all (certOK3 1693) = true) := ⟨by decide +kernel⟩
private def ch_1693_3 : List (List ℕ) := [[1847, 2042, 12238, 80901, 4698, 391, 3601048143], [1861, 2036, 12146, 79091, 4712, 393, 3628313997], [1867, 2034, 12107, 78331, 4718, 393, 3639999363], [1871, 2032, 12081, 77831, 4722, 393, 3647789607], [1873, 2032, 12068, 77582, 4724, 394, 3651684729], [1877, 2030, 12042, 77088, 4728, 394, 3659474973]]
private def ok_1693_3 : PLift (ch_1693_3.all (certOK3 1693) = true) := ⟨by decide +kernel⟩
private def ch_1693_4 : List (List ℕ) := [[1879, 2029, 12029, 76842, 4730, 394, 3663370095], [1889, 2025, 11966, 75629, 4740, 395, 3682845705], [1901, 2021, 11890, 74208, 4752, 396, 3706216437], [1907, 2019, 11853, 73510, 4758, 396, 3717901803], [1913, 2016, 11816, 72821, 4764, 397, 3729587169], [1931, 2010, 11706, 70806, 4782, 398, 3764643267]]
private def ok_1693_4 : PLift (ch_1693_4.all (certOK3 1693) = true) := ⟨by decide +kernel⟩
private def ch_1693_5 : List (List ℕ) := [[1933, 2009, 11693, 70587, 4784, 399, 3768538389], [1949, 2003, 11598, 68864, 4800, 400, 3799699365], [1951, 2003, 11586, 68653, 4802, 400, 3803594487], [1973, 1995, 11457, 66384, 4824, 402, 3846440829], [1979, 1993, 11422, 65783, 4830, 402, 3858126195], [1987, 1990, 11376, 64992, 4838, 403, 3873706683]]
private def ok_1693_5 : PLift (ch_1693_5.all (certOK3 1693) = true) := ⟨by decide +kernel⟩
private def cs_1693 : List (List ℕ) := ch_1693_0 ++ ch_1693_1 ++ ch_1693_2 ++ ch_1693_3 ++ ch_1693_4 ++ ch_1693_5
private def win_1693 : PLift (windowOK4 1693 1695 1988 (cs_1693.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1693 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1693,1,false)] (1693 + 2) 4 (10^21) :=
  linkG4_certs win_1693.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1693_0.down) (List.all_eq_true.mp ok_1693_1.down)) (List.all_eq_true.mp ok_1693_2.down)) (List.all_eq_true.mp ok_1693_3.down)) (List.all_eq_true.mp ok_1693_4.down)) (List.all_eq_true.mp ok_1693_5.down))
private def ch_1697_0 : List (List ℕ) := [[1699, 2108, 13287, 103664, 6249, 521, 3320626935, 2850], [1709, 2103, 13210, 101857, 4564, 380, 3340148505], [1721, 2097, 13118, 99743, 4576, 381, 3363574389], [1723, 2096, 13102, 99397, 4578, 381, 3367478703], [1733, 2091, 13027, 97688, 4588, 382, 3387000273], [1741, 2087, 12967, 96349, 4596, 383, 3402617529]]
private def ok_1697_0 : PLift (ch_1697_0.all (certOK3 1697) = true) := ⟨by decide +kernel⟩
private def ch_1697_1 : List (List ℕ) := [[1747, 2084, 12922, 95361, 4602, 383, 3414330471], [1753, 2081, 12878, 94386, 4608, 384, 3426043413, 4602], [1759, 2078, 12834, 93425, 4614, 384, 3437756355], [1777, 2070, 12704, 90617, 4632, 386, 3472895181], [1783, 2068, 12662, 89707, 4638, 386, 3484608123], [1787, 2066, 12633, 89106, 4642, 387, 3492416751, 4638]]
private def ok_1697_1 : PLift (ch_1697_1.all (certOK3 1697) = true) := ⟨by decide +kernel⟩
private def ch_1697_2 : List (List ℕ) := [[1789, 2065, 12619, 88808, 4644, 387, 3496321065], [1801, 2060, 12535, 87047, 4656, 388, 3519746949, 4650], [1811, 2055, 12466, 85614, 4666, 389, 3539268519], [1823, 2050, 12384, 83936, 4678, 390, 3562694403, 4674], [1831, 2047, 12330, 82842, 4686, 390, 3578311659], [1847, 2040, 12223, 80710, 4702, 392, 3609546171]]
private def ok_1697_2 : PLift (ch_1697_2.all (certOK3 1697) = true) := ⟨by decide +kernel⟩
private def ch_1697_3 : List (List ℕ) := [[1861, 2034, 12131, 78904, 4716, 393, 3636876369], [1867, 2032, 12092, 78147, 4722, 393, 3648589311], [1871, 2031, 12066, 77647, 4726, 394, 3656397939, 4722], [1873, 2030, 12054, 77399, 4728, 394, 3660302253, 4722], [1877, 2028, 12028, 76906, 4732, 394, 3668110881], [1879, 2027, 12015, 76661, 4734, 394, 3672015195]]
private def ok_1697_3 : PLift (ch_1697_3.all (certOK3 1697) = true) := ⟨by decide +kernel⟩
private def ch_1697_4 : List (List ℕ) := [[1889, 2024, 11952, 75451, 4744, 395, 3691536765], [1901, 2019, 11876, 74033, 4756, 396, 3714962649], [1907, 2017, 11839, 73337, 4762, 397, 3726675591, 4758], [1913, 2015, 11802, 72650, 4768, 397, 3738388533], [1931, 2008, 11692, 70639, 4786, 399, 3773527359], [1933, 2007, 11680, 70420, 4788, 399, 3777431673, 4782]]
private def ok_1697_4 : PLift (ch_1697_4.all (certOK3 1697) = true) := ⟨by decide +kernel⟩
private def ch_1697_5 : List (List ℕ) := [[1949, 2002, 11584, 68702, 4804, 400, 3808666185], [1951, 2001, 11572, 68491, 4806, 400, 3812570499], [1973, 1993, 11443, 66228, 4828, 402, 3855517953], [1979, 1991, 11408, 65628, 4834, 403, 3867230895]]
private def ok_1697_5 : PLift (ch_1697_5.all (certOK3 1697) = true) := ⟨by decide +kernel⟩
private def cs_1697 : List (List ℕ) := ch_1697_0 ++ ch_1697_1 ++ ch_1697_2 ++ ch_1697_3 ++ ch_1697_4 ++ ch_1697_5
private def win_1697 : PLift (windowOK4 1697 1699 1987 (cs_1697.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1697 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1697,1,false)] (1697 + 2) 4 (10^21) :=
  linkG4_certs win_1697.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1697_0.down) (List.all_eq_true.mp ok_1697_1.down)) (List.all_eq_true.mp ok_1697_2.down)) (List.all_eq_true.mp ok_1697_3.down)) (List.all_eq_true.mp ok_1697_4.down)) (List.all_eq_true.mp ok_1697_5.down))
private def ch_1699_0 : List (List ℕ) := [[1709, 2102, 13202, 101737, 4566, 380, 3344080395], [1721, 2096, 13110, 99626, 4578, 381, 3367533855], [1723, 2095, 13095, 99280, 4580, 382, 3371442765], [1733, 2090, 13019, 97573, 4590, 382, 3390987315], [1741, 2086, 12959, 96235, 4598, 383, 3406622955], [1747, 2083, 12915, 95248, 4604, 384, 3418349685]]
private def ok_1699_0 : PLift (ch_1699_0.all (certOK3 1699) = true) := ⟨by decide +kernel⟩
private def ch_1699_1 : List (List ℕ) := [[1753, 2080, 12871, 94275, 4610, 384, 3430076415], [1759, 2077, 12827, 93315, 4616, 385, 3441803145], [1777, 2069, 12697, 90511, 4634, 386, 3476983335], [1783, 2067, 12654, 89601, 4640, 387, 3488710065], [1787, 2065, 12626, 89001, 4644, 387, 3496527885], [1789, 2064, 12612, 88704, 4646, 387, 3500436795]]
private def ok_1699_1 : PLift (ch_1699_1.all (certOK3 1699) = true) := ⟨by decide +kernel⟩
private def ch_1699_2 : List (List ℕ) := [[1801, 2059, 12528, 86944, 4658, 388, 3523890255, 4650], [1811, 2054, 12459, 85513, 4668, 389, 3543434805], [1823, 2049, 12377, 83838, 4680, 390, 3566888265], [1831, 2046, 12323, 82745, 4688, 391, 3582523905], [1847, 2039, 12216, 80615, 4704, 392, 3613795185], [1861, 2034, 12124, 78811, 4718, 393, 3641157555]]
private def ok_1699_2 : PLift (ch_1699_2.all (certOK3 1699) = true) := ⟨by decide +kernel⟩
private def ch_1699_3 : List (List ℕ) := [[1867, 2031, 12085, 78055, 4724, 394, 3652884285], [1871, 2030, 12059, 77556, 4728, 394, 3660702105], [1873, 2029, 12046, 77308, 4730, 394, 3664611015], [1877, 2027, 12021, 76815, 4734, 394, 3672428835], [1879, 2026, 12008, 76571, 4736, 395, 3676337745], [1889, 2023, 11945, 75362, 4746, 395, 3695882295]]
private def ok_1699_3 : PLift (ch_1699_3.all (certOK3 1699) = true) := ⟨by decide +kernel⟩
private def ch_1699_4 : List (List ℕ) := [[1901, 2018, 11869, 73945, 4758, 396, 3719335755], [1907, 2016, 11832, 73250, 4764, 397, 3731062485], [1913, 2014, 11795, 72564, 4770, 397, 3742789215], [1931, 2007, 11685, 70556, 4788, 399, 3777969405], [1933, 2006, 11673, 70337, 4790, 399, 3781878315], [1949, 2001, 11577, 68621, 4806, 400, 3813149595]]
private def ok_1699_4 : PLift (ch_1699_4.all (certOK3 1699) = true) := ⟨by decide +kernel⟩
private def ch_1699_5 : List (List ℕ) := [[1951, 2000, 11565, 68410, 4808, 401, 3817058505], [1973, 1992, 11436, 66150, 4830, 402, 3860056515], [1979, 1990, 11402, 65550, 4836, 403, 3871783245]]
private def ok_1699_5 : PLift (ch_1699_5.all (certOK3 1699) = true) := ⟨by decide +kernel⟩
private def cs_1699 : List (List ℕ) := ch_1699_0 ++ ch_1699_1 ++ ch_1699_2 ++ ch_1699_3 ++ ch_1699_4 ++ ch_1699_5
private def win_1699 : PLift (windowOK4 1699 1701 1986 (cs_1699.map (fun c => c.getD 0 0)) = true) := ⟨by decide +kernel⟩
private lemma chain1699 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1699,1,false)] (1699 + 2) 4 (10^21) :=
  linkG4_certs win_1699.down (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (List.all_eq_true.mp ok_1699_0.down) (List.all_eq_true.mp ok_1699_1.down)) (List.all_eq_true.mp ok_1699_2.down)) (List.all_eq_true.mp ok_1699_3.down)) (List.all_eq_true.mp ok_1699_4.down)) (List.all_eq_true.mp ok_1699_5.down))

private def band_okC : PLift (bandOK 1549 1709 [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chain1549, chain1553, chain1559, chain1567, chain1571, chain1579, chain1583, chain1597, chain1601, chain1607, chain1609, chain1613, chain1619, chain1621, chain1627, chain1637, chain1657, chain1663, chain1667, chain1669, chain1693, chain1697, chain1699]

end Erdos470Band1549All

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R2.H2 :=
  Erdos470Band1549All.bandG5 Erdos470Band1549All.band_okC.down Erdos470Band1549All.chains
