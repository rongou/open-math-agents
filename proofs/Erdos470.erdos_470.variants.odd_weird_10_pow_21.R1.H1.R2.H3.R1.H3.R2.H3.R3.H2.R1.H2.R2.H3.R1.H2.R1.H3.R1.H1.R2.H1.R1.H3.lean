import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2_H1_R1

namespace Erdos470Boxes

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


namespace Box1291x1367

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1290 * 1366 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1291 * 1367 * b2 * b3) := by
  have hA : sigmaPE 1291 e * 1290 < 1291 ^ e * 1291 :=
    sigmaPE_mul_sub_lt_of_le (b := 1291) (by decide) le_rfl e
  have hB : sigmaPE 1367 a1 * 1366 < 1367 ^ a1 * 1367 :=
    sigmaPE_mul_sub_lt_of_le (b := 1367) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1290 * 1366 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1291 e * 1290) * (sigmaPE 1367 a1 * 1366)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1291 ^ e * 1291) * (1367 ^ a1 * 1367)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1291 * 1367 * b2 * b3) := by ring

private lemma p2_lt_1828 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1828 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1828) (b3 := 1830) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1291 * 1367 * 1828 * 1830 ≤
      2 * (1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155 := by norm_num
  set n := 1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155) <
      (2 * n) * ((1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155) := by
    calc s * ((1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155)
        = s * (1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155 := by ring
      _ < n * (2304 * 1291 * 1367 * 1828 * 1830) := hlt
      _ ≤ n * (2 * (1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1290 * 1366 * (1828 - 1) * (1830 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2753 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1369 ≤ p2)
    (hAb : 2 * (1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2753 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1369) (b3 := 2753) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1291 * 1367 * 1369 * 2753 ≤
      2 * (1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155 := by norm_num
  set n := 1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155) <
      (2 * n) * ((1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155) := by
    calc s * ((1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155)
        = s * (1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155 := by ring
      _ < n * (2304 * 1291 * 1367 * 1369 * 2753) := hlt
      _ ≤ n * (2 * (1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1290 * 1366 * (1369 - 1) * (2753 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1369 ≤ p2) (hp3 : 1369 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1368 < p2 ^ a2 * 1369 :=
    sigmaPE_mul_sub_lt_of_le (b := 1369) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1368 < p3 ^ a3 * 1369 :=
    sigmaPE_mul_sub_lt_of_le (b := 1369) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1368 * 1368) <
      (p2 ^ a2 * p3 ^ a3) * (1369 * 1369) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1368 * 1368)
        = (sigmaPE p2 a2 * 1368) * (sigmaPE p3 a3 * 1368) := by ring
      _ < (p2 ^ a2 * 1369) * (p3 ^ a3 * 1369) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1369 * 1369) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1369 * 1369) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1368 * 1368) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1369 * 1369)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1368 * 1368)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1368 * 1368) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1291 * 1367, in decreasing order. -/
private def base11 : List ℕ :=
  [
   679446845, 407668107, 291191505, 185303685, 135889369, 97063835, 61767895, 58238301,
   37060737, 26471955, 19412767, 12353579, 8823985, 5294391, 1764797, 1578885,
   1491105, 526295, 497035, 315777, 298221, 225555, 213015, 143535,
   135555, 105259, 99407, 75185, 71005, 47845, 45185, 45111,
   42603, 28707, 27111, 20505, 19365, 15037, 14201, 9569,
   9037, 6835, 6455, 4101, 3873, 1367, 1291, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1291 ^ 2 * 1367, in decreasing order. -/
private def base21 : List ℕ :=
  [
   877165876895, 526299526137, 375928232955, 239227057335, 175433175379, 125309410985, 79742352445, 75185646591,
   47845411467, 34175293905, 25061882197, 15948470489, 11391764635, 6835058781, 2278352927, 2038340535,
   1925016555, 679446845, 641672185, 407668107, 385003311, 291191505, 275002365, 185303685,
   175001505, 135889369, 128334437, 97063835, 91667455, 61767895, 58333835, 58238301,
   55000473, 37060737, 35000301, 26471955, 25000215, 19412767, 18333491, 12353579,
   11666767, 8823985, 8333405, 5294391, 5000043, 1764797, 1666681, 1578885,
   1491105, 526295, 497035, 315777, 298221, 225555, 213015, 143535,
   135555, 105259, 99407, 75185, 71005, 47845, 45185, 45111,
   42603, 28707, 27111, 20505, 19365, 15037, 14201, 9569,
   9037, 6835, 6455, 4101, 3873, 1367, 1291, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1291 * 1367 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   928803837115, 557282302269, 398058787335, 253310137395, 185760767423, 132686262445, 84436712465, 79611757467,
   50662027479, 36187162485, 26537252489, 16887342493, 12062387495, 7237432497, 2412477499, 2158335795,
   2038340535, 719445265, 679446845, 431667159, 407668107, 308333685, 291191505, 196212345,
   185303685, 143889053, 135889369, 102777895, 97063835, 65404115, 61767895, 61666737,
   58238301, 39242469, 37060737, 28030335, 26471955, 20555579, 19412767, 13080823,
   12353579, 9343445, 8823985, 5606067, 5294391, 1868689, 1764797, 1578885,
   1491105, 526295, 497035, 315777, 298221, 225555, 213015, 143535,
   135555, 105259, 99407, 75185, 71005, 47845, 45185, 45111,
   42603, 28707, 27111, 20505, 19365, 15037, 14201, 9569,
   9037, 6835, 6455, 4101, 3873, 1367, 1291, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1291 ^ e * 1367 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1291 e * sigmaPE 1367 a) &&
  decide (3816 ≤ d1) &&
  decide (2033878089 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3816) && decide (S - 3816 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1983) && decide (2441 ≤ iv.2)) &&
  (List.range 318).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3810) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def ok11 : checkPair 1 1 = true := by decide +kernel

private def ok21 : checkPair 2 1 = true := by decide +kernel

private def ok12 : checkPair 1 2 = true := by decide +kernel

private def all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11, ok21, ok12, Bool.and_self]

/- ### Part 5: Main theorem -/

private def box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false),(1367,1,false)] 1369 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1291, e), (1367, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1369, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1291 e * (sigmaPE 1367 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1291) e
    have h2 := pow_pos (by decide : 0 < 1367) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1371 : 1371 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1291 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1291 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1828 := p2_lt_1828 hp23 hAb_raw
  have hp3_lt : p3 < 2753 := p3_lt_2753 hp2_1369 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1369 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1291 ≤ 1291 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1291) he_lo
  have hB_le_pow : 1367 ≤ 1367 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1367) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1291 ^ 3 ≤ 1291 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1291 ^ 3 * 1367 * 1369 * 1371 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1291 ^ 3 * 1367 * 1369 * 1371 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1367 ^ 3 ≤ 1367 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1291 * 1367 ^ 3 * 1369 * 1371 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1291 * 1367 ^ 3 * 1369 * 1371 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1291 ^ 2 * 1367 ^ 2 * 1369 * 1371 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1291 ^ 2 * 1367 ^ 2))
        (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1291 ^ 2 * 1367 ^ 2 * 1369 * 1371 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1291))).mul
        (Odd.pow (by decide : Odd 1367))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf e a1
  set S0 := L0.sum
  set d1 := 1155 * 1291 ^ e * 1367 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1291 e * sigmaPE 1367 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3816 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2033878089 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3816 ≤ t → t ≤ (∑ d ∈ A0, d) - 3816 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3816 := of_decide_eq_true hcond.1
    have hhi : S0 - 3816 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1369 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1369
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3816 (lifted interval) vs Δ < 3816 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3816 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3816 + p2 * 3816 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1369; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2033878089 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3816 + p3 * 3816 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1371; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3816 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3816 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 318 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3810: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3810 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 1983 := of_decide_eq_true hcond.1
        have hhi : 2441 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 1983 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2441 := by clear * - hp2_1369 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Box1291x1367

namespace Box1291x1373

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1290 * 1372 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1291 * 1373 * b2 * b3) := by
  have hA : sigmaPE 1291 e * 1290 < 1291 ^ e * 1291 :=
    sigmaPE_mul_sub_lt_of_le (b := 1291) (by decide) le_rfl e
  have hB : sigmaPE 1373 a1 * 1372 < 1373 ^ a1 * 1373 :=
    sigmaPE_mul_sub_lt_of_le (b := 1373) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1290 * 1372 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1291 e * 1290) * (sigmaPE 1373 a1 * 1372)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1291 ^ e * 1291) * (1373 ^ a1 * 1373)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1291 * 1373 * b2 * b3) := by ring

private lemma p2_lt_1823 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1823 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1823) (b3 := 1825) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1291 * 1373 * 1823 * 1825 ≤
      2 * (1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155 := by norm_num
  set n := 1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155) <
      (2 * n) * ((1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155) := by
    calc s * ((1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155)
        = s * (1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155 := by ring
      _ < n * (2304 * 1291 * 1373 * 1823 * 1825) := hlt
      _ ≤ n * (2 * (1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1290 * 1372 * (1823 - 1) * (1825 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2706 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1375 ≤ p2)
    (hAb : 2 * (1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2706 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1375) (b3 := 2706) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1291 * 1373 * 1375 * 2706 ≤
      2 * (1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155 := by norm_num
  set n := 1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155) <
      (2 * n) * ((1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155) := by
    calc s * ((1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155)
        = s * (1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155 := by ring
      _ < n * (2304 * 1291 * 1373 * 1375 * 2706) := hlt
      _ ≤ n * (2 * (1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1290 * 1372 * (1375 - 1) * (2706 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1375 ≤ p2) (hp3 : 1375 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1374 < p2 ^ a2 * 1375 :=
    sigmaPE_mul_sub_lt_of_le (b := 1375) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1374 < p3 ^ a3 * 1375 :=
    sigmaPE_mul_sub_lt_of_le (b := 1375) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1374 * 1374) <
      (p2 ^ a2 * p3 ^ a3) * (1375 * 1375) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1374 * 1374)
        = (sigmaPE p2 a2 * 1374) * (sigmaPE p3 a3 * 1374) := by ring
      _ < (p2 ^ a2 * 1375) * (p3 ^ a3 * 1375) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1375 * 1375) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1375 * 1375) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1374 * 1374) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1375 * 1375)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1374 * 1374)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1374 * 1374) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1291 * 1373, in decreasing order. -/
private def base11 : List ℕ :=
  [
   682429055, 409457433, 292469595, 186117015, 136485811, 97489865, 62039005, 58493919,
   37223403, 26588145, 19497973, 12407801, 8862715, 5317629, 1772543, 1585815,
   1491105, 528605, 497035, 317163, 298221, 226545, 213015, 144165,
   135555, 105721, 99407, 75515, 71005, 48055, 45309, 45185,
   42603, 28833, 27111, 20595, 19365, 15103, 14201, 9611,
   9037, 6865, 6455, 4119, 3873, 1373, 1291, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1291 ^ 2 * 1373, in decreasing order. -/
private def base21 : List ℕ :=
  [
   881015910005, 528609546003, 377578247145, 240277066365, 176203182001, 125859415715, 80092355455, 75515649429,
   48055413273, 34325295195, 25171883143, 16018471091, 11441765065, 6865059039, 2288353013, 2047287165,
   1925016555, 682429055, 641672185, 409457433, 385003311, 292469595, 275002365, 186117015,
   175001505, 136485811, 128334437, 97489865, 91667455, 62039005, 58493919, 58333835,
   55000473, 37223403, 35000301, 26588145, 25000215, 19497973, 18333491, 12407801,
   11666767, 8862715, 8333405, 5317629, 5000043, 1772543, 1666681, 1585815,
   1491105, 528605, 497035, 317163, 298221, 226545, 213015, 144165,
   135555, 105721, 99407, 75515, 71005, 48055, 45309, 45185,
   42603, 28833, 27111, 20595, 19365, 15103, 14201, 9611,
   9037, 6865, 6455, 4119, 3873, 1373, 1291, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1291 * 1373 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   936975092515, 562185055509, 401560753935, 255538661595, 187395018503, 133853584645, 85179553865, 80312150787,
   51107732319, 36505523085, 26770716929, 17035910773, 12168507695, 7301104617, 2433701539, 2177323995,
   2047287165, 725774665, 682429055, 435464799, 409457433, 311046285, 292469595, 197938545,
   186117015, 145154933, 136485811, 103682095, 97489865, 65979515, 62209257, 62039005,
   58493919, 39587709, 37223403, 28276935, 26588145, 20736419, 19497973, 13195903,
   12407801, 9425645, 8862715, 5655387, 5317629, 1885129, 1772543, 1585815,
   1491105, 528605, 497035, 317163, 298221, 226545, 213015, 144165,
   135555, 105721, 99407, 75515, 71005, 48055, 45309, 45185,
   42603, 28833, 27111, 20595, 19365, 15103, 14201, 9611,
   9037, 6865, 6455, 4119, 3873, 1373, 1291, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1291 ^ e * 1373 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1291 e * sigmaPE 1373 a) &&
  decide (3822 ≤ d1) &&
  decide (2042792067 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3822) && decide (S - 3822 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1988) && decide (2435 ≤ iv.2)) &&
  (List.range 318).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3810) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def ok11 : checkPair 1 1 = true := by decide +kernel

private def ok21 : checkPair 2 1 = true := by decide +kernel

private def ok12 : checkPair 1 2 = true := by decide +kernel

private def all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11, ok21, ok12, Bool.and_self]

/- ### Part 5: Main theorem -/

private def box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false),(1373,1,false)] 1375 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1291, e), (1373, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1375, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1291 e * (sigmaPE 1373 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1291) e
    have h2 := pow_pos (by decide : 0 < 1373) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1377 : 1377 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1291 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1291 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1823 := p2_lt_1823 hp23 hAb_raw
  have hp3_lt : p3 < 2706 := p3_lt_2706 hp2_1375 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1375 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1291 ≤ 1291 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1291) he_lo
  have hB_le_pow : 1373 ≤ 1373 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1373) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1291 ^ 3 ≤ 1291 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1291 ^ 3 * 1373 * 1375 * 1377 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1291 ^ 3 * 1373 * 1375 * 1377 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1373 ^ 3 ≤ 1373 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1291 * 1373 ^ 3 * 1375 * 1377 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1291 * 1373 ^ 3 * 1375 * 1377 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1291 ^ 2 * 1373 ^ 2 * 1375 * 1377 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1291 ^ 2 * 1373 ^ 2))
        (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1291 ^ 2 * 1373 ^ 2 * 1375 * 1377 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1291))).mul
        (Odd.pow (by decide : Odd 1373))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf e a1
  set S0 := L0.sum
  set d1 := 1155 * 1291 ^ e * 1373 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1291 e * sigmaPE 1373 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3822 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2042792067 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3822 ≤ t → t ≤ (∑ d ∈ A0, d) - 3822 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3822 := of_decide_eq_true hcond.1
    have hhi : S0 - 3822 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1375 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1375
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3822 (lifted interval) vs Δ < 3822 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3822 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3822 + p2 * 3822 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1375; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2042792067 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3822 + p3 * 3822 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1377; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3822 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3822 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 318 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3810: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3810 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 1988 := of_decide_eq_true hcond.1
        have hhi : 2435 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 1988 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2435 := by clear * - hp2_1375 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Box1291x1373

end Erdos470Boxes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2_H1_R1.H3 :=
  ⟨Erdos470Boxes.Box1291x1367.box, Erdos470Boxes.Box1291x1373.box⟩
