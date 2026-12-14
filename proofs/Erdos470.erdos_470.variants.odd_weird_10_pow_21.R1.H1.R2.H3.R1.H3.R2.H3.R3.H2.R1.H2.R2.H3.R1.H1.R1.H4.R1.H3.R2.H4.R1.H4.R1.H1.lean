import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H4.R1.H1:
-- the linking hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs of sibling steps (pull requests 235310 and 235023).

/-!
Linking step for the prefix 3, 5, 7, 11, 1231 with three more primes, the first at least 1309.
Split on that first tail prime q (odd, prime):
* q ≥ 1429: the last assumption.
* q ∈ {1319, 1321, 1327}: re-pack the tail as the two-prime box (1231, q) and use
  the matching assumption.
* q ∈ {1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427}: the box (1231, q) is proved here (namespace Box1231xq), by the same
  certificate method as the sibling boxes: abundance caps p2 and p3, n < 10^21 leaves
  (e, a1) ∈ {(1,1), (2,1), (1,2)}, and exact interval lists cover Δ = σ(n) - 2n by proper
  divisors (one exceptional Δ handled by adding the divisor p2).
* Every other odd q in [1309, 1428] is composite.
-/

namespace Erdos470Link1231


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


namespace Box1231x1361

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1360 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1361 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1361 a1 * 1360 < 1361 ^ a1 * 1361 :=
    sigmaPE_mul_sub_lt_of_le (b := 1361) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1360 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1361 a1 * 1360)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1361 ^ a1 * 1361)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1361 * b2 * b3) := by ring

private lemma p2_lt_1899 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1899 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1899) (b3 := 1901) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1361 * 1899 * 1901 ≤
      2 * (1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155) <
      (2 * n) * ((1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155) := by
    calc s * ((1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155)
        = s * (1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1361 * 1899 * 1901) := hlt
      _ ≤ n * (2 * (1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1360 * (1899 - 1) * (1901 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_3134 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1363 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 3134 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1363) (b3 := 3134) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1361 * 1363 * 3134 ≤
      2 * (1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155) <
      (2 * n) * ((1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155) := by
    calc s * ((1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155)
        = s * (1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1361 * 1363 * 3134) := hlt
      _ ≤ n * (2 * (1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1360 * (1363 - 1) * (3134 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1363 ≤ p2) (hp3 : 1363 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1362 < p2 ^ a2 * 1363 :=
    sigmaPE_mul_sub_lt_of_le (b := 1363) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1362 < p3 ^ a3 * 1363 :=
    sigmaPE_mul_sub_lt_of_le (b := 1363) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1362 * 1362) <
      (p2 ^ a2 * p3 ^ a3) * (1363 * 1363) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1362 * 1362)
        = (sigmaPE p2 a2 * 1362) * (sigmaPE p3 a3 * 1362) := by ring
      _ < (p2 ^ a2 * 1363) * (p3 ^ a3 * 1363) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1363 * 1363) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1363 * 1363) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1362 * 1362) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1363 * 1363)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1362 * 1362)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1362 * 1362) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1231 * 1361, in decreasing order. -/
private def base11 : List ℕ :=
  [
   645025535, 387015321, 276439515, 175916055, 129005107, 92146505, 58638685, 55287903,
   35183211, 25130865, 18429301, 11727737, 8376955, 5026173, 1675391, 1571955,
   1421805, 523985, 473935, 314391, 284361, 224565, 203115, 142905,
   129255, 104797, 94787, 74855, 67705, 47635, 44913, 43085,
   40623, 28581, 25851, 20415, 18465, 14971, 13541, 9527,
   8617, 6805, 6155, 4083, 3693, 1361, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1361, in decreasing order. -/
private def base21 : List ℕ :=
  [
   794026433585, 476415860151, 340297042965, 216552663705, 158805286717, 113432347655, 72184221235, 68059408593,
   43310532741, 30936094815, 22686469531, 14436844247, 10312031605, 6187218963, 2062406321, 1935076605,
   1750241955, 645025535, 583413985, 387015321, 350048391, 276439515, 250034565, 175916055,
   159112905, 129005107, 116682797, 92146505, 83344855, 58638685, 55287903, 53037635,
   50006913, 35183211, 31822581, 25130865, 22730415, 18429301, 16668971, 11727737,
   10607527, 8376955, 7576805, 5026173, 4546083, 1675391, 1571955, 1515361,
   1421805, 523985, 473935, 314391, 284361, 224565, 203115, 142905,
   129255, 104797, 94787, 74855, 67705, 47635, 44913, 43085,
   40623, 28581, 25851, 20415, 18465, 14971, 13541, 9527,
   8617, 6805, 6155, 4083, 3693, 1361, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1361 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   877879753135, 526727851881, 376234179915, 239421750855, 175575950627, 125411393305, 79807250285, 75246835983,
   47884350171, 34203107265, 25082278661, 15961450057, 11401035755, 6840621453, 2280207151, 2139430755,
   1935076605, 713143585, 645025535, 427886151, 387015321, 305632965, 276439515, 194493705,
   175916055, 142628717, 129005107, 101877655, 92146505, 64831235, 61126593, 58638685,
   55287903, 38898741, 35183211, 27784815, 25130865, 20375531, 18429301, 12966247,
   11727737, 9261605, 8376955, 5556963, 5026173, 1852321, 1675391, 1571955,
   1421805, 523985, 473935, 314391, 284361, 224565, 203115, 142905,
   129255, 104797, 94787, 74855, 67705, 47635, 44913, 43085,
   40623, 28581, 25851, 20415, 18465, 14971, 13541, 9527,
   8617, 6805, 6155, 4083, 3693, 1361, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1361 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1361 a) &&
  decide (1903 ≤ d1) &&
  decide (1930998531 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1903) && decide (S - 1903 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 4) && decide (539 ≤ iv.2)) &&
  (List.range 159).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1902) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1361,1,false)] 1363 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1361, a1)]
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
  rcases hys with ⟨hp2_1363, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1361 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
    have h2 := pow_pos (by decide : 0 < 1361) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1365 : 1365 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1361 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1361 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1899 := p2_lt_1899 hp23 hAb_raw
  have hp3_lt : p3 < 3134 := p3_lt_3134 hp2_1363 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1363 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1361 ≤ 1361 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1361) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1361 * 1363 * 1365 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1363 hp2_le_pow)) (le_trans hp3_1365 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1361 * 1363 * 1365 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1361 ^ 3 ≤ 1361 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1361 ^ 3 * 1363 * 1365 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1363 hp2_le_pow)) (le_trans hp3_1365 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1361 ^ 3 * 1363 * 1365 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1361 ^ 2 * 1363 * 1365 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1361 ^ 2))
        (le_trans hp2_1363 hp2_le_pow)) (le_trans hp3_1365 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1361 ^ 2 * 1363 * 1365 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
        (Odd.pow (by decide : Odd 1361))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1231 ^ e * 1361 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1361 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1903 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1930998531 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1903 ≤ t → t ≤ (∑ d ∈ A0, d) - 1903 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1903 := of_decide_eq_true hcond.1
    have hhi : S0 - 1903 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1363 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1363
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1903 (lifted interval) vs Δ < 1903 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1903 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1903 + p2 * 1903 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1363; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1930998531 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1903 + p3 * 1903 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1365; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1903 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1903 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 159 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1902: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1902 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 4 := of_decide_eq_true hcond.1
        have hhi : 539 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 4 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 539 := by clear * - hp2_1363 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1361,1,false)] 1363 2 (10^21) := boxC.down

end Box1231x1361

namespace Box1231x1367

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1366 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1367 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1367 a1 * 1366 < 1367 ^ a1 * 1367 :=
    sigmaPE_mul_sub_lt_of_le (b := 1367) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1366 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1367 a1 * 1366)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1367 ^ a1 * 1367)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1367 * b2 * b3) := by ring

private lemma p2_lt_1893 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1893 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1893) (b3 := 1895) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1367 * 1893 * 1895 ≤
      2 * (1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155) <
      (2 * n) * ((1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155) := by
    calc s * ((1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155)
        = s * (1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1367 * 1893 * 1895) := hlt
      _ ≤ n * (2 * (1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1366 * (1893 - 1) * (1895 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_3072 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1369 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 3072 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1369) (b3 := 3072) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1367 * 1369 * 3072 ≤
      2 * (1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155) <
      (2 * n) * ((1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155) := by
    calc s * ((1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155)
        = s * (1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1367 * 1369 * 3072) := hlt
      _ ≤ n * (2 * (1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1366 * (1369 - 1) * (3072 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1231 * 1367, in decreasing order. -/
private def base11 : List ℕ :=
  [
   647869145, 388721487, 277658205, 176691585, 129573829, 92552735, 58897195, 55531641,
   35338317, 25241655, 18510547, 11779439, 8413885, 5048331, 1682777, 1578885,
   1421805, 526295, 473935, 315777, 284361, 225555, 203115, 143535,
   129255, 105259, 94787, 75185, 67705, 47845, 45111, 43085,
   40623, 28707, 25851, 20505, 18465, 15037, 13541, 9569,
   8617, 6835, 6155, 4101, 3693, 1367, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1367, in decreasing order. -/
private def base21 : List ℕ :=
  [
   797526917495, 478516150497, 341797250355, 217507341135, 159505383499, 113932416785, 72502447045, 68359450071,
   43501468227, 31072477305, 22786483357, 14500489409, 10357492435, 6214495461, 2071498487, 1943607435,
   1750241955, 647869145, 583413985, 388721487, 350048391, 277658205, 250034565, 176691585,
   159112905, 129573829, 116682797, 92552735, 83344855, 58897195, 55531641, 53037635,
   50006913, 35338317, 31822581, 25241655, 22730415, 18510547, 16668971, 11779439,
   10607527, 8413885, 7576805, 5048331, 4546083, 1682777, 1578885, 1515361,
   1421805, 526295, 473935, 315777, 284361, 225555, 203115, 143535,
   129255, 105259, 94787, 75185, 67705, 47845, 45111, 43085,
   40623, 28707, 25851, 20505, 18465, 15037, 13541, 9569,
   8617, 6835, 6155, 4101, 3693, 1367, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1367 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   885637121215, 531382272729, 379558766235, 241537396695, 177127424243, 126519588745, 80512465565, 75911753247,
   48307479339, 34505342385, 25303917749, 16102493113, 11501780795, 6901068477, 2300356159, 2158335795,
   1943607435, 719445265, 647869145, 431667159, 388721487, 308333685, 277658205, 196212345,
   176691585, 143889053, 129573829, 102777895, 92552735, 65404115, 61666737, 58897195,
   55531641, 39242469, 35338317, 28030335, 25241655, 20555579, 18510547, 13080823,
   11779439, 9343445, 8413885, 5606067, 5048331, 1868689, 1682777, 1578885,
   1421805, 526295, 473935, 315777, 284361, 225555, 203115, 143535,
   129255, 105259, 94787, 75185, 67705, 47845, 45111, 43085,
   40623, 28707, 25851, 20505, 18465, 15037, 13541, 9569,
   8617, 6835, 6155, 4101, 3693, 1367, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1367 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1367 a) &&
  decide (1903 ≤ d1) &&
  decide (1939498869 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1903) && decide (S - 1903 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 10) && decide (533 ≤ iv.2)) &&
  (List.range 159).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1902) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1367,1,false)] 1369 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1367, a1)]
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
  have hn_eq : n = 1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1367 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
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
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1367 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1893 := p2_lt_1893 hp23 hAb_raw
  have hp3_lt : p3 < 3072 := p3_lt_3072 hp2_1369 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1369 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1367 ≤ 1367 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1367) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1367 * 1369 * 1371 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1367 * 1369 * 1371 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1367 ^ 3 ≤ 1367 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1367 ^ 3 * 1369 * 1371 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1367 ^ 3 * 1369 * 1371 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1367 ^ 2 * 1369 * 1371 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1367 ^ 2))
        (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1367 ^ 2 * 1369 * 1371 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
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
  set d1 := 1155 * 1231 ^ e * 1367 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1367 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1903 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1939498869 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1903 ≤ t → t ≤ (∑ d ∈ A0, d) - 1903 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1903 := of_decide_eq_true hcond.1
    have hhi : S0 - 1903 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1903 (lifted interval) vs Δ < 1903 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1903 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1903 + p2 * 1903 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1369; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1939498869 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1903 + p3 * 1903 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1903 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1903 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 159 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1902: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1902 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 10 := of_decide_eq_true hcond.1
        have hhi : 533 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 10 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 533 := by clear * - hp2_1369 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1367,1,false)] 1369 2 (10^21) := boxC.down

end Box1231x1367

namespace Box1231x1373

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1372 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1373 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1373 a1 * 1372 < 1373 ^ a1 * 1373 :=
    sigmaPE_mul_sub_lt_of_le (b := 1373) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1372 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1373 a1 * 1372)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1373 ^ a1 * 1373)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1373 * b2 * b3) := by ring

private lemma p2_lt_1888 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1888 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1888) (b3 := 1890) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1373 * 1888 * 1890 ≤
      2 * (1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155) <
      (2 * n) * ((1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155) := by
    calc s * ((1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155)
        = s * (1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1373 * 1888 * 1890) := hlt
      _ ≤ n * (2 * (1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1372 * (1888 - 1) * (1890 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_3013 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1375 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 3013 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1375) (b3 := 3013) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1373 * 1375 * 3013 ≤
      2 * (1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155) <
      (2 * n) * ((1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155) := by
    calc s * ((1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155)
        = s * (1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1373 * 1375 * 3013) := hlt
      _ ≤ n * (2 * (1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1372 * (1375 - 1) * (3013 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1231 * 1373, in decreasing order. -/
private def base11 : List ℕ :=
  [
   650712755, 390427653, 278876895, 177467115, 130142551, 92958965, 59155705, 55775379,
   35493423, 25352445, 18591793, 11831141, 8450815, 5070489, 1690163, 1585815,
   1421805, 528605, 473935, 317163, 284361, 226545, 203115, 144165,
   129255, 105721, 94787, 75515, 67705, 48055, 45309, 43085,
   40623, 28833, 25851, 20595, 18465, 15103, 13541, 9611,
   8617, 6865, 6155, 4119, 3693, 1373, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1373, in decreasing order. -/
private def base21 : List ℕ :=
  [
   801027401405, 480616440843, 343297457745, 218462018565, 160205480281, 114432485915, 72820672855, 68659491549,
   43692403713, 31208859795, 22886497183, 14564134571, 10402953265, 6241771959, 2080590653, 1952138265,
   1750241955, 650712755, 583413985, 390427653, 350048391, 278876895, 250034565, 177467115,
   159112905, 130142551, 116682797, 92958965, 83344855, 59155705, 55775379, 53037635,
   50006913, 35493423, 31822581, 25352445, 22730415, 18591793, 16668971, 11831141,
   10607527, 8450815, 7576805, 5070489, 4546083, 1690163, 1585815, 1515361,
   1421805, 528605, 473935, 317163, 284361, 226545, 203115, 144165,
   129255, 105721, 94787, 75515, 67705, 48055, 45309, 43085,
   40623, 28833, 25851, 20595, 18465, 15103, 13541, 9611,
   8617, 6865, 6155, 4119, 3693, 1373, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1373 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   893428612615, 536057167569, 382897976835, 243662348895, 178685722523, 127632658945, 81220782965, 76579595367,
   48732469779, 34808906985, 25526531789, 16244156593, 11602968995, 6961781397, 2320593799, 2177323995,
   1952138265, 725774665, 650712755, 435464799, 390427653, 311046285, 278876895, 197938545,
   177467115, 145154933, 130142551, 103682095, 92958965, 65979515, 62209257, 59155705,
   55775379, 39587709, 35493423, 28276935, 25352445, 20736419, 18591793, 13195903,
   11831141, 9425645, 8450815, 5655387, 5070489, 1885129, 1690163, 1585815,
   1421805, 528605, 473935, 317163, 284361, 226545, 203115, 144165,
   129255, 105721, 94787, 75515, 67705, 48055, 45309, 43085,
   40623, 28833, 25851, 20595, 18465, 15103, 13541, 9611,
   8617, 6865, 6155, 4119, 3693, 1373, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1373 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1373 a) &&
  decide (1891 ≤ d1) &&
  decide (1947999207 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1891) && decide (S - 1891 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (515 ≤ iv.2)) &&
  (List.range 158).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1890) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1373,1,false)] 1375 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1373, a1)]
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
  have hn_eq : n = 1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1373 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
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
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1373 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1888 := p2_lt_1888 hp23 hAb_raw
  have hp3_lt : p3 < 3013 := p3_lt_3013 hp2_1375 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1375 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1373 ≤ 1373 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1373) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1373 * 1375 * 1377 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1373 * 1375 * 1377 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1373 ^ 3 ≤ 1373 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1373 ^ 3 * 1375 * 1377 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1373 ^ 3 * 1375 * 1377 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1373 ^ 2 * 1375 * 1377 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1373 ^ 2))
        (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1373 ^ 2 * 1375 * 1377 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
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
  set d1 := 1155 * 1231 ^ e * 1373 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1373 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1891 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1947999207 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1891 ≤ t → t ≤ (∑ d ∈ A0, d) - 1891 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1891 := of_decide_eq_true hcond.1
    have hhi : S0 - 1891 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1891 (lifted interval) vs Δ < 1891 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1891 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1891 + p2 * 1891 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1375; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1947999207 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1891 + p3 * 1891 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1891 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1891 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 158 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1890: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1890 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
        have hhi : 515 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 3 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 515 := by clear * - hp2_1375 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1373,1,false)] 1375 2 (10^21) := boxC.down

end Box1231x1373

namespace Box1231x1381

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1380 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1381 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1381 a1 * 1380 < 1381 ^ a1 * 1381 :=
    sigmaPE_mul_sub_lt_of_le (b := 1381) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1380 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1381 a1 * 1380)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1381 ^ a1 * 1381)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1381 * b2 * b3) := by ring

private lemma p2_lt_1880 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1880 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1880) (b3 := 1882) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1381 * 1880 * 1882 ≤
      2 * (1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155) <
      (2 * n) * ((1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155) := by
    calc s * ((1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155)
        = s * (1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1381 * 1880 * 1882) := hlt
      _ ≤ n * (2 * (1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1380 * (1880 - 1) * (1882 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2939 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1383 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2939 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1383) (b3 := 2939) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1381 * 1383 * 2939 ≤
      2 * (1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155) <
      (2 * n) * ((1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155) := by
    calc s * ((1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155)
        = s * (1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1381 * 1383 * 2939) := hlt
      _ ≤ n * (2 * (1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1380 * (1383 - 1) * (2939 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1383 ≤ p2) (hp3 : 1383 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1382 < p2 ^ a2 * 1383 :=
    sigmaPE_mul_sub_lt_of_le (b := 1383) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1382 < p3 ^ a3 * 1383 :=
    sigmaPE_mul_sub_lt_of_le (b := 1383) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1382 * 1382) <
      (p2 ^ a2 * p3 ^ a3) * (1383 * 1383) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1382 * 1382)
        = (sigmaPE p2 a2 * 1382) * (sigmaPE p3 a3 * 1382) := by ring
      _ < (p2 ^ a2 * 1383) * (p3 ^ a3 * 1383) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1383 * 1383) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1383 * 1383) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1382 * 1382) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1383 * 1383)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1382 * 1382)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1382 * 1382) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1231 * 1381, in decreasing order. -/
private def base11 : List ℕ :=
  [
   654504235, 392702541, 280501815, 178501155, 130900847, 93500605, 59500385, 56100363,
   35700231, 25500165, 18700121, 11900077, 8500055, 5100033, 1700011, 1595055,
   1421805, 531685, 473935, 319011, 284361, 227865, 203115, 145005,
   129255, 106337, 94787, 75955, 67705, 48335, 45573, 43085,
   40623, 29001, 25851, 20715, 18465, 15191, 13541, 9667,
   8617, 6905, 6155, 4143, 3693, 1381, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1381, in decreasing order. -/
private def base21 : List ℕ :=
  [
   805694713285, 483416827971, 345297734265, 219734921805, 161138942657, 115099244755, 73244973935, 69059546853,
   43946984361, 31390703115, 23019848951, 14648994787, 10463567705, 6278140623, 2092713541, 1963512705,
   1750241955, 654504235, 583413985, 392702541, 350048391, 280501815, 250034565, 178501155,
   159112905, 130900847, 116682797, 93500605, 83344855, 59500385, 56100363, 53037635,
   50006913, 35700231, 31822581, 25500165, 22730415, 18700121, 16668971, 11900077,
   10607527, 8500055, 7576805, 5100033, 4546083, 1700011, 1595055, 1515361,
   1421805, 531685, 473935, 319011, 284361, 227865, 203115, 145005,
   129255, 106337, 94787, 75955, 67705, 48335, 45573, 43085,
   40623, 29001, 25851, 20715, 18465, 15191, 13541, 9667,
   8617, 6905, 6155, 4143, 3693, 1381, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1381 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   903870348535, 542322209121, 387373006515, 246510095055, 180774069707, 129124335505, 82170031685, 77474601303,
   49302019011, 35215727865, 25824867101, 16434006337, 11738575955, 7043145573, 2347715191, 2202770955,
   1963512705, 734256985, 654504235, 440554191, 392702541, 314681565, 280501815, 200251905,
   178501155, 146851397, 130900847, 104893855, 93500605, 66750635, 62936313, 59500385,
   56100363, 40050381, 35700231, 28607415, 25500165, 20978771, 18700121, 13350127,
   11900077, 9535805, 8500055, 5721483, 5100033, 1907161, 1700011, 1595055,
   1421805, 531685, 473935, 319011, 284361, 227865, 203115, 145005,
   129255, 106337, 94787, 75955, 67705, 48335, 45573, 43085,
   40623, 29001, 25851, 20715, 18465, 15191, 13541, 9667,
   8617, 6905, 6155, 4143, 3693, 1381, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1381 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1381 a) &&
  decide (1891 ≤ d1) &&
  decide (1959332991 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1891) && decide (S - 1891 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 11) && decide (507 ≤ iv.2)) &&
  (List.range 158).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1890) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1381,1,false)] 1383 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1381, a1)]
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
  rcases hys with ⟨hp2_1383, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1381 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
    have h2 := pow_pos (by decide : 0 < 1381) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1385 : 1385 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1381 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1880 := p2_lt_1880 hp23 hAb_raw
  have hp3_lt : p3 < 2939 := p3_lt_2939 hp2_1383 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1383 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1381 ≤ 1381 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1381) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1381 * 1383 * 1385 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1381 * 1383 * 1385 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1381 ^ 3 ≤ 1381 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1381 ^ 3 * 1383 * 1385 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1381 ^ 3 * 1383 * 1385 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1381 ^ 2 * 1383 * 1385 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1381 ^ 2))
        (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1381 ^ 2 * 1383 * 1385 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
        (Odd.pow (by decide : Odd 1381))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1231 ^ e * 1381 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1381 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1891 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1959332991 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1891 ≤ t → t ≤ (∑ d ∈ A0, d) - 1891 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1891 := of_decide_eq_true hcond.1
    have hhi : S0 - 1891 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1383 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1383
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1891 (lifted interval) vs Δ < 1891 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1891 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1891 + p2 * 1891 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1383; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1959332991 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1891 + p3 * 1891 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1385; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1891 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1891 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 158 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1890: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1890 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 11 := of_decide_eq_true hcond.1
        have hhi : 507 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 11 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 507 := by clear * - hp2_1383 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1381,1,false)] 1383 2 (10^21) := boxC.down

end Box1231x1381

namespace Box1231x1399

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1398 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1399 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1399 a1 * 1398 < 1399 ^ a1 * 1399 :=
    sigmaPE_mul_sub_lt_of_le (b := 1399) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1398 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1399 a1 * 1398)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1399 ^ a1 * 1399)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1399 * b2 * b3) := by ring

private lemma p2_lt_1864 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1864 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1864) (b3 := 1866) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1399 * 1864 * 1866 ≤
      2 * (1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155) <
      (2 * n) * ((1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155) := by
    calc s * ((1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155)
        = s * (1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1399 * 1864 * 1866) := hlt
      _ ≤ n * (2 * (1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1398 * (1864 - 1) * (1866 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2786 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1401 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2786 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1401) (b3 := 2786) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1399 * 1401 * 2786 ≤
      2 * (1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155) <
      (2 * n) * ((1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155) := by
    calc s * ((1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155)
        = s * (1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1399 * 1401 * 2786) := hlt
      _ ≤ n * (2 * (1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1398 * (1401 - 1) * (2786 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1401 ≤ p2) (hp3 : 1401 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1400 < p2 ^ a2 * 1401 :=
    sigmaPE_mul_sub_lt_of_le (b := 1401) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1400 < p3 ^ a3 * 1401 :=
    sigmaPE_mul_sub_lt_of_le (b := 1401) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1400 * 1400) <
      (p2 ^ a2 * p3 ^ a3) * (1401 * 1401) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1400 * 1400)
        = (sigmaPE p2 a2 * 1400) * (sigmaPE p3 a3 * 1400) := by ring
      _ < (p2 ^ a2 * 1401) * (p3 ^ a3 * 1401) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1401 * 1401) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1401 * 1401) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1400 * 1400) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1401 * 1401)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1400 * 1400)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1400 * 1400) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1231 * 1399, in decreasing order. -/
private def base11 : List ℕ :=
  [
   663035065, 397821039, 284157885, 180827745, 132607013, 94719295, 60275915, 56831577,
   36165549, 25832535, 18943859, 12055183, 8610845, 5166507, 1722169, 1615845,
   1421805, 538615, 473935, 323169, 284361, 230835, 203115, 146895,
   129255, 107723, 94787, 76945, 67705, 48965, 46167, 43085,
   40623, 29379, 25851, 20985, 18465, 15389, 13541, 9793,
   8617, 6995, 6155, 4197, 3693, 1399, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1399, in decreasing order. -/
private def base21 : List ℕ :=
  [
   816196165015, 489717699009, 349798356435, 222598954095, 163239233003, 116599452145, 74199651365, 69959671287,
   44519790819, 31799850585, 23319890429, 14839930273, 10599950195, 6359970117, 2119990039, 1989105195,
   1750241955, 663035065, 583413985, 397821039, 350048391, 284157885, 250034565, 180827745,
   159112905, 132607013, 116682797, 94719295, 83344855, 60275915, 56831577, 53037635,
   50006913, 36165549, 31822581, 25832535, 22730415, 18943859, 16668971, 12055183,
   10607527, 8610845, 7576805, 5166507, 4546083, 1722169, 1615845, 1515361,
   1421805, 538615, 473935, 323169, 284361, 230835, 203115, 146895,
   129255, 107723, 94787, 76945, 67705, 48965, 46167, 43085,
   40623, 29379, 25851, 20985, 18465, 15389, 13541, 9793,
   8617, 6995, 6155, 4197, 3693, 1399, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1399 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   927586055935, 556551633561, 397536881115, 252978015255, 185517211187, 132512293705, 84326005085, 79507376223,
   50595603051, 36139716465, 26502458741, 16865201017, 12046572155, 7227943293, 2409314431, 2260567155,
   1989105195, 753522385, 663035065, 452113431, 397821039, 322938165, 284157885, 205506105,
   180827745, 150704477, 132607013, 107646055, 94719295, 68502035, 64587633, 60275915,
   56831577, 41101221, 36165549, 29358015, 25832535, 21529211, 18943859, 13700407,
   12055183, 9786005, 8610845, 5871603, 5166507, 1957201, 1722169, 1615845,
   1421805, 538615, 473935, 323169, 284361, 230835, 203115, 146895,
   129255, 107723, 94787, 76945, 67705, 48965, 46167, 43085,
   40623, 29379, 25851, 20985, 18465, 15389, 13541, 9793,
   8617, 6995, 6155, 4197, 3693, 1399, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1399 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1399 a) &&
  decide (1867 ≤ d1) &&
  decide (1984834005 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1867) && decide (S - 1867 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (465 ≤ iv.2)) &&
  (List.range 156).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1866) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1399,1,false)] 1401 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1399, a1)]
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
  rcases hys with ⟨hp2_1401, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1399 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
    have h2 := pow_pos (by decide : 0 < 1399) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1403 : 1403 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1399 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1864 := p2_lt_1864 hp23 hAb_raw
  have hp3_lt : p3 < 2786 := p3_lt_2786 hp2_1401 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1401 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1399 ≤ 1399 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1399) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1399 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1399 * 1401 * 1403 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1399 ^ 3 ≤ 1399 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1399 ^ 3 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1399 ^ 3 * 1401 * 1403 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1399 ^ 2 * 1401 * 1403 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1399 ^ 2))
        (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1399 ^ 2 * 1401 * 1403 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
        (Odd.pow (by decide : Odd 1399))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1231 ^ e * 1399 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1399 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1867 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1984834005 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1867 ≤ t → t ≤ (∑ d ∈ A0, d) - 1867 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1867 := of_decide_eq_true hcond.1
    have hhi : S0 - 1867 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1401 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1401
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1867 (lifted interval) vs Δ < 1867 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1867 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1867 + p2 * 1867 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1401; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1984834005 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1867 + p3 * 1867 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1403; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1867 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1867 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 156 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1866: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1866 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
        have hhi : 465 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 3 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 465 := by clear * - hp2_1401 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1399,1,false)] 1401 2 (10^21) := boxC.down

end Box1231x1399

namespace Box1231x1409

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1408 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1409 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1409 a1 * 1408 < 1409 ^ a1 * 1409 :=
    sigmaPE_mul_sub_lt_of_le (b := 1409) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1408 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1409 a1 * 1408)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1409 ^ a1 * 1409)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1409 * b2 * b3) := by ring

private lemma p2_lt_1855 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1855 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1855) (b3 := 1857) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1409 * 1855 * 1857 ≤
      2 * (1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155) <
      (2 * n) * ((1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155) := by
    calc s * ((1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155)
        = s * (1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1409 * 1855 * 1857) := hlt
      _ ≤ n * (2 * (1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1408 * (1855 - 1) * (1857 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2710 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1411 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2710 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1411) (b3 := 2710) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1409 * 1411 * 2710 ≤
      2 * (1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155) <
      (2 * n) * ((1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155) := by
    calc s * ((1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155)
        = s * (1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1409 * 1411 * 2710) := hlt
      _ ≤ n * (2 * (1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1408 * (1411 - 1) * (2710 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1411 ≤ p2) (hp3 : 1411 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1410 < p2 ^ a2 * 1411 :=
    sigmaPE_mul_sub_lt_of_le (b := 1411) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1410 < p3 ^ a3 * 1411 :=
    sigmaPE_mul_sub_lt_of_le (b := 1411) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1410 * 1410) <
      (p2 ^ a2 * p3 ^ a3) * (1411 * 1411) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1410 * 1410)
        = (sigmaPE p2 a2 * 1410) * (sigmaPE p3 a3 * 1410) := by ring
      _ < (p2 ^ a2 * 1411) * (p3 ^ a3 * 1411) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1411 * 1411) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1411 * 1411) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1410 * 1410) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1411 * 1411)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1410 * 1410)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1410 * 1410) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1231 * 1409, in decreasing order. -/
private def base11 : List ℕ :=
  [
   667774415, 400664649, 286189035, 182120295, 133554883, 95396345, 60706765, 57237807,
   36424059, 26017185, 19079269, 12141353, 8672395, 5203437, 1734479, 1627395,
   1421805, 542465, 473935, 325479, 284361, 232485, 203115, 147945,
   129255, 108493, 94787, 77495, 67705, 49315, 46497, 43085,
   40623, 29589, 25851, 21135, 18465, 15499, 13541, 9863,
   8617, 7045, 6155, 4227, 3693, 1409, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1409, in decreasing order. -/
private def base21 : List ℕ :=
  [
   822030304865, 493218182919, 352298702085, 224190083145, 164406060973, 117432900695, 74730027715, 70459740417,
   44838016629, 32027154735, 23486580139, 14946005543, 10675718245, 6405430947, 2135143649, 2003323245,
   1750241955, 667774415, 583413985, 400664649, 350048391, 286189035, 250034565, 182120295,
   159112905, 133554883, 116682797, 95396345, 83344855, 60706765, 57237807, 53037635,
   50006913, 36424059, 31822581, 26017185, 22730415, 19079269, 16668971, 12141353,
   10607527, 8672395, 7576805, 5203437, 4546083, 1734479, 1627395, 1515361,
   1421805, 542465, 473935, 325479, 284361, 232485, 203115, 147945,
   129255, 108493, 94787, 77495, 67705, 49315, 46497, 43085,
   40623, 29589, 25851, 21135, 18465, 15499, 13541, 9863,
   8617, 7045, 6155, 4227, 3693, 1409, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1409 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   940894150735, 564536490441, 403240350315, 256607495655, 188178830147, 134413450105, 85535831885, 80648070063,
   51321499131, 36658213665, 26882690021, 17107166377, 12219404555, 7331642733, 2443880911, 2292999555,
   2003323245, 764333185, 667774415, 458599911, 400664649, 327571365, 286189035, 208454505,
   182120295, 152866637, 133554883, 109190455, 95396345, 69484835, 65514273, 60706765,
   57237807, 41690901, 36424059, 29779215, 26017185, 21838091, 19079269, 13896967,
   12141353, 9926405, 8672395, 5955843, 5203437, 1985281, 1734479, 1627395,
   1421805, 542465, 473935, 325479, 284361, 232485, 203115, 147945,
   129255, 108493, 94787, 77495, 67705, 49315, 46497, 43085,
   40623, 29589, 25851, 21135, 18465, 15499, 13541, 9863,
   8617, 7045, 6155, 4227, 3693, 1409, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1409 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1409 a) &&
  decide (1867 ≤ d1) &&
  decide (1999001235 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1867) && decide (S - 1867 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (455 ≤ iv.2)) &&
  (List.range 156).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1866) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1409,1,false)] 1411 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1409, a1)]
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
  rcases hys with ⟨hp2_1411, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1409 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
    have h2 := pow_pos (by decide : 0 < 1409) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1413 : 1413 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1409 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1855 := p2_lt_1855 hp23 hAb_raw
  have hp3_lt : p3 < 2710 := p3_lt_2710 hp2_1411 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1411 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1409 ≤ 1409 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1409) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1409 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1409 * 1411 * 1413 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1409 ^ 3 ≤ 1409 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1409 ^ 3 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1409 ^ 3 * 1411 * 1413 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1409 ^ 2 * 1411 * 1413 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1409 ^ 2))
        (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1409 ^ 2 * 1411 * 1413 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
        (Odd.pow (by decide : Odd 1409))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1231 ^ e * 1409 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1409 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1867 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1999001235 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1867 ≤ t → t ≤ (∑ d ∈ A0, d) - 1867 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1867 := of_decide_eq_true hcond.1
    have hhi : S0 - 1867 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1411 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1411
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1867 (lifted interval) vs Δ < 1867 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1867 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1867 + p2 * 1867 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1411; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1999001235 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1867 + p3 * 1867 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1413; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1867 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1867 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 156 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1866: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1866 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
        have hhi : 455 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 12 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 455 := by clear * - hp2_1411 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1409,1,false)] 1411 2 (10^21) := boxC.down

end Box1231x1409

namespace Box1231x1423

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1422 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1423 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1423 a1 * 1422 < 1423 ^ a1 * 1423 :=
    sigmaPE_mul_sub_lt_of_le (b := 1423) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1422 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1423 a1 * 1422)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1423 ^ a1 * 1423)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1423 * b2 * b3) := by ring

private lemma p2_lt_1843 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1843 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1843) (b3 := 1845) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1423 * 1843 * 1845 ≤
      2 * (1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155) <
      (2 * n) * ((1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155) := by
    calc s * ((1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155)
        = s * (1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1423 * 1843 * 1845) := hlt
      _ ≤ n * (2 * (1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1422 * (1843 - 1) * (1845 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2611 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1425 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2611 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1425) (b3 := 2611) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1423 * 1425 * 2611 ≤
      2 * (1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155) <
      (2 * n) * ((1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155) := by
    calc s * ((1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155)
        = s * (1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1423 * 1425 * 2611) := hlt
      _ ≤ n * (2 * (1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1422 * (1425 - 1) * (2611 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1425 ≤ p2) (hp3 : 1425 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1424 < p2 ^ a2 * 1425 :=
    sigmaPE_mul_sub_lt_of_le (b := 1425) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1424 < p3 ^ a3 * 1425 :=
    sigmaPE_mul_sub_lt_of_le (b := 1425) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1424 * 1424) <
      (p2 ^ a2 * p3 ^ a3) * (1425 * 1425) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1424 * 1424)
        = (sigmaPE p2 a2 * 1424) * (sigmaPE p3 a3 * 1424) := by ring
      _ < (p2 ^ a2 * 1425) * (p3 ^ a3 * 1425) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1425 * 1425) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1425 * 1425) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1424 * 1424) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1425 * 1425)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1424 * 1424)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1424 * 1424) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1231 * 1423, in decreasing order. -/
private def base11 : List ℕ :=
  [
   674409505, 404645703, 289032645, 183929865, 134881901, 96344215, 61309955, 57806529,
   36785973, 26275695, 19268843, 12261991, 8758565, 5255139, 1751713, 1643565,
   1421805, 547855, 473935, 328713, 284361, 234795, 203115, 149415,
   129255, 109571, 94787, 78265, 67705, 49805, 46959, 43085,
   40623, 29883, 25851, 21345, 18465, 15653, 13541, 9961,
   8617, 7115, 6155, 4269, 3693, 1423, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1423, in decreasing order. -/
private def base21 : List ℕ :=
  [
   830198100655, 498118860393, 355799185995, 226417663815, 166039620131, 118599728665, 75472554605, 71159837199,
   45283532763, 32345380545, 23719945733, 15094510921, 10781793515, 6469076109, 2156358703, 2023228515,
   1750241955, 674409505, 583413985, 404645703, 350048391, 289032645, 250034565, 183929865,
   159112905, 134881901, 116682797, 96344215, 83344855, 61309955, 57806529, 53037635,
   50006913, 36785973, 31822581, 26275695, 22730415, 19268843, 16668971, 12261991,
   10607527, 8758565, 7576805, 5255139, 4546083, 1751713, 1643565, 1515361,
   1421805, 547855, 473935, 328713, 284361, 234795, 203115, 149415,
   129255, 109571, 94787, 78265, 67705, 49805, 46959, 43085,
   40623, 29883, 25851, 21345, 18465, 15653, 13541, 9961,
   8617, 7115, 6155, 4269, 3693, 1423, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1423 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   959684725615, 575810835369, 411293453835, 261732197895, 191936945123, 137097817945, 87244065965, 82258690767,
   52346439579, 37390313985, 27419563589, 17448813193, 12463437995, 7478062797, 2492687599, 2338792995,
   2023228515, 779597665, 674409505, 467758599, 404645703, 334113285, 289032645, 212617545,
   183929865, 155919533, 134881901, 111371095, 96344215, 70872515, 66822657, 61309955,
   57806529, 42523509, 36785973, 30373935, 26275695, 22274219, 19268843, 14174503,
   12261991, 10124645, 8758565, 6074787, 5255139, 2024929, 1751713, 1643565,
   1421805, 547855, 473935, 328713, 284361, 234795, 203115, 149415,
   129255, 109571, 94787, 78265, 67705, 49805, 46959, 43085,
   40623, 29883, 25851, 21345, 18465, 15653, 13541, 9961,
   8617, 7115, 6155, 4269, 3693, 1423, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1423 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1423 a) &&
  decide (1855 ≤ d1) &&
  decide (2018835357 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1855) && decide (S - 1855 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (429 ≤ iv.2)) &&
  (List.range 155).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1854) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1423,1,false)] 1425 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1423, a1)]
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
  rcases hys with ⟨hp2_1425, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1423 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
    have h2 := pow_pos (by decide : 0 < 1423) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1427 : 1427 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1423 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1843 := p2_lt_1843 hp23 hAb_raw
  have hp3_lt : p3 < 2611 := p3_lt_2611 hp2_1425 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1425 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1423 ≤ 1423 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1423) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1423 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1423 * 1425 * 1427 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1423 ^ 3 ≤ 1423 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1423 ^ 3 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1423 ^ 3 * 1425 * 1427 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1423 ^ 2 * 1425 * 1427 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1423 ^ 2))
        (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1423 ^ 2 * 1425 * 1427 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
        (Odd.pow (by decide : Odd 1423))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1231 ^ e * 1423 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1423 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1855 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2018835357 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1855 ≤ t → t ≤ (∑ d ∈ A0, d) - 1855 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1855 := of_decide_eq_true hcond.1
    have hhi : S0 - 1855 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1425 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1425
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1855 (lifted interval) vs Δ < 1855 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1855 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1855 + p2 * 1855 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1425; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2018835357 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1855 + p3 * 1855 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1427; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1855 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1855 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 155 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1854: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1854 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
        have hhi : 429 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 12 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 429 := by clear * - hp2_1425 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1423,1,false)] 1425 2 (10^21) := boxC.down

end Box1231x1423

namespace Box1231x1427

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1230 * 1426 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * 1427 * b2 * b3) := by
  have hA : sigmaPE 1231 e * 1230 < 1231 ^ e * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have hB : sigmaPE 1427 a1 * 1426 < 1427 ^ a1 * 1427 :=
    sigmaPE_mul_sub_lt_of_le (b := 1427) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1230 * 1426 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE 1427 a1 * 1426)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (1427 ^ a1 * 1427)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * 1427 * b2 * b3) := by ring

private lemma p2_lt_1840 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1840 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1840) (b3 := 1842) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1231 * 1427 * 1840 * 1842 ≤
      2 * (1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155) <
      (2 * n) * ((1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155) := by
    calc s * ((1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155)
        = s * (1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1427 * 1840 * 1842) := hlt
      _ ≤ n * (2 * (1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1426 * (1840 - 1) * (1842 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2585 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1429 ≤ p2)
    (hAb : 2 * (1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2585 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1429) (b3 := 2585) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1231 * 1427 * 1429 * 2585 ≤
      2 * (1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155 := by norm_num
  set n := 1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155) <
      (2 * n) * ((1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155) := by
    calc s * ((1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155)
        = s * (1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155 := by ring
      _ < n * (2304 * 1231 * 1427 * 1429 * 2585) := hlt
      _ ≤ n * (2 * (1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1230 * 1426 * (1429 - 1) * (2585 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1429 ≤ p2) (hp3 : 1429 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1428 < p2 ^ a2 * 1429 :=
    sigmaPE_mul_sub_lt_of_le (b := 1429) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1428 < p3 ^ a3 * 1429 :=
    sigmaPE_mul_sub_lt_of_le (b := 1429) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1428 * 1428) <
      (p2 ^ a2 * p3 ^ a3) * (1429 * 1429) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1428 * 1428)
        = (sigmaPE p2 a2 * 1428) * (sigmaPE p3 a3 * 1428) := by ring
      _ < (p2 ^ a2 * 1429) * (p3 ^ a3 * 1429) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1429 * 1429) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1429 * 1429) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1428 * 1428) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1429 * 1429)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1428 * 1428)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1428 * 1428) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1231 * 1427, in decreasing order. -/
private def base11 : List ℕ :=
  [
   676305245, 405783147, 289845105, 184446885, 135261049, 96615035, 61482295, 57969021,
   36889377, 26349555, 19323007, 12296459, 8783185, 5269911, 1756637, 1648185,
   1421805, 549395, 473935, 329637, 284361, 235455, 203115, 149835,
   129255, 109879, 94787, 78485, 67705, 49945, 47091, 43085,
   40623, 29967, 25851, 21405, 18465, 15697, 13541, 9989,
   8617, 7135, 6155, 4281, 3693, 1427, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 ^ 2 * 1427, in decreasing order. -/
private def base21 : List ℕ :=
  [
   832531756595, 499519053957, 356799324255, 227054115435, 166506351319, 118933108085, 75684705145, 71359864851,
   45410823087, 32436302205, 23786621617, 15136941029, 10812100735, 6487260441, 2162420147, 2028915735,
   1750241955, 676305245, 583413985, 405783147, 350048391, 289845105, 250034565, 184446885,
   159112905, 135261049, 116682797, 96615035, 83344855, 61482295, 57969021, 53037635,
   50006913, 36889377, 31822581, 26349555, 22730415, 19323007, 16668971, 12296459,
   10607527, 8783185, 7576805, 5269911, 4546083, 1756637, 1648185, 1515361,
   1421805, 549395, 473935, 329637, 284361, 235455, 203115, 149835,
   129255, 109879, 94787, 78485, 67705, 49945, 47091, 43085,
   40623, 29967, 25851, 21405, 18465, 15697, 13541, 9989,
   8617, 7135, 6155, 4281, 3693, 1427, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1231 * 1427 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   965087584615, 579052550769, 413608964835, 263205704895, 193017516923, 137869654945, 87735234965, 82721792967,
   52641140979, 37600814985, 27573930989, 17547046993, 12533604995, 7520162997, 2506720999, 2351959995,
   2028915735, 783986665, 676305245, 470391999, 405783147, 335994285, 289845105, 213814545,
   184446885, 156797333, 135261049, 111998095, 96615035, 71271515, 67198857, 61482295,
   57969021, 42762909, 36889377, 30544935, 26349555, 22399619, 19323007, 14254303,
   12296459, 10181645, 8783185, 6108987, 5269911, 2036329, 1756637, 1648185,
   1421805, 549395, 473935, 329637, 284361, 235455, 203115, 149835,
   129255, 109879, 94787, 78485, 67705, 49945, 47091, 43085,
   40623, 29967, 25851, 21405, 18465, 15697, 13541, 9989,
   8617, 7135, 6155, 4281, 3693, 1427, 1231, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1231 ^ e * 1427 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1427 a) &&
  decide (1843 ≤ d1) &&
  decide (2024502249 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1843) && decide (S - 1843 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (413 ≤ iv.2)) &&
  (List.range 154).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1842) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1427,1,false)] 1429 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (1427, a1)]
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
  rcases hys with ⟨hp2_1429, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1231 e * (sigmaPE 1427 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1231) e
    have h2 := pow_pos (by decide : 0 < 1427) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1431 : 1431 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1231 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE 1427 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1840 := p2_lt_1840 hp23 hAb_raw
  have hp3_lt : p3 < 2585 := p3_lt_2585 hp2_1429 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1429 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
  have hB_le_pow : 1427 ≤ 1427 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1427) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ 1231 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 ^ 3 * 1427 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 3 * 1427 * 1429 * 1431 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1427 ^ 3 ≤ 1427 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1231 * 1427 ^ 3 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 * 1427 ^ 3 * 1429 * 1431 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1231 ^ 2 * 1427 ^ 2 * 1429 * 1431 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1231 ^ 2 * 1427 ^ 2))
        (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1231 ^ 2 * 1427 ^ 2 * 1429 * 1431 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul
        (Odd.pow (by decide : Odd 1427))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1231 ^ e * 1427 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1231 e * sigmaPE 1427 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1843 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2024502249 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1843 ≤ t → t ≤ (∑ d ∈ A0, d) - 1843 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1843 := of_decide_eq_true hcond.1
    have hhi : S0 - 1843 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1429 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1429
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1843 (lifted interval) vs Δ < 1843 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1843 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1843 + p2 * 1843 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1429; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2024502249 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1843 + p3 * 1843 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1431; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1843 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1843 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 154 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1842: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1842 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
        have hhi : 413 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 3 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 413 := by clear * - hp2_1429 hD; omega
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
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)⟩

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1427,1,false)] 1429 2 (10^21) := boxC.down

end Box1231x1427

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma link
    (h1319 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1319,1,false)] 1321 2 (10^21))
    (h1321 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1321,1,false)] 1323 2 (10^21))
    (h1327 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1327,1,false)] 1329 2 (10^21))
    (h1361 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1361,1,false)] 1363 2 (10^21))
    (h1367 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1367,1,false)] 1369 2 (10^21))
    (h1373 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1373,1,false)] 1375 2 (10^21))
    (h1381 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1381,1,false)] 1383 2 (10^21))
    (h1399 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1399,1,false)] 1401 2 (10^21))
    (h1409 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1409,1,false)] 1411 2 (10^21))
    (h1423 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1423,1,false)] 1425 2 (10^21))
    (h1427 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1427,1,false)] 1429 2 (10^21))
    (hrest3 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] 1429 3 (10^21)) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] 1309 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1429 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1319 ∨ q = 1321 ∨ q = 1327 ∨ q = 1361 ∨ q = 1367 ∨ q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 654 ≤ k := by omega
    have hk2 : k ≤ 713 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1319 (xs ++ [(1319, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1319 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1321 (xs ++ [(1321, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1321 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1327 (xs ++ [(1327, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1327 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1361 (xs ++ [(1361, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1361 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1367 (xs ++ [(1367, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1367 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1373 (xs ++ [(1373, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1373 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1381 (xs ++ [(1381, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1381 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1399 (xs ++ [(1399, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1399 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1409 (xs ++ [(1409, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1409 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1423 (xs ++ [(1423, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1423 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1427 (xs ++ [(1427, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1427 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Link1231

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2_H4_R1_H4_R1.H1 := by
  intro ⟨h1319, h1321, h1327, hrest⟩
  exact Erdos470Link1231.link h1319 h1321 h1327 Erdos470Link1231.Box1231x1361.box Erdos470Link1231.Box1231x1367.box Erdos470Link1231.Box1231x1373.box Erdos470Link1231.Box1231x1381.box Erdos470Link1231.Box1231x1399.box Erdos470Link1231.Box1231x1409.box Erdos470Link1231.Box1231x1423.box Erdos470Link1231.Box1231x1427.box hrest
