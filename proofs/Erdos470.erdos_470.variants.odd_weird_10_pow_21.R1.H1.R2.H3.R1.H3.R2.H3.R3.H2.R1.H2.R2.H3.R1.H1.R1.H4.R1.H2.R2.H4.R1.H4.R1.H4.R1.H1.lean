import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R2_H4_R1_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H2.R2.H4.R1.H4.R1.H4.R1.H1:
-- the linking hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H2.R2.H4.R1.H4.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs of sibling steps (pull requests 235310 and 235023).

/-!
Linking step for the prefix 3, 5, 7, 11, 1229 with three more primes, the first at least 1429.
Split on that first tail prime q (odd, prime):
* q ≥ 1485: the last assumption.
* q ∈ {1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483}: the box (1229, q) is proved here (namespace Box1229xq), by the same
  certificate method as the sibling boxes: abundance caps p2 and p3, n < 10^21 leaves
  (e, a1) ∈ {(1,1), (2,1), (1,2)}, and exact interval lists cover Δ = σ(n) - 2n by proper
  divisors (one exceptional Δ handled by adding the divisor p2).
* Every other odd q in [1429, 1484] is composite.
-/

namespace Erdos470Link1229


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


namespace Box1229x1429

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1428 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1429 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1429 a1 * 1428 < 1429 ^ a1 * 1429 :=
    sigmaPE_mul_sub_lt_of_le (b := 1429) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1428 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1429 a1 * 1428)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1429 ^ a1 * 1429)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1429 * b2 * b3) := by ring

private lemma p2_lt_1840 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1840 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1840) (b3 := 1842) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1429 * 1840 * 1842 ≤
      2 * (1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155) <
      (2 * n) * ((1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155) := by
    calc s * ((1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155)
        = s * (1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1429 * 1840 * 1842) := hlt
      _ ≤ n * (2 * (1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1428 * (1840 - 1) * (1842 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2580 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1431 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2580 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1431) (b3 := 2580) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1429 * 1431 * 2580 ≤
      2 * (1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155) <
      (2 * n) * ((1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155) := by
    calc s * ((1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155)
        = s * (1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1429 * 1431 * 2580) := hlt
      _ ≤ n * (2 * (1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1428 * (1431 - 1) * (2580 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1431 ≤ p2) (hp3 : 1431 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1430 < p2 ^ a2 * 1431 :=
    sigmaPE_mul_sub_lt_of_le (b := 1431) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1430 < p3 ^ a3 * 1431 :=
    sigmaPE_mul_sub_lt_of_le (b := 1431) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1430 * 1430) <
      (p2 ^ a2 * p3 ^ a3) * (1431 * 1431) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1430 * 1430)
        = (sigmaPE p2 a2 * 1430) * (sigmaPE p3 a3 * 1430) := by ring
      _ < (p2 ^ a2 * 1431) * (p3 ^ a3 * 1431) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1431 * 1431) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1431 * 1431) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1430 * 1430) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1431 * 1431)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1430 * 1430)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1430 * 1430) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1429, in decreasing order. -/
private def base11 : List ℕ :=
  [
   676152785, 405691671, 289779765, 184405305, 135230557, 96593255, 61468435, 57955953,
   36881061, 26343615, 19318651, 12293687, 8781205, 5268723, 1756241, 1650495,
   1419495, 550165, 473165, 330099, 283899, 235785, 202785, 150045,
   129045, 110033, 94633, 78595, 67595, 50015, 47157, 43015,
   40557, 30009, 25809, 21435, 18435, 15719, 13519, 10003,
   8603, 7145, 6145, 4287, 3687, 1429, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1429, in decreasing order. -/
private def base21 : List ℕ :=
  [
   830991772765, 498595063659, 356139331185, 226634119845, 166198354553, 118713110395, 75544706615, 71227866237,
   45326823969, 32376302835, 23742622079, 15108941323, 10792100945, 6475260567, 2158420189, 2028458355,
   1744559355, 676152785, 581519785, 405691671, 348911871, 289779765, 249222765, 184405305,
   158596305, 135230557, 116303957, 96593255, 83074255, 61468435, 57955953, 52865435,
   49844553, 36881061, 31719261, 26343615, 22656615, 19318651, 16614851, 12293687,
   10573087, 8781205, 7552205, 5268723, 4531323, 1756241, 1650495, 1510441,
   1419495, 550165, 473165, 330099, 283899, 235785, 202785, 150045,
   129045, 110033, 94633, 78595, 67595, 50015, 47157, 43015,
   40557, 30009, 25809, 21435, 18435, 15719, 13519, 10003,
   8603, 7145, 6145, 4287, 3687, 1429, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1429 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   966222329765, 579733397859, 414095284185, 263515180845, 193244465953, 138031761395, 87838393615, 82819056837,
   52703036169, 37645025835, 27606352279, 17567678723, 12548341945, 7529005167, 2509668389, 2358557355,
   2028458355, 786185785, 676152785, 471711471, 405691671, 336936765, 289779765, 214414305,
   184405305, 157237157, 135230557, 112312255, 96593255, 71471435, 67387353, 61468435,
   57955953, 42882861, 36881061, 30630615, 26343615, 22462451, 19318651, 14294287,
   12293687, 10210205, 8781205, 6126123, 5268723, 2042041, 1756241, 1650495,
   1419495, 550165, 473165, 330099, 283899, 235785, 202785, 150045,
   129045, 110033, 94633, 78595, 67595, 50015, 47157, 43015,
   40557, 30009, 25809, 21435, 18435, 15719, 13519, 10003,
   8603, 7145, 6145, 4287, 3687, 1429, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1429 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1429 a) &&
  decide (1843 ≤ d1) &&
  decide (2024047245 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1843) && decide (S - 1843 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (411 ≤ iv.2)) &&
  (List.range 154).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1842) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1429,1,false)] 1431 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1429, a1)]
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
  rcases hys with ⟨hp2_1431, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1429 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1429) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1433 : 1433 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1429 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1840 := p2_lt_1840 hp23 hAb_raw
  have hp3_lt : p3 < 2580 := p3_lt_2580 hp2_1431 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1431 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1429 ≤ 1429 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1429) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1429 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1429 * 1431 * 1433 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1429 ^ 3 ≤ 1429 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1429 ^ 3 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1429 ^ 3 * 1431 * 1433 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1429 ^ 2 * 1431 * 1433 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1429 ^ 2))
        (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1429 ^ 2 * 1431 * 1433 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1429))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1429 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1429 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1843 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2024047245 ≤ S0 := of_decide_eq_true hS0_b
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
  have hndvd_d1 : ∀ p, p.Prime → 1431 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1431
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1843 (lifted interval) vs Δ < 1843 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1843 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1843 + p2 * 1843 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1431; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2024047245 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1843 + p3 * 1843 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1433; omega) hndvd_A1_p3 hstep3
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
        have hhi : 411 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 3 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 411 := by clear * - hp2_1431 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1429,1,false)] 1431 2 (10^21) := boxC.down

end Box1229x1429

namespace Box1229x1433

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1432 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1433 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1433 a1 * 1432 < 1433 ^ a1 * 1433 :=
    sigmaPE_mul_sub_lt_of_le (b := 1433) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1432 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1433 a1 * 1432)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1433 ^ a1 * 1433)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1433 * b2 * b3) := by ring

private lemma p2_lt_1837 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1837 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1837) (b3 := 1839) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1433 * 1837 * 1839 ≤
      2 * (1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155) <
      (2 * n) * ((1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155) := by
    calc s * ((1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155)
        = s * (1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1433 * 1837 * 1839) := hlt
      _ ≤ n * (2 * (1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1432 * (1837 - 1) * (1839 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2555 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1435 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2555 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1435) (b3 := 2555) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1433 * 1435 * 2555 ≤
      2 * (1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155) <
      (2 * n) * ((1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155) := by
    calc s * ((1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155)
        = s * (1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1433 * 1435 * 2555) := hlt
      _ ≤ n * (2 * (1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1432 * (1435 - 1) * (2555 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1435 ≤ p2) (hp3 : 1435 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1434 < p2 ^ a2 * 1435 :=
    sigmaPE_mul_sub_lt_of_le (b := 1435) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1434 < p3 ^ a3 * 1435 :=
    sigmaPE_mul_sub_lt_of_le (b := 1435) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1434 * 1434) <
      (p2 ^ a2 * p3 ^ a3) * (1435 * 1435) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1434 * 1434)
        = (sigmaPE p2 a2 * 1434) * (sigmaPE p3 a3 * 1434) := by ring
      _ < (p2 ^ a2 * 1435) * (p3 ^ a3 * 1435) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1435 * 1435) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1435 * 1435) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1434 * 1434) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1435 * 1435)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1434 * 1434)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1434 * 1434) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1433, in decreasing order. -/
private def base11 : List ℕ :=
  [
   678045445, 406827267, 290590905, 184921485, 135609089, 96863635, 61640495, 58118181,
   36984297, 26417355, 19372727, 12328099, 8805785, 5283471, 1761157, 1655115,
   1419495, 551705, 473165, 331023, 283899, 236445, 202785, 150465,
   129045, 110341, 94633, 78815, 67595, 50155, 47289, 43015,
   40557, 30093, 25809, 21495, 18435, 15763, 13519, 10031,
   8603, 7165, 6145, 4299, 3687, 1433, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1433, in decreasing order. -/
private def base21 : List ℕ :=
  [
   833317851905, 499990711143, 357136222245, 227268505065, 166663570381, 119045407415, 75756168355, 71427244449,
   45453701013, 32466929295, 23809081483, 15151233671, 10822309765, 6493385859, 2164461953, 2034136335,
   1744559355, 678045445, 581519785, 406827267, 348911871, 290590905, 249222765, 184921485,
   158596305, 135609089, 116303957, 96863635, 83074255, 61640495, 58118181, 52865435,
   49844553, 36984297, 31719261, 26417355, 22656615, 19372727, 16614851, 12328099,
   10573087, 8805785, 7552205, 5283471, 4531323, 1761157, 1655115, 1510441,
   1419495, 551705, 473165, 331023, 283899, 236445, 202785, 150465,
   129045, 110341, 94633, 78815, 67595, 50155, 47289, 43015,
   40557, 30093, 25809, 21495, 18435, 15763, 13519, 10031,
   8603, 7165, 6145, 4299, 3687, 1433, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1433 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   971639122685, 582983473611, 416416766865, 264992488005, 194327824537, 138805588955, 88330829335, 83283353373,
   52998497601, 37856069715, 27761117791, 17666165867, 12618689905, 7571213943, 2523737981, 2371779795,
   2034136335, 790593265, 678045445, 474355959, 406827267, 338825685, 290590905, 215616345,
   184921485, 158118653, 135609089, 112941895, 96863635, 71872115, 67765137, 61640495,
   58118181, 43123269, 36984297, 30802335, 26417355, 22588379, 19372727, 14374423,
   12328099, 10267445, 8805785, 6160467, 5283471, 2053489, 1761157, 1655115,
   1419495, 551705, 473165, 331023, 283899, 236445, 202785, 150465,
   129045, 110341, 94633, 78815, 67595, 50155, 47289, 43015,
   40557, 30093, 25809, 21495, 18435, 15763, 13519, 10031,
   8603, 7165, 6145, 4299, 3687, 1433, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1433 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1433 a) &&
  decide (1843 ≤ d1) &&
  decide (2029704945 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1843) && decide (S - 1843 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 6) && decide (407 ≤ iv.2)) &&
  (List.range 154).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1842) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1433,1,false)] 1435 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1433, a1)]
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
  rcases hys with ⟨hp2_1435, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1433 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1433) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1437 : 1437 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1433 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1837 := p2_lt_1837 hp23 hAb_raw
  have hp3_lt : p3 < 2555 := p3_lt_2555 hp2_1435 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1435 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1433 ≤ 1433 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1433) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1433 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1433 * 1435 * 1437 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1433 ^ 3 ≤ 1433 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1433 ^ 3 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1433 ^ 3 * 1435 * 1437 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1433 ^ 2 * 1435 * 1437 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1433 ^ 2))
        (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1433 ^ 2 * 1435 * 1437 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1433))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1433 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1433 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1843 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2029704945 ≤ S0 := of_decide_eq_true hS0_b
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
  have hndvd_d1 : ∀ p, p.Prime → 1435 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1435
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1843 (lifted interval) vs Δ < 1843 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1843 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1843 + p2 * 1843 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1435; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2029704945 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1843 + p3 * 1843 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1437; omega) hndvd_A1_p3 hstep3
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
        have hlo : iv.1 ≤ 6 := of_decide_eq_true hcond.1
        have hhi : 407 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 6 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 407 := by clear * - hp2_1435 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1433,1,false)] 1435 2 (10^21) := boxC.down

end Box1229x1433

namespace Box1229x1439

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1438 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1439 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1439 a1 * 1438 < 1439 ^ a1 * 1439 :=
    sigmaPE_mul_sub_lt_of_le (b := 1439) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1438 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1439 a1 * 1438)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1439 ^ a1 * 1439)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1439 * b2 * b3) := by ring

private lemma p2_lt_1832 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1832 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1832) (b3 := 1834) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1439 * 1832 * 1834 ≤
      2 * (1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155) <
      (2 * n) * ((1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155) := by
    calc s * ((1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155)
        = s * (1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1439 * 1832 * 1834) := hlt
      _ ≤ n * (2 * (1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1438 * (1832 - 1) * (1834 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2517 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1441 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2517 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1441) (b3 := 2517) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1439 * 1441 * 2517 ≤
      2 * (1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155) <
      (2 * n) * ((1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155) := by
    calc s * ((1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155)
        = s * (1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1439 * 1441 * 2517) := hlt
      _ ≤ n * (2 * (1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1438 * (1441 - 1) * (2517 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1441 ≤ p2) (hp3 : 1441 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1440 < p2 ^ a2 * 1441 :=
    sigmaPE_mul_sub_lt_of_le (b := 1441) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1440 < p3 ^ a3 * 1441 :=
    sigmaPE_mul_sub_lt_of_le (b := 1441) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1440 * 1440) <
      (p2 ^ a2 * p3 ^ a3) * (1441 * 1441) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1440 * 1440)
        = (sigmaPE p2 a2 * 1440) * (sigmaPE p3 a3 * 1440) := by ring
      _ < (p2 ^ a2 * 1441) * (p3 ^ a3 * 1441) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1441 * 1441) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1441 * 1441) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1440 * 1440) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1441 * 1441)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1440 * 1440)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1440 * 1440) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1439, in decreasing order. -/
private def base11 : List ℕ :=
  [
   680884435, 408530661, 291807615, 185695755, 136176887, 97269205, 61898585, 58361523,
   37139151, 26527965, 19453841, 12379717, 8842655, 5305593, 1768531, 1662045,
   1419495, 554015, 473165, 332409, 283899, 237435, 202785, 151095,
   129045, 110803, 94633, 79145, 67595, 50365, 47487, 43015,
   40557, 30219, 25809, 21585, 18435, 15829, 13519, 10073,
   8603, 7195, 6145, 4317, 3687, 1439, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1439, in decreasing order. -/
private def base21 : List ℕ :=
  [
   836806970615, 502084182369, 358631558835, 228220082895, 167361394123, 119543852945, 76073360965, 71726311767,
   45644016579, 32602868985, 23908770589, 15214672193, 10867622995, 6520573797, 2173524599, 2042653305,
   1744559355, 680884435, 581519785, 408530661, 348911871, 291807615, 249222765, 185695755,
   158596305, 136176887, 116303957, 97269205, 83074255, 61898585, 58361523, 52865435,
   49844553, 37139151, 31719261, 26527965, 22656615, 19453841, 16614851, 12379717,
   10573087, 8842655, 7552205, 5305593, 4531323, 1768531, 1662045, 1510441,
   1419495, 554015, 473165, 332409, 283899, 237435, 202785, 151095,
   129045, 110803, 94633, 79145, 67595, 50365, 47487, 43015,
   40557, 30219, 25809, 21585, 18435, 15829, 13519, 10073,
   8603, 7195, 6145, 4317, 3687, 1439, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1439 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   979792701965, 587875621179, 419911157985, 267216191445, 195958540393, 139970385995, 89072063815, 83982231597,
   53443238289, 38173741635, 27994077199, 17814412763, 12724580545, 7634748327, 2544916109, 2391682755,
   2042653305, 797227585, 680884435, 478336551, 408530661, 341668965, 291807615, 217425705,
   185695755, 159445517, 136176887, 113889655, 97269205, 72475235, 68333793, 61898585,
   58361523, 43485141, 37139151, 31060815, 26527965, 22777931, 19453841, 14495047,
   12379717, 10353605, 8842655, 6212163, 5305593, 2070721, 1768531, 1662045,
   1419495, 554015, 473165, 332409, 283899, 237435, 202785, 151095,
   129045, 110803, 94633, 79145, 67595, 50365, 47487, 43015,
   40557, 30219, 25809, 21585, 18435, 15829, 13519, 10073,
   8603, 7195, 6145, 4317, 3687, 1439, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1439 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1439 a) &&
  decide (1843 ≤ d1) &&
  decide (2038191495 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1843) && decide (S - 1843 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 11) && decide (401 ≤ iv.2)) &&
  (List.range 154).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1842) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1439,1,false)] 1441 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1439, a1)]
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
  rcases hys with ⟨hp2_1441, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1439 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1439) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1443 : 1443 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1439 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1832 := p2_lt_1832 hp23 hAb_raw
  have hp3_lt : p3 < 2517 := p3_lt_2517 hp2_1441 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1441 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1439 ≤ 1439 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1439) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1439 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1439 * 1441 * 1443 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1439 ^ 3 ≤ 1439 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1439 ^ 3 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1439 ^ 3 * 1441 * 1443 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1439 ^ 2 * 1441 * 1443 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1439 ^ 2))
        (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1439 ^ 2 * 1441 * 1443 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1439))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1439 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1439 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1843 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2038191495 ≤ S0 := of_decide_eq_true hS0_b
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
  have hndvd_d1 : ∀ p, p.Prime → 1441 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1441
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1843 (lifted interval) vs Δ < 1843 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1843 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1843 + p2 * 1843 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1441; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2038191495 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1843 + p3 * 1843 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1443; omega) hndvd_A1_p3 hstep3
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
        have hlo : iv.1 ≤ 11 := of_decide_eq_true hcond.1
        have hhi : 401 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 11 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 401 := by clear * - hp2_1441 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1439,1,false)] 1441 2 (10^21) := boxC.down

end Box1229x1439

namespace Box1229x1447

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1446 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1447 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1447 a1 * 1446 < 1447 ^ a1 * 1447 :=
    sigmaPE_mul_sub_lt_of_le (b := 1447) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1446 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1447 a1 * 1446)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1447 ^ a1 * 1447)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1447 * b2 * b3) := by ring

private lemma p2_lt_1826 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1826 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1826) (b3 := 1828) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1447 * 1826 * 1828 ≤
      2 * (1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155) <
      (2 * n) * ((1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155) := by
    calc s * ((1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155)
        = s * (1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1447 * 1826 * 1828) := hlt
      _ ≤ n * (2 * (1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1446 * (1826 - 1) * (1828 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2470 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1449 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2470 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1449) (b3 := 2470) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1447 * 1449 * 2470 ≤
      2 * (1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155) <
      (2 * n) * ((1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155) := by
    calc s * ((1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155)
        = s * (1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1447 * 1449 * 2470) := hlt
      _ ≤ n * (2 * (1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1446 * (1449 - 1) * (2470 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1449 ≤ p2) (hp3 : 1449 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1448 < p2 ^ a2 * 1449 :=
    sigmaPE_mul_sub_lt_of_le (b := 1449) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1448 < p3 ^ a3 * 1449 :=
    sigmaPE_mul_sub_lt_of_le (b := 1449) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1448 * 1448) <
      (p2 ^ a2 * p3 ^ a3) * (1449 * 1449) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1448 * 1448)
        = (sigmaPE p2 a2 * 1448) * (sigmaPE p3 a3 * 1448) := by ring
      _ < (p2 ^ a2 * 1449) * (p3 ^ a3 * 1449) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1449 * 1449) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1449 * 1449) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1448 * 1448) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1449 * 1449)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1448 * 1448)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1448 * 1448) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1447, in decreasing order. -/
private def base11 : List ℕ :=
  [
   684669755, 410801853, 293429895, 186728115, 136933951, 97809965, 62242705, 58685979,
   37345623, 26675445, 19561993, 12448541, 8891815, 5335089, 1778363, 1671285,
   1419495, 557095, 473165, 334257, 283899, 238755, 202785, 151935,
   129045, 111419, 94633, 79585, 67595, 50645, 47751, 43015,
   40557, 30387, 25809, 21705, 18435, 15917, 13519, 10129,
   8603, 7235, 6145, 4341, 3687, 1447, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1447, in decreasing order. -/
private def base21 : List ℕ :=
  [
   841459128895, 504875477337, 360625340955, 229488853335, 168291825779, 120208446985, 76496284445, 72125068191,
   45897770667, 32784121905, 24041689397, 15299256889, 10928040635, 6556824381, 2185608127, 2054009265,
   1744559355, 684669755, 581519785, 410801853, 348911871, 293429895, 249222765, 186728115,
   158596305, 136933951, 116303957, 97809965, 83074255, 62242705, 58685979, 52865435,
   49844553, 37345623, 31719261, 26675445, 22656615, 19561993, 16614851, 12448541,
   10573087, 8891815, 7552205, 5335089, 4531323, 1778363, 1671285, 1510441,
   1419495, 557095, 473165, 334257, 283899, 238755, 202785, 151935,
   129045, 111419, 94633, 79585, 67595, 50645, 47751, 43015,
   40557, 30387, 25809, 21705, 18435, 15917, 13519, 10129,
   8603, 7235, 6145, 4341, 3687, 1447, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1447 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   990717135485, 594430281291, 424593058065, 270195582405, 198143427097, 141531019355, 90065194135, 84918611613,
   54039116481, 38599368915, 28306203871, 18013038827, 12866456305, 7719873783, 2573291261, 2418349395,
   2054009265, 806116465, 684669755, 483669879, 410801853, 345478485, 293429895, 219849945,
   186728115, 161223293, 136933951, 115159495, 97809965, 73283315, 69095697, 62242705,
   58685979, 43969989, 37345623, 31407135, 26675445, 23031899, 19561993, 14656663,
   12448541, 10469045, 8891815, 6281427, 5335089, 2093809, 1778363, 1671285,
   1419495, 557095, 473165, 334257, 283899, 238755, 202785, 151935,
   129045, 111419, 94633, 79585, 67595, 50645, 47751, 43015,
   40557, 30387, 25809, 21705, 18435, 15917, 13519, 10129,
   8603, 7235, 6145, 4341, 3687, 1447, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1447 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1447 a) &&
  decide (1831 ≤ d1) &&
  decide (2049506895 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1831) && decide (S - 1831 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 5) && decide (381 ≤ iv.2)) &&
  (List.range 153).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1830) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1447,1,false)] 1449 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1447, a1)]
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
  rcases hys with ⟨hp2_1449, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1447 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1447) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1451 : 1451 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1447 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1826 := p2_lt_1826 hp23 hAb_raw
  have hp3_lt : p3 < 2470 := p3_lt_2470 hp2_1449 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1449 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1447 ≤ 1447 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1447) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1447 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1447 * 1449 * 1451 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1447 ^ 3 ≤ 1447 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1447 ^ 3 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1447 ^ 3 * 1449 * 1451 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1447 ^ 2 * 1449 * 1451 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1447 ^ 2))
        (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1447 ^ 2 * 1449 * 1451 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1447))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1447 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1447 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1831 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2049506895 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1831 ≤ t → t ≤ (∑ d ∈ A0, d) - 1831 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1831 := of_decide_eq_true hcond.1
    have hhi : S0 - 1831 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1449 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1449
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1831 (lifted interval) vs Δ < 1831 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1831 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1831 + p2 * 1831 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1449; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2049506895 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1831 + p3 * 1831 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1451; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1831 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1831 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 153 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1830: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1830 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 5 := of_decide_eq_true hcond.1
        have hhi : 381 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 5 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 381 := by clear * - hp2_1449 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1447,1,false)] 1449 2 (10^21) := boxC.down

end Box1229x1447

namespace Box1229x1451

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1450 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1451 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1451 a1 * 1450 < 1451 ^ a1 * 1451 :=
    sigmaPE_mul_sub_lt_of_le (b := 1451) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1450 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1451 a1 * 1450)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1451 ^ a1 * 1451)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1451 * b2 * b3) := by ring

private lemma p2_lt_1823 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1823 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1823) (b3 := 1825) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1451 * 1823 * 1825 ≤
      2 * (1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155) <
      (2 * n) * ((1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155) := by
    calc s * ((1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155)
        = s * (1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1451 * 1823 * 1825) := hlt
      _ ≤ n * (2 * (1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1450 * (1823 - 1) * (1825 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2447 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1453 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2447 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1453) (b3 := 2447) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1451 * 1453 * 2447 ≤
      2 * (1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155) <
      (2 * n) * ((1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155) := by
    calc s * ((1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155)
        = s * (1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1451 * 1453 * 2447) := hlt
      _ ≤ n * (2 * (1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1450 * (1453 - 1) * (2447 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1453 ≤ p2) (hp3 : 1453 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1452 < p2 ^ a2 * 1453 :=
    sigmaPE_mul_sub_lt_of_le (b := 1453) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1452 < p3 ^ a3 * 1453 :=
    sigmaPE_mul_sub_lt_of_le (b := 1453) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1452 * 1452) <
      (p2 ^ a2 * p3 ^ a3) * (1453 * 1453) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1452 * 1452)
        = (sigmaPE p2 a2 * 1452) * (sigmaPE p3 a3 * 1452) := by ring
      _ < (p2 ^ a2 * 1453) * (p3 ^ a3 * 1453) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1453 * 1453) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1453 * 1453) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1452 * 1452) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1453 * 1453)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1452 * 1452)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1452 * 1452) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1451, in decreasing order. -/
private def base11 : List ℕ :=
  [
   686562415, 411937449, 294241035, 187244295, 137312483, 98080345, 62414765, 58848207,
   37448859, 26749185, 19616069, 12482953, 8916395, 5349837, 1783279, 1675905,
   1419495, 558635, 473165, 335181, 283899, 239415, 202785, 152355,
   129045, 111727, 94633, 79805, 67595, 50785, 47883, 43015,
   40557, 30471, 25809, 21765, 18435, 15961, 13519, 10157,
   8603, 7255, 6145, 4353, 3687, 1451, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1451, in decreasing order. -/
private def base21 : List ℕ :=
  [
   843785208035, 506271124821, 361622232015, 230123238555, 168757041607, 120540744005, 76707746185, 72324446403,
   46024647711, 32874748365, 24108148801, 15341549237, 10958249455, 6574949673, 2191649891, 2059687245,
   1744559355, 686562415, 581519785, 411937449, 348911871, 294241035, 249222765, 187244295,
   158596305, 137312483, 116303957, 98080345, 83074255, 62414765, 58848207, 52865435,
   49844553, 37448859, 31719261, 26749185, 22656615, 19616069, 16614851, 12482953,
   10573087, 8916395, 7552205, 5349837, 4531323, 1783279, 1675905, 1510441,
   1419495, 558635, 473165, 335181, 283899, 239415, 202785, 152355,
   129045, 111727, 94633, 79805, 67595, 50785, 47883, 43015,
   40557, 30471, 25809, 21765, 18435, 15961, 13519, 10157,
   8603, 7255, 6145, 4353, 3687, 1451, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1451 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   996202064165, 597721238499, 426943741785, 271691472045, 199240412833, 142314580595, 90563824015, 85388748357,
   54338294409, 38813067435, 28462916119, 18112764803, 12937689145, 7762613487, 2587537829, 2431738155,
   2059687245, 810579385, 686562415, 486347631, 411937449, 347391165, 294241035, 221067105,
   187244295, 162115877, 137312483, 115797055, 98080345, 73689035, 69478233, 62414765,
   58848207, 44213421, 37448859, 31581015, 26749185, 23159411, 19616069, 14737807,
   12482953, 10527005, 8916395, 6316203, 5349837, 2105401, 1783279, 1675905,
   1419495, 558635, 473165, 335181, 283899, 239415, 202785, 152355,
   129045, 111727, 94633, 79805, 67595, 50785, 47883, 43015,
   40557, 30471, 25809, 21765, 18435, 15961, 13519, 10157,
   8603, 7255, 6145, 4353, 3687, 1451, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1451 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1451 a) &&
  decide (1831 ≤ d1) &&
  decide (2055164595 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1831) && decide (S - 1831 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 8) && decide (377 ≤ iv.2)) &&
  (List.range 153).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1830) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1451,1,false)] 1453 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1451, a1)]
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
  rcases hys with ⟨hp2_1453, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1451 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1451) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1455 : 1455 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1451 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1823 := p2_lt_1823 hp23 hAb_raw
  have hp3_lt : p3 < 2447 := p3_lt_2447 hp2_1453 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1453 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1451 ≤ 1451 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1451) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1451 * 1453 * 1455 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1451 * 1453 * 1455 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1451 ^ 3 ≤ 1451 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1451 ^ 3 * 1453 * 1455 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1451 ^ 3 * 1453 * 1455 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1451 ^ 2 * 1453 * 1455 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1451 ^ 2))
        (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1451 ^ 2 * 1453 * 1455 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1451))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1451 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1451 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1831 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2055164595 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1831 ≤ t → t ≤ (∑ d ∈ A0, d) - 1831 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1831 := of_decide_eq_true hcond.1
    have hhi : S0 - 1831 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1453 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1453
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1831 (lifted interval) vs Δ < 1831 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1831 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1831 + p2 * 1831 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1453; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2055164595 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1831 + p3 * 1831 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1455; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1831 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1831 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 153 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1830: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1830 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 8 := of_decide_eq_true hcond.1
        have hhi : 377 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 8 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 377 := by clear * - hp2_1453 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1451,1,false)] 1453 2 (10^21) := boxC.down

end Box1229x1451

namespace Box1229x1453

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1452 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1453 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1453 a1 * 1452 < 1453 ^ a1 * 1453 :=
    sigmaPE_mul_sub_lt_of_le (b := 1453) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1452 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1453 a1 * 1452)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1453 ^ a1 * 1453)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1453 * b2 * b3) := by ring

private lemma p2_lt_1821 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1821 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1821) (b3 := 1823) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1453 * 1821 * 1823 ≤
      2 * (1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155) <
      (2 * n) * ((1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155) := by
    calc s * ((1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155)
        = s * (1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1453 * 1821 * 1823) := hlt
      _ ≤ n * (2 * (1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1452 * (1821 - 1) * (1823 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2435 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1455 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2435 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1455) (b3 := 2435) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1453 * 1455 * 2435 ≤
      2 * (1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155) <
      (2 * n) * ((1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155) := by
    calc s * ((1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155)
        = s * (1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1453 * 1455 * 2435) := hlt
      _ ≤ n * (2 * (1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1452 * (1455 - 1) * (2435 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1455 ≤ p2) (hp3 : 1455 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1454 < p2 ^ a2 * 1455 :=
    sigmaPE_mul_sub_lt_of_le (b := 1455) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1454 < p3 ^ a3 * 1455 :=
    sigmaPE_mul_sub_lt_of_le (b := 1455) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1454 * 1454) <
      (p2 ^ a2 * p3 ^ a3) * (1455 * 1455) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1454 * 1454)
        = (sigmaPE p2 a2 * 1454) * (sigmaPE p3 a3 * 1454) := by ring
      _ < (p2 ^ a2 * 1455) * (p3 ^ a3 * 1455) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1455 * 1455) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1455 * 1455) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1454 * 1454) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1455 * 1455)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1454 * 1454)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1454 * 1454) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1453, in decreasing order. -/
private def base11 : List ℕ :=
  [
   687508745, 412505247, 294646605, 187502385, 137501749, 98215535, 62500795, 58929321,
   37500477, 26786055, 19643107, 12500159, 8928685, 5357211, 1785737, 1678215,
   1419495, 559405, 473165, 335643, 283899, 239745, 202785, 152565,
   129045, 111881, 94633, 79915, 67595, 50855, 47949, 43015,
   40557, 30513, 25809, 21795, 18435, 15983, 13519, 10171,
   8603, 7265, 6145, 4359, 3687, 1453, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1453, in decreasing order. -/
private def base21 : List ℕ :=
  [
   844948247605, 506968948563, 362120677545, 230440431165, 168989649521, 120706892515, 76813477055, 72424135509,
   46088086233, 32920061595, 24141378503, 15362695411, 10973353865, 6584012319, 2194670773, 2062526235,
   1744559355, 687508745, 581519785, 412505247, 348911871, 294646605, 249222765, 187502385,
   158596305, 137501749, 116303957, 98215535, 83074255, 62500795, 58929321, 52865435,
   49844553, 37500477, 31719261, 26786055, 22656615, 19643107, 16614851, 12500159,
   10573087, 8928685, 7552205, 5357211, 4531323, 1785737, 1678215, 1510441,
   1419495, 559405, 473165, 335643, 283899, 239745, 202785, 152565,
   129045, 111881, 94633, 79915, 67595, 50855, 47949, 43015,
   40557, 30513, 25809, 21795, 18435, 15983, 13519, 10171,
   8603, 7265, 6145, 4359, 3687, 1453, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1453 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   998950206485, 599370123891, 428121517065, 272440965405, 199790041297, 142707172355, 90813655135, 85624303413,
   54488193081, 38920137915, 28541434471, 18162731027, 12973379305, 7784027583, 2594675861, 2438446395,
   2062526235, 812815465, 687508745, 487689279, 412505247, 348349485, 294646605, 221676945,
   187502385, 162563093, 137501749, 116116495, 98215535, 73892315, 69669897, 62500795,
   58929321, 44335389, 37500477, 31668135, 26786055, 23223299, 19643107, 14778463,
   12500159, 10556045, 8928685, 6333627, 5357211, 2111209, 1785737, 1678215,
   1419495, 559405, 473165, 335643, 283899, 239745, 202785, 152565,
   129045, 111881, 94633, 79915, 67595, 50855, 47949, 43015,
   40557, 30513, 25809, 21795, 18435, 15983, 13519, 10171,
   8603, 7265, 6145, 4359, 3687, 1453, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1453 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1453 a) &&
  decide (1831 ≤ d1) &&
  decide (2057993445 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1831) && decide (S - 1831 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 10) && decide (375 ≤ iv.2)) &&
  (List.range 153).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1830) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1453,1,false)] 1455 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1453, a1)]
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
  rcases hys with ⟨hp2_1455, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1453 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1453) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1457 : 1457 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1453 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1821 := p2_lt_1821 hp23 hAb_raw
  have hp3_lt : p3 < 2435 := p3_lt_2435 hp2_1455 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1455 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1453 ≤ 1453 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1453) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1453 * 1455 * 1457 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1453 * 1455 * 1457 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1453 ^ 3 ≤ 1453 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1453 ^ 3 * 1455 * 1457 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1453 ^ 3 * 1455 * 1457 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1453 ^ 2 * 1455 * 1457 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1453 ^ 2))
        (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1453 ^ 2 * 1455 * 1457 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1453))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1453 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1453 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1831 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2057993445 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1831 ≤ t → t ≤ (∑ d ∈ A0, d) - 1831 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1831 := of_decide_eq_true hcond.1
    have hhi : S0 - 1831 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1455 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1455
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1831 (lifted interval) vs Δ < 1831 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1831 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1831 + p2 * 1831 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1455; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2057993445 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1831 + p3 * 1831 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1457; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1831 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1831 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 153 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1830: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1830 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 10 := of_decide_eq_true hcond.1
        have hhi : 375 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 10 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 375 := by clear * - hp2_1455 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1453,1,false)] 1455 2 (10^21) := boxC.down

end Box1229x1453

namespace Box1229x1459

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1458 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1459 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1459 a1 * 1458 < 1459 ^ a1 * 1459 :=
    sigmaPE_mul_sub_lt_of_le (b := 1459) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1458 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1459 a1 * 1458)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1459 ^ a1 * 1459)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1459 * b2 * b3) := by ring

private lemma p2_lt_1816 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1816 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1816) (b3 := 1818) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1459 * 1816 * 1818 ≤
      2 * (1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155) <
      (2 * n) * ((1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155) := by
    calc s * ((1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155)
        = s * (1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1459 * 1816 * 1818) := hlt
      _ ≤ n * (2 * (1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1458 * (1816 - 1) * (1818 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2402 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1461 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2402 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1461) (b3 := 2402) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1459 * 1461 * 2402 ≤
      2 * (1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155) <
      (2 * n) * ((1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155) := by
    calc s * ((1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155)
        = s * (1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1459 * 1461 * 2402) := hlt
      _ ≤ n * (2 * (1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1458 * (1461 - 1) * (2402 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1461 ≤ p2) (hp3 : 1461 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1460 < p2 ^ a2 * 1461 :=
    sigmaPE_mul_sub_lt_of_le (b := 1461) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1460 < p3 ^ a3 * 1461 :=
    sigmaPE_mul_sub_lt_of_le (b := 1461) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1460 * 1460) <
      (p2 ^ a2 * p3 ^ a3) * (1461 * 1461) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1460 * 1460)
        = (sigmaPE p2 a2 * 1460) * (sigmaPE p3 a3 * 1460) := by ring
      _ < (p2 ^ a2 * 1461) * (p3 ^ a3 * 1461) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1461 * 1461) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1461 * 1461) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1460 * 1460) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1461 * 1461)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1460 * 1460)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1460 * 1460) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1459, in decreasing order. -/
private def base11 : List ℕ :=
  [
   690347735, 414208641, 295863315, 188276655, 138069547, 98621105, 62758885, 59172663,
   37655331, 26896665, 19724221, 12551777, 8965555, 5379333, 1793111, 1685145,
   1419495, 561715, 473165, 337029, 283899, 240735, 202785, 153195,
   129045, 112343, 94633, 80245, 67595, 51065, 48147, 43015,
   40557, 30639, 25809, 21885, 18435, 16049, 13519, 10213,
   8603, 7295, 6145, 4377, 3687, 1459, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1459, in decreasing order. -/
private def base21 : List ℕ :=
  [
   848437366315, 509062419789, 363616014135, 231392008995, 169687473263, 121205338045, 77130669665, 72723202827,
   46278401799, 33056001285, 24241067609, 15426133933, 11018667095, 6611200257, 2203733419, 2071043205,
   1744559355, 690347735, 581519785, 414208641, 348911871, 295863315, 249222765, 188276655,
   158596305, 138069547, 116303957, 98621105, 83074255, 62758885, 59172663, 52865435,
   49844553, 37655331, 31719261, 26896665, 22656615, 19724221, 16614851, 12551777,
   10573087, 8965555, 7552205, 5379333, 4531323, 1793111, 1685145, 1510441,
   1419495, 561715, 473165, 337029, 283899, 240735, 202785, 153195,
   129045, 112343, 94633, 80245, 67595, 51065, 48147, 43015,
   40557, 30639, 25809, 21885, 18435, 16049, 13519, 10213,
   8603, 7295, 6145, 4377, 3687, 1459, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1459 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   1007217345365, 604330407219, 431664576585, 274695639645, 201443469073, 143888192195, 91565213215, 86332915317,
   54939127929, 39242234235, 28777638439, 18313042643, 13080744745, 7848446847, 2616148949, 2458626555,
   2071043205, 819542185, 690347735, 491725311, 414208641, 351232365, 295863315, 223511505,
   188276655, 163908437, 138069547, 117077455, 98621105, 74503835, 70246473, 62758885,
   59172663, 44702301, 37655331, 31930215, 26896665, 23415491, 19724221, 14900767,
   12551777, 10643405, 8965555, 6386043, 5379333, 2128681, 1793111, 1685145,
   1419495, 561715, 473165, 337029, 283899, 240735, 202785, 153195,
   129045, 112343, 94633, 80245, 67595, 51065, 48147, 43015,
   40557, 30639, 25809, 21885, 18435, 16049, 13519, 10213,
   8603, 7295, 6145, 4377, 3687, 1459, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1459 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1459 a) &&
  decide (1819 ≤ d1) &&
  decide (2066479995 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1819) && decide (S - 1819 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (357 ≤ iv.2)) &&
  (List.range 152).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1818) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1459,1,false)] 1461 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1459, a1)]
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
  rcases hys with ⟨hp2_1461, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1459 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1459) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1463 : 1463 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1459 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1459 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1816 := p2_lt_1816 hp23 hAb_raw
  have hp3_lt : p3 < 2402 := p3_lt_2402 hp2_1461 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1461 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1459 ≤ 1459 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1459) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1459 * 1461 * 1463 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1461 hp2_le_pow)) (le_trans hp3_1463 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1459 * 1461 * 1463 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1459 ^ 3 ≤ 1459 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1459 ^ 3 * 1461 * 1463 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1461 hp2_le_pow)) (le_trans hp3_1463 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1459 ^ 3 * 1461 * 1463 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1459 ^ 2 * 1461 * 1463 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1459 ^ 2))
        (le_trans hp2_1461 hp2_le_pow)) (le_trans hp3_1463 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1459 ^ 2 * 1461 * 1463 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1459))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1459 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1459 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1819 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2066479995 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1819 ≤ t → t ≤ (∑ d ∈ A0, d) - 1819 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1819 := of_decide_eq_true hcond.1
    have hhi : S0 - 1819 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1461 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1461
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1819 (lifted interval) vs Δ < 1819 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1819 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1819 + p2 * 1819 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1461; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2066479995 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1819 + p3 * 1819 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1463; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1819 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1819 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 152 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1818: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1818 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
        have hhi : 357 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 3 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 357 := by clear * - hp2_1461 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1459,1,false)] 1461 2 (10^21) := boxC.down

end Box1229x1459

namespace Box1229x1471

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1470 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1471 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1471 a1 * 1470 < 1471 ^ a1 * 1471 :=
    sigmaPE_mul_sub_lt_of_le (b := 1471) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1470 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1471 a1 * 1470)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1471 ^ a1 * 1471)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1471 * b2 * b3) := by ring

private lemma p2_lt_1807 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1807 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1807) (b3 := 1809) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1471 * 1807 * 1809 ≤
      2 * (1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155) <
      (2 * n) * ((1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155) := by
    calc s * ((1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155)
        = s * (1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1471 * 1807 * 1809) := hlt
      _ ≤ n * (2 * (1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1470 * (1807 - 1) * (1809 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2340 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1473 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2340 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1473) (b3 := 2340) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1471 * 1473 * 2340 ≤
      2 * (1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155) <
      (2 * n) * ((1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155) := by
    calc s * ((1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155)
        = s * (1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1471 * 1473 * 2340) := hlt
      _ ≤ n * (2 * (1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1470 * (1473 - 1) * (2340 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1473 ≤ p2) (hp3 : 1473 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1472 < p2 ^ a2 * 1473 :=
    sigmaPE_mul_sub_lt_of_le (b := 1473) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1472 < p3 ^ a3 * 1473 :=
    sigmaPE_mul_sub_lt_of_le (b := 1473) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1472 * 1472) <
      (p2 ^ a2 * p3 ^ a3) * (1473 * 1473) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1472 * 1472)
        = (sigmaPE p2 a2 * 1472) * (sigmaPE p3 a3 * 1472) := by ring
      _ < (p2 ^ a2 * 1473) * (p3 ^ a3 * 1473) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1473 * 1473) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1473 * 1473) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1472 * 1472) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1473 * 1473)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1472 * 1472)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1472 * 1472) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1471, in decreasing order. -/
private def base11 : List ℕ :=
  [
   696025715, 417615429, 298296735, 189825195, 139205143, 99432245, 63275065, 59659347,
   37965039, 27117885, 19886449, 12655013, 9039295, 5423577, 1807859, 1699005,
   1419495, 566335, 473165, 339801, 283899, 242715, 202785, 154455,
   129045, 113267, 94633, 80905, 67595, 51485, 48543, 43015,
   40557, 30891, 25809, 22065, 18435, 16181, 13519, 10297,
   8603, 7355, 6145, 4413, 3687, 1471, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1471, in decreasing order. -/
private def base21 : List ℕ :=
  [
   855415603735, 513249362241, 366606687315, 233295164655, 171083120747, 122202229105, 77765054885, 73321337463,
   46659032931, 33327880665, 24440445821, 15553010977, 11109293555, 6665576133, 2221858711, 2088077145,
   1744559355, 696025715, 581519785, 417615429, 348911871, 298296735, 249222765, 189825195,
   158596305, 139205143, 116303957, 99432245, 83074255, 63275065, 59659347, 52865435,
   49844553, 37965039, 31719261, 27117885, 22656615, 19886449, 16614851, 12655013,
   10573087, 9039295, 7552205, 5423577, 4531323, 1807859, 1699005, 1510441,
   1419495, 566335, 473165, 339801, 283899, 242715, 202785, 154455,
   129045, 113267, 94633, 80905, 67595, 51485, 48543, 43015,
   40557, 30891, 25809, 22065, 18435, 16181, 13519, 10297,
   8603, 7355, 6145, 4413, 3687, 1471, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1471 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   1023853826765, 614312296059, 438794497185, 279232861845, 204770765353, 146264832395, 93077620615, 87758899437,
   55846572369, 39890408835, 29252966479, 18615524123, 13296802945, 7978081767, 2659360589, 2499236355,
   2088077145, 833078785, 696025715, 499847271, 417615429, 357033765, 298296735, 227203305,
   189825195, 166615757, 139205143, 119011255, 99432245, 75734435, 71406753, 63275065,
   59659347, 45440661, 37965039, 32457615, 27117885, 23802251, 19886449, 15146887,
   12655013, 10819205, 9039295, 6491523, 5423577, 2163841, 1807859, 1699005,
   1419495, 566335, 473165, 339801, 283899, 242715, 202785, 154455,
   129045, 113267, 94633, 80905, 67595, 51485, 48543, 43015,
   40557, 30891, 25809, 22065, 18435, 16181, 13519, 10297,
   8603, 7355, 6145, 4413, 3687, 1471, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1471 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1471 a) &&
  decide (1819 ≤ d1) &&
  decide (2083453095 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1819) && decide (S - 1819 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (345 ≤ iv.2)) &&
  (List.range 152).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1818) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1471,1,false)] 1473 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1471, a1)]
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
  rcases hys with ⟨hp2_1473, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1471 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1471) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1475 : 1475 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1471 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1471 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1807 := p2_lt_1807 hp23 hAb_raw
  have hp3_lt : p3 < 2340 := p3_lt_2340 hp2_1473 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1473 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1471 ≤ 1471 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1471) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1471 * 1473 * 1475 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1473 hp2_le_pow)) (le_trans hp3_1475 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1471 * 1473 * 1475 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1471 ^ 3 ≤ 1471 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1471 ^ 3 * 1473 * 1475 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1473 hp2_le_pow)) (le_trans hp3_1475 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1471 ^ 3 * 1473 * 1475 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1471 ^ 2 * 1473 * 1475 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1471 ^ 2))
        (le_trans hp2_1473 hp2_le_pow)) (le_trans hp3_1475 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1471 ^ 2 * 1473 * 1475 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1471))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1471 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1471 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1819 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2083453095 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1819 ≤ t → t ≤ (∑ d ∈ A0, d) - 1819 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1819 := of_decide_eq_true hcond.1
    have hhi : S0 - 1819 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1473 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1473
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1819 (lifted interval) vs Δ < 1819 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1819 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1819 + p2 * 1819 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1473; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2083453095 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1819 + p3 * 1819 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1475; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1819 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1819 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 152 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1818: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1818 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
        have hhi : 345 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 12 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 345 := by clear * - hp2_1473 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1471,1,false)] 1473 2 (10^21) := boxC.down

end Box1229x1471

namespace Box1229x1481

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1480 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1481 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1481 a1 * 1480 < 1481 ^ a1 * 1481 :=
    sigmaPE_mul_sub_lt_of_le (b := 1481) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1480 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1481 a1 * 1480)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1481 ^ a1 * 1481)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1481 * b2 * b3) := by ring

private lemma p2_lt_1800 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1800 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1800) (b3 := 1802) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1481 * 1800 * 1802 ≤
      2 * (1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155) <
      (2 * n) * ((1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155) := by
    calc s * ((1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155)
        = s * (1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1481 * 1800 * 1802) := hlt
      _ ≤ n * (2 * (1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1480 * (1800 - 1) * (1802 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2290 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1483 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2290 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1483) (b3 := 2290) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1481 * 1483 * 2290 ≤
      2 * (1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155) <
      (2 * n) * ((1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155) := by
    calc s * ((1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155)
        = s * (1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1481 * 1483 * 2290) := hlt
      _ ≤ n * (2 * (1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1480 * (1483 - 1) * (2290 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1483 ≤ p2) (hp3 : 1483 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1482 < p2 ^ a2 * 1483 :=
    sigmaPE_mul_sub_lt_of_le (b := 1483) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1482 < p3 ^ a3 * 1483 :=
    sigmaPE_mul_sub_lt_of_le (b := 1483) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1482 * 1482) <
      (p2 ^ a2 * p3 ^ a3) * (1483 * 1483) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1482 * 1482)
        = (sigmaPE p2 a2 * 1482) * (sigmaPE p3 a3 * 1482) := by ring
      _ < (p2 ^ a2 * 1483) * (p3 ^ a3 * 1483) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1483 * 1483) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1483 * 1483) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1482 * 1482) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1483 * 1483)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1482 * 1482)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1482 * 1482) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1481, in decreasing order. -/
private def base11 : List ℕ :=
  [
   700757365, 420454419, 300324585, 191115645, 140151473, 100108195, 63705215, 60064917,
   38223129, 27302235, 20021639, 12741043, 9100745, 5460447, 1820149, 1710555,
   1419495, 570185, 473165, 342111, 283899, 244365, 202785, 155505,
   129045, 114037, 94633, 81455, 67595, 51835, 48873, 43015,
   40557, 31101, 25809, 22215, 18435, 16291, 13519, 10367,
   8603, 7405, 6145, 4443, 3687, 1481, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1481, in decreasing order. -/
private def base21 : List ℕ :=
  [
   861230801585, 516738480951, 369098914965, 234881127705, 172246160317, 123032971655, 78293709235, 73819782993,
   46976225541, 33554446815, 24606594331, 15658741847, 11184815605, 6710889363, 2236963121, 2102272095,
   1744559355, 700757365, 581519785, 420454419, 348911871, 300324585, 249222765, 191115645,
   158596305, 140151473, 116303957, 100108195, 83074255, 63705215, 60064917, 52865435,
   49844553, 38223129, 31719261, 27302235, 22656615, 20021639, 16614851, 12741043,
   10573087, 9100745, 7552205, 5460447, 4531323, 1820149, 1710555, 1510441,
   1419495, 570185, 473165, 342111, 283899, 244365, 202785, 155505,
   129045, 114037, 94633, 81455, 67595, 51835, 48873, 43015,
   40557, 31101, 25809, 22215, 18435, 16291, 13519, 10367,
   8603, 7405, 6145, 4443, 3687, 1481, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1481 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   1037821657565, 622692994539, 444780710385, 283042270245, 207564331513, 148260236795, 94347423415, 88956142077,
   56608454049, 40434610035, 29652047359, 18869484683, 13478203345, 8086922007, 2695640669, 2533331955,
   2102272095, 844443985, 700757365, 506666391, 420454419, 361904565, 300324585, 230302905,
   191115645, 168888797, 140151473, 120634855, 100108195, 76767635, 72380913, 63705215,
   60064917, 46060581, 38223129, 32900415, 27302235, 24126971, 20021639, 15353527,
   12741043, 10966805, 9100745, 6580083, 5460447, 2193361, 1820149, 1710555,
   1419495, 570185, 473165, 342111, 283899, 244365, 202785, 155505,
   129045, 114037, 94633, 81455, 67595, 51835, 48873, 43015,
   40557, 31101, 25809, 22215, 18435, 16291, 13519, 10367,
   8603, 7405, 6145, 4443, 3687, 1481, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1481 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1481 a) &&
  decide (1807 ≤ d1) &&
  decide (2097597345 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1807) && decide (S - 1807 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 7) && decide (323 ≤ iv.2)) &&
  (List.range 151).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1806) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1481,1,false)] 1483 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1481, a1)]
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
  rcases hys with ⟨hp2_1483, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1481 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1481) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1485 : 1485 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1481 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1481 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1800 := p2_lt_1800 hp23 hAb_raw
  have hp3_lt : p3 < 2290 := p3_lt_2290 hp2_1483 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1483 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1481 ≤ 1481 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1481) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1481 * 1483 * 1485 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1483 hp2_le_pow)) (le_trans hp3_1485 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1481 * 1483 * 1485 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1481 ^ 3 ≤ 1481 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1481 ^ 3 * 1483 * 1485 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1483 hp2_le_pow)) (le_trans hp3_1485 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1481 ^ 3 * 1483 * 1485 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1481 ^ 2 * 1483 * 1485 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1481 ^ 2))
        (le_trans hp2_1483 hp2_le_pow)) (le_trans hp3_1485 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1481 ^ 2 * 1483 * 1485 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1481))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1481 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1481 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1807 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2097597345 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1807 ≤ t → t ≤ (∑ d ∈ A0, d) - 1807 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1807 := of_decide_eq_true hcond.1
    have hhi : S0 - 1807 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1483 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1483
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1807 (lifted interval) vs Δ < 1807 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1807 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1807 + p2 * 1807 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1483; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2097597345 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1807 + p3 * 1807 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1485; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1807 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1807 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 151 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1806: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1806 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 7 := of_decide_eq_true hcond.1
        have hhi : 323 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 7 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 323 := by clear * - hp2_1483 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1481,1,false)] 1483 2 (10^21) := boxC.down

end Box1229x1481

namespace Box1229x1483

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1228 * 1482 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1229 * 1483 * b2 * b3) := by
  have hA : sigmaPE 1229 e * 1228 < 1229 ^ e * 1229 :=
    sigmaPE_mul_sub_lt_of_le (b := 1229) (by decide) le_rfl e
  have hB : sigmaPE 1483 a1 * 1482 < 1483 ^ a1 * 1483 :=
    sigmaPE_mul_sub_lt_of_le (b := 1483) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1228 * 1482 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1229 e * 1228) * (sigmaPE 1483 a1 * 1482)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1229 ^ e * 1229) * (1483 ^ a1 * 1483)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1229 * 1483 * b2 * b3) := by ring

private lemma p2_lt_1798 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1798 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1798) (b3 := 1800) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1229 * 1483 * 1798 * 1800 ≤
      2 * (1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155) <
      (2 * n) * ((1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155) := by
    calc s * ((1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155)
        = s * (1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1483 * 1798 * 1800) := hlt
      _ ≤ n * (2 * (1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1482 * (1798 - 1) * (1800 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2281 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1485 ≤ p2)
    (hAb : 2 * (1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2281 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1485) (b3 := 2281) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1229 * 1483 * 1485 * 2281 ≤
      2 * (1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155 := by norm_num
  set n := 1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155) <
      (2 * n) * ((1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155) := by
    calc s * ((1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155)
        = s * (1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155 := by ring
      _ < n * (2304 * 1229 * 1483 * 1485 * 2281) := hlt
      _ ≤ n * (2 * (1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1228 * 1482 * (1485 - 1) * (2281 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1485 ≤ p2) (hp3 : 1485 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1484 < p2 ^ a2 * 1485 :=
    sigmaPE_mul_sub_lt_of_le (b := 1485) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1484 < p3 ^ a3 * 1485 :=
    sigmaPE_mul_sub_lt_of_le (b := 1485) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1484 * 1484) <
      (p2 ^ a2 * p3 ^ a3) * (1485 * 1485) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1484 * 1484)
        = (sigmaPE p2 a2 * 1484) * (sigmaPE p3 a3 * 1484) := by ring
      _ < (p2 ^ a2 * 1485) * (p3 ^ a3 * 1485) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1485 * 1485) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1485 * 1485) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1484 * 1484) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1485 * 1485)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1484 * 1484)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1484 * 1484) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1229 * 1483, in decreasing order. -/
private def base11 : List ℕ :=
  [
   701703695, 421022217, 300730155, 191373735, 140340739, 100243385, 63791245, 60146031,
   38274747, 27339105, 20048677, 12758249, 9113035, 5467821, 1822607, 1712865,
   1419495, 570955, 473165, 342573, 283899, 244695, 202785, 155715,
   129045, 114191, 94633, 81565, 67595, 51905, 48939, 43015,
   40557, 31143, 25809, 22245, 18435, 16313, 13519, 10381,
   8603, 7415, 6145, 4449, 3687, 1483, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 ^ 2 * 1483, in decreasing order. -/
private def base21 : List ℕ :=
  [
   862393841155, 517436304693, 369597360495, 235198320315, 172478768231, 123199120165, 78399440105, 73919472099,
   47039664063, 33599760045, 24639824033, 15679888021, 11199920015, 6719952009, 2239984003, 2105111085,
   1744559355, 701703695, 581519785, 421022217, 348911871, 300730155, 249222765, 191373735,
   158596305, 140340739, 116303957, 100243385, 83074255, 63791245, 60146031, 52865435,
   49844553, 38274747, 31719261, 27339105, 22656615, 20048677, 16614851, 12758249,
   10573087, 9113035, 7552205, 5467821, 4531323, 1822607, 1712865, 1510441,
   1419495, 570955, 473165, 342573, 283899, 244695, 202785, 155715,
   129045, 114191, 94633, 81565, 67595, 51905, 48939, 43015,
   40557, 31143, 25809, 22245, 18435, 16313, 13519, 10381,
   8603, 7415, 6145, 4449, 3687, 1483, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1229 * 1483 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   1040626579685, 624375947811, 445982819865, 283807249005, 208125315937, 148660939955, 94602416335, 89196563973,
   56761449801, 40543892715, 29732187991, 18920483267, 13514630905, 8108778543, 2702926181, 2540178795,
   2105111085, 846726265, 701703695, 508035759, 421022217, 362882685, 300730155, 230925345,
   191373735, 169345253, 140340739, 120960895, 100243385, 76975115, 72576537, 63791245,
   60146031, 46185069, 38274747, 32989335, 27339105, 24192179, 20048677, 15395023,
   12758249, 10996445, 9113035, 6597867, 5467821, 2199289, 1822607, 1712865,
   1419495, 570955, 473165, 342573, 283899, 244695, 202785, 155715,
   129045, 114191, 94633, 81565, 67595, 51905, 48939, 43015,
   40557, 31143, 25809, 22245, 18435, 16313, 13519, 10381,
   8603, 7415, 6145, 4449, 3687, 1483, 1229, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1229 ^ e * 1483 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1483 a) &&
  decide (1807 ≤ d1) &&
  decide (2100426195 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1807) && decide (S - 1807 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 9) && decide (321 ≤ iv.2)) &&
  (List.range 151).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1806) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := all_okC.down

/- ### Part 5: Main theorem -/

private def boxC : PLift (Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1483,1,false)] 1485 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1229, e), (1483, a1)]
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
  rcases hys with ⟨hp2_1485, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1229 e * (sigmaPE 1483 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1229) e
    have h2 := pow_pos (by decide : 0 < 1483) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1487 : 1487 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1229 ^ e * 1483 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1229 e * sigmaPE 1483 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1798 := p2_lt_1798 hp23 hAb_raw
  have hp3_lt : p3 < 2281 := p3_lt_2281 hp2_1485 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1485 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1229 ≤ 1229 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1229) he_lo
  have hB_le_pow : 1483 ≤ 1483 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1483) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1229 ^ 3 ≤ 1229 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 ^ 3 * 1483 * 1485 * 1487 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1485 hp2_le_pow)) (le_trans hp3_1487 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 3 * 1483 * 1485 * 1487 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1483 ^ 3 ≤ 1483 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1229 * 1483 ^ 3 * 1485 * 1487 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1485 hp2_le_pow)) (le_trans hp3_1487 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 * 1483 ^ 3 * 1485 * 1487 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1229 ^ 2 * 1483 ^ 2 * 1485 * 1487 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1229 ^ 2 * 1483 ^ 2))
        (le_trans hp2_1485 hp2_le_pow)) (le_trans hp3_1487 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1229 ^ 2 * 1483 ^ 2 * 1485 * 1487 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1229))).mul
        (Odd.pow (by decide : Odd 1483))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1229 ^ e * 1483 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1229 e * sigmaPE 1483 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1807 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2100426195 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1807 ≤ t → t ≤ (∑ d ∈ A0, d) - 1807 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1807 := of_decide_eq_true hcond.1
    have hhi : S0 - 1807 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1485 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1485
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1807 (lifted interval) vs Δ < 1807 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1807 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1807 + p2 * 1807 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1485; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2100426195 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1807 + p3 * 1807 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1487; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1807 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1807 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 151 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1806: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1806 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 9 := of_decide_eq_true hcond.1
        have hhi : 321 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 9 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 321 := by clear * - hp2_1485 hD; omega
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

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1483,1,false)] 1485 2 (10^21) := boxC.down

end Box1229x1483

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma link
    (h1429 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1429,1,false)] 1431 2 (10^21))
    (h1433 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1433,1,false)] 1435 2 (10^21))
    (h1439 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1439,1,false)] 1441 2 (10^21))
    (h1447 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1447,1,false)] 1449 2 (10^21))
    (h1451 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1451,1,false)] 1453 2 (10^21))
    (h1453 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1453,1,false)] 1455 2 (10^21))
    (h1459 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1459,1,false)] 1461 2 (10^21))
    (h1471 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1471,1,false)] 1473 2 (10^21))
    (h1481 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1481,1,false)] 1483 2 (10^21))
    (h1483 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1483,1,false)] 1485 2 (10^21))
    (hrest3 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] 1485 3 (10^21)) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] 1429 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1485 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1429 ∨ q = 1433 ∨ q = 1439 ∨ q = 1447 ∨ q = 1451 ∨ q = 1453 ∨ q = 1459 ∨ q = 1471 ∨ q = 1481 ∨ q = 1483 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 714 ≤ k := by omega
    have hk2 : k ≤ 741 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1429 (xs ++ [(1429, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1429 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1433 (xs ++ [(1433, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1433 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1439 (xs ++ [(1439, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1439 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1447 (xs ++ [(1447, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1447 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1451 (xs ++ [(1451, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1451 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1453 (xs ++ [(1453, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1453 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1459 (xs ++ [(1459, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1459 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1471 (xs ++ [(1471, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1471 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1481 (xs ++ [(1481, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1481 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1483 (xs ++ [(1483, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1483 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Link1229

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R2_H4_R1_H4_R1_H4_R1.H1 := by
  intro hrest
  exact Erdos470Link1229.link Erdos470Link1229.Box1229x1429.box Erdos470Link1229.Box1229x1433.box Erdos470Link1229.Box1229x1439.box Erdos470Link1229.Box1229x1447.box Erdos470Link1229.Box1229x1451.box Erdos470Link1229.Box1229x1453.box Erdos470Link1229.Box1229x1459.box Erdos470Link1229.Box1229x1471.box Erdos470Link1229.Box1229x1481.box Erdos470Link1229.Box1229x1483.box hrest
