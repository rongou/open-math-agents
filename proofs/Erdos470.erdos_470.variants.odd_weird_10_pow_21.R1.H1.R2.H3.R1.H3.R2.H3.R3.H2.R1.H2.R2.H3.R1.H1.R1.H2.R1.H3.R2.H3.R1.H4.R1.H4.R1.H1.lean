import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H3.R2.H3.R1.H4.R1.H4.R1.H1:
-- the linking hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H3.R2.H3.R1.H4.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs of sibling steps (pull requests 235310 and 235023).

/-!
Linking step for the prefix 3, 5, 7, 11, 1193 with three more primes, the first at least 1293.
Split on that first tail prime q (odd, prime):
* q ≥ 1329: the last assumption.
* q ∈ {1297, 1301, 1327}: re-pack the tail as the two-prime box (1193, q) and use
  the matching assumption.
* q ∈ {1303, 1307, 1319, 1321}: the box (1193, q) is proved here (namespace Box1193xq), by the same
  certificate method as the sibling boxes: abundance caps p2 and p3, n < 10^21 leaves
  (e, a1) ∈ {(1,1), (2,1), (1,2)}, and exact interval lists cover Δ = σ(n) - 2n by proper
  divisors (one exceptional Δ handled by adding the divisor p2).
* Every other odd q in [1293, 1328] is composite.
-/

namespace Erdos470Link1193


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


namespace Box1193x1303

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1192 * 1302 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1193 * 1303 * b2 * b3) := by
  have hA : sigmaPE 1193 e * 1192 < 1193 ^ e * 1193 :=
    sigmaPE_mul_sub_lt_of_le (b := 1193) (by decide) le_rfl e
  have hB : sigmaPE 1303 a1 * 1302 < 1303 ^ a1 * 1303 :=
    sigmaPE_mul_sub_lt_of_le (b := 1303) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1192 * 1302 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1193 e * 1192) * (sigmaPE 1303 a1 * 1302)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1193 ^ e * 1193) * (1303 ^ a1 * 1303)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1193 * 1303 * b2 * b3) := by ring

private lemma p2_lt_2011 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2011 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2011) (b3 := 2013) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1193 * 1303 * 2011 * 2013 ≤
      2 * (1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155) <
      (2 * n) * ((1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155) := by
    calc s * ((1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155)
        = s * (1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1303 * 2011 * 2013) := hlt
      _ ≤ n * (2 * (1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1302 * (2011 - 1) * (2013 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_4389 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1305 ≤ p2)
    (hAb : 2 * (1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 4389 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1305) (b3 := 4389) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1193 * 1303 * 1305 * 4389 ≤
      2 * (1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155) <
      (2 * n) * ((1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155) := by
    calc s * ((1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155)
        = s * (1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1303 * 1305 * 4389) := hlt
      _ ≤ n * (2 * (1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1302 * (1305 - 1) * (4389 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1305 ≤ p2) (hp3 : 1305 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1304 < p2 ^ a2 * 1305 :=
    sigmaPE_mul_sub_lt_of_le (b := 1305) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1304 < p3 ^ a3 * 1305 :=
    sigmaPE_mul_sub_lt_of_le (b := 1305) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1304 * 1304) <
      (p2 ^ a2 * p3 ^ a3) * (1305 * 1305) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1304 * 1304)
        = (sigmaPE p2 a2 * 1304) * (sigmaPE p3 a3 * 1304) := by ring
      _ < (p2 ^ a2 * 1305) * (p3 ^ a3 * 1305) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1305 * 1305) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1305 * 1305) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1304 * 1304) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1305 * 1305)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1304 * 1304)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1304 * 1304) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1193 * 1303, in decreasing order. -/
private def base11 : List ℕ :=
  [
   598474415, 359084649, 256489035, 163220295, 119694883, 85496345, 54406765, 51297807,
   32644059, 23317185, 17099269, 10881353, 7772395, 4663437, 1554479, 1504965,
   1377915, 501655, 459305, 300993, 275583, 214995, 196845, 136815,
   125265, 100331, 91861, 71665, 65615, 45605, 42999, 41755,
   39369, 27363, 25053, 19545, 17895, 14333, 13123, 9121,
   8351, 6515, 5965, 3909, 3579, 1303, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 ^ 2 * 1303, in decreasing order. -/
private def base21 : List ℕ :=
  [
   713979977095, 428387986257, 305991418755, 194721811935, 142795995419, 101997139585, 64907270645, 61198283751,
   38944362387, 27817401705, 20399427917, 12981454129, 9272467235, 5563480341, 1854493447, 1795423245,
   1643852595, 598474415, 547950865, 359084649, 328770519, 256489035, 234836085, 163220295,
   149441145, 119694883, 109590173, 85496345, 78278695, 54406765, 51297807, 49813715,
   46967217, 32644059, 29888229, 23317185, 21348735, 17099269, 15655739, 10881353,
   9962743, 7772395, 7116245, 4663437, 4269747, 1554479, 1504965, 1423249,
   1377915, 501655, 459305, 300993, 275583, 214995, 196845, 136815,
   125265, 100331, 91861, 71665, 65615, 45605, 42999, 41755,
   39369, 27363, 25053, 19545, 17895, 14333, 13123, 9121,
   8351, 6515, 5965, 3909, 3579, 1303, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 * 1303 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   779812162745, 467887297647, 334205212605, 212676044385, 155962432549, 111401737535, 70892014795, 66841042521,
   42535208877, 30382292055, 22280347507, 14178402959, 10127430685, 6076458411, 2025486137, 1960969395,
   1795423245, 653656465, 598474415, 392193879, 359084649, 280138485, 256489035, 178269945,
   163220295, 130731293, 119694883, 93379495, 85496345, 59423315, 56027697, 54406765,
   51297807, 35653989, 32644059, 25467135, 23317185, 18675899, 17099269, 11884663,
   10881353, 8489045, 7772395, 5093427, 4663437, 1697809, 1554479, 1504965,
   1377915, 501655, 459305, 300993, 275583, 214995, 196845, 136815,
   125265, 100331, 91861, 71665, 65615, 45605, 42999, 41755,
   39369, 27363, 25053, 19545, 17895, 14333, 13123, 9121,
   8351, 6515, 5965, 3909, 3579, 1303, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1193 ^ e * 1303 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1303 a) &&
  decide (2023 ≤ d1) &&
  decide (1791849459 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2023) && decide (S - 2023 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (717 ≤ iv.2)) &&
  (List.range 169).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 2022) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

/- ### Part 5: Main theorem -/

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1303,1,false)] 1305 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1193, e), (1303, a1)]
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
  rcases hys with ⟨hp2_1305, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1193 e * (sigmaPE 1303 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1193) e
    have h2 := pow_pos (by decide : 0 < 1303) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1307 : 1307 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1193 ^ e * 1303 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1303 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2011 := p2_lt_2011 hp23 hAb_raw
  have hp3_lt : p3 < 4389 := p3_lt_4389 hp2_1305 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1305 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1193 ≤ 1193 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1193) he_lo
  have hB_le_pow : 1303 ≤ 1303 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1303) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1193 ^ 3 ≤ 1193 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 ^ 3 * 1303 * 1305 * 1307 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1305 hp2_le_pow)) (le_trans hp3_1307 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 3 * 1303 * 1305 * 1307 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1303 ^ 3 ≤ 1303 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 * 1303 ^ 3 * 1305 * 1307 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1305 hp2_le_pow)) (le_trans hp3_1307 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 * 1303 ^ 3 * 1305 * 1307 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1193 ^ 2 * 1303 ^ 2 * 1305 * 1307 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1193 ^ 2 * 1303 ^ 2))
        (le_trans hp2_1305 hp2_le_pow)) (le_trans hp3_1307 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 2 * 1303 ^ 2 * 1305 * 1307 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1193))).mul
        (Odd.pow (by decide : Odd 1303))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1193 ^ e * 1303 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1303 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 2023 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1791849459 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 2023 ≤ t → t ≤ (∑ d ∈ A0, d) - 2023 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 2023 := of_decide_eq_true hcond.1
    have hhi : S0 - 2023 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1305 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1305
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 2023 (lifted interval) vs Δ < 2023 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 2023 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 2023 + p2 * 2023 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1305; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1791849459 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 2023 + p3 * 2023 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1307; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 2023 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 2023 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 169 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 2022: cover Δ - p2 by A0 and add p2
        have hD : Δ = 2022 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
        have hhi : 717 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 12 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 717 := by clear * - hp2_1305 hD; omega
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

end Box1193x1303

namespace Box1193x1307

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1192 * 1306 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1193 * 1307 * b2 * b3) := by
  have hA : sigmaPE 1193 e * 1192 < 1193 ^ e * 1193 :=
    sigmaPE_mul_sub_lt_of_le (b := 1193) (by decide) le_rfl e
  have hB : sigmaPE 1307 a1 * 1306 < 1307 ^ a1 * 1307 :=
    sigmaPE_mul_sub_lt_of_le (b := 1307) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1192 * 1306 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1193 e * 1192) * (sigmaPE 1307 a1 * 1306)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1193 ^ e * 1193) * (1307 ^ a1 * 1307)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1193 * 1307 * b2 * b3) := by ring

private lemma p2_lt_2006 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2006 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2006) (b3 := 2008) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1193 * 1307 * 2006 * 2008 ≤
      2 * (1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155) <
      (2 * n) * ((1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155) := by
    calc s * ((1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155)
        = s * (1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1307 * 2006 * 2008) := hlt
      _ ≤ n * (2 * (1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1306 * (2006 - 1) * (2008 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_4301 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1309 ≤ p2)
    (hAb : 2 * (1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 4301 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1309) (b3 := 4301) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1193 * 1307 * 1309 * 4301 ≤
      2 * (1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155) <
      (2 * n) * ((1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155) := by
    calc s * ((1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155)
        = s * (1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1307 * 1309 * 4301) := hlt
      _ ≤ n * (2 * (1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1306 * (1309 - 1) * (4301 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1309 ≤ p2) (hp3 : 1309 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1308 < p2 ^ a2 * 1309 :=
    sigmaPE_mul_sub_lt_of_le (b := 1309) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1308 < p3 ^ a3 * 1309 :=
    sigmaPE_mul_sub_lt_of_le (b := 1309) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1308 * 1308) <
      (p2 ^ a2 * p3 ^ a3) * (1309 * 1309) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1308 * 1308)
        = (sigmaPE p2 a2 * 1308) * (sigmaPE p3 a3 * 1308) := by ring
      _ < (p2 ^ a2 * 1309) * (p3 ^ a3 * 1309) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1309 * 1309) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1309 * 1309) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1308 * 1308) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1309 * 1309)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1308 * 1308)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1308 * 1308) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1193 * 1307, in decreasing order. -/
private def base11 : List ℕ :=
  [
   600311635, 360186981, 257276415, 163721355, 120062327, 85758805, 54573785, 51455283,
   32744271, 23388765, 17151761, 10914757, 7796255, 4677753, 1559251, 1509585,
   1377915, 503195, 459305, 301917, 275583, 215655, 196845, 137235,
   125265, 100639, 91861, 71885, 65615, 45745, 43131, 41755,
   39369, 27447, 25053, 19605, 17895, 14377, 13123, 9149,
   8351, 6535, 5965, 3921, 3579, 1307, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 ^ 2 * 1307, in decreasing order. -/
private def base21 : List ℕ :=
  [
   716171780555, 429703068333, 306930763095, 195319576515, 143234356111, 102310254365, 65106525505, 61386152619,
   39063915303, 27902796645, 20462050873, 13021305101, 9300932215, 5580559329, 1860186443, 1800934905,
   1643852595, 600311635, 547950865, 360186981, 328770519, 257276415, 234836085, 163721355,
   149441145, 120062327, 109590173, 85758805, 78278695, 54573785, 51455283, 49813715,
   46967217, 32744271, 29888229, 23388765, 21348735, 17151761, 15655739, 10914757,
   9962743, 7796255, 7116245, 4677753, 4269747, 1559251, 1509585, 1423249,
   1377915, 503195, 459305, 301917, 275583, 215655, 196845, 137235,
   125265, 100639, 91861, 71885, 65615, 45745, 43131, 41755,
   39369, 27447, 25053, 19605, 17895, 14377, 13123, 9149,
   8351, 6535, 5965, 3921, 3579, 1307, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 * 1307 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   784607306945, 470764384167, 336260274405, 213983810985, 156921461389, 112086758135, 71327936995, 67252054881,
   42796762197, 30569115855, 22417351627, 14265587399, 10189705285, 6113823171, 2037941057, 1973027595,
   1800934905, 657675865, 600311635, 394605519, 360186981, 281861085, 257276415, 179366145,
   163721355, 131535173, 120062327, 93953695, 85758805, 59788715, 56372217, 54573785,
   51455283, 35873229, 32744271, 25623735, 23388765, 18790739, 17151761, 11957743,
   10914757, 8541245, 7796255, 5124747, 4677753, 1708249, 1559251, 1509585,
   1377915, 503195, 459305, 301917, 275583, 215655, 196845, 137235,
   125265, 100639, 91861, 71885, 65615, 45745, 43131, 41755,
   39369, 27447, 25053, 19605, 17895, 14377, 13123, 9149,
   8351, 6535, 5965, 3921, 3579, 1307, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1193 ^ e * 1307 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1307 a) &&
  decide (2011 ≤ d1) &&
  decide (1797341703 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2011) && decide (S - 2011 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 5) && decide (701 ≤ iv.2)) &&
  (List.range 168).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 2010) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

/- ### Part 5: Main theorem -/

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1307,1,false)] 1309 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1193, e), (1307, a1)]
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
  rcases hys with ⟨hp2_1309, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1193 e * (sigmaPE 1307 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1193) e
    have h2 := pow_pos (by decide : 0 < 1307) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1311 : 1311 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1193 ^ e * 1307 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1307 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2006 := p2_lt_2006 hp23 hAb_raw
  have hp3_lt : p3 < 4301 := p3_lt_4301 hp2_1309 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1309 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1193 ≤ 1193 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1193) he_lo
  have hB_le_pow : 1307 ≤ 1307 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1307) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1193 ^ 3 ≤ 1193 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 ^ 3 * 1307 * 1309 * 1311 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1309 hp2_le_pow)) (le_trans hp3_1311 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 3 * 1307 * 1309 * 1311 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1307 ^ 3 ≤ 1307 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 * 1307 ^ 3 * 1309 * 1311 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1309 hp2_le_pow)) (le_trans hp3_1311 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 * 1307 ^ 3 * 1309 * 1311 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1193 ^ 2 * 1307 ^ 2 * 1309 * 1311 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1193 ^ 2 * 1307 ^ 2))
        (le_trans hp2_1309 hp2_le_pow)) (le_trans hp3_1311 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 2 * 1307 ^ 2 * 1309 * 1311 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1193))).mul
        (Odd.pow (by decide : Odd 1307))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1193 ^ e * 1307 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1307 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 2011 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1797341703 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 2011 ≤ t → t ≤ (∑ d ∈ A0, d) - 2011 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 2011 := of_decide_eq_true hcond.1
    have hhi : S0 - 2011 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1309 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1309
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 2011 (lifted interval) vs Δ < 2011 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 2011 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 2011 + p2 * 2011 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1309; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1797341703 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 2011 + p3 * 2011 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1311; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 2011 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 2011 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 168 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 2010: cover Δ - p2 by A0 and add p2
        have hD : Δ = 2010 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 5 := of_decide_eq_true hcond.1
        have hhi : 701 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 5 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 701 := by clear * - hp2_1309 hD; omega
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

end Box1193x1307

namespace Box1193x1319

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1192 * 1318 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1193 * 1319 * b2 * b3) := by
  have hA : sigmaPE 1193 e * 1192 < 1193 ^ e * 1193 :=
    sigmaPE_mul_sub_lt_of_le (b := 1193) (by decide) le_rfl e
  have hB : sigmaPE 1319 a1 * 1318 < 1319 ^ a1 * 1319 :=
    sigmaPE_mul_sub_lt_of_le (b := 1319) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1192 * 1318 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1193 e * 1192) * (sigmaPE 1319 a1 * 1318)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1193 ^ e * 1193) * (1319 ^ a1 * 1319)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1193 * 1319 * b2 * b3) := by ring

private lemma p2_lt_1992 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1992 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1992) (b3 := 1994) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1193 * 1319 * 1992 * 1994 ≤
      2 * (1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155) <
      (2 * n) * ((1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155) := by
    calc s * ((1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155)
        = s * (1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1319 * 1992 * 1994) := hlt
      _ ≤ n * (2 * (1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1318 * (1992 - 1) * (1994 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_4058 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1321 ≤ p2)
    (hAb : 2 * (1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 4058 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1321) (b3 := 4058) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1193 * 1319 * 1321 * 4058 ≤
      2 * (1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155) <
      (2 * n) * ((1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155) := by
    calc s * ((1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155)
        = s * (1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1319 * 1321 * 4058) := hlt
      _ ≤ n * (2 * (1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1318 * (1321 - 1) * (4058 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1321 ≤ p2) (hp3 : 1321 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1320 < p2 ^ a2 * 1321 :=
    sigmaPE_mul_sub_lt_of_le (b := 1321) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1320 < p3 ^ a3 * 1321 :=
    sigmaPE_mul_sub_lt_of_le (b := 1321) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1320 * 1320) <
      (p2 ^ a2 * p3 ^ a3) * (1321 * 1321) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1320 * 1320)
        = (sigmaPE p2 a2 * 1320) * (sigmaPE p3 a3 * 1320) := by ring
      _ < (p2 ^ a2 * 1321) * (p3 ^ a3 * 1321) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1321 * 1321) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1321 * 1321) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1320 * 1320) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1321 * 1321)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1320 * 1320)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1320 * 1320) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1193 * 1319, in decreasing order. -/
private def base11 : List ℕ :=
  [
   605823295, 363493977, 259638555, 165224535, 121164659, 86546185, 55074845, 51927711,
   33044907, 23603505, 17309237, 11014969, 7867835, 4720701, 1573567, 1523445,
   1377915, 507815, 459305, 304689, 275583, 217635, 196845, 138495,
   125265, 101563, 91861, 72545, 65615, 46165, 43527, 41755,
   39369, 27699, 25053, 19785, 17895, 14509, 13123, 9233,
   8351, 6595, 5965, 3957, 3579, 1319, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 ^ 2 * 1319, in decreasing order. -/
private def base21 : List ℕ :=
  [
   722747190935, 433648314561, 309748796115, 197112870255, 144549438187, 103249598705, 65704290085, 61949759223,
   39422574051, 28158981465, 20649919741, 13140858017, 9386327155, 5631796293, 1877265431, 1817469885,
   1643852595, 605823295, 547950865, 363493977, 328770519, 259638555, 234836085, 165224535,
   149441145, 121164659, 109590173, 86546185, 78278695, 55074845, 51927711, 49813715,
   46967217, 33044907, 29888229, 23603505, 21348735, 17309237, 15655739, 11014969,
   9962743, 7867835, 7116245, 4720701, 4269747, 1573567, 1523445, 1423249,
   1377915, 507815, 459305, 304689, 275583, 217635, 196845, 138495,
   125265, 101563, 91861, 72545, 65615, 46165, 43527, 41755,
   39369, 27699, 25053, 19785, 17895, 14509, 13123, 9233,
   8351, 6595, 5965, 3957, 3579, 1319, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 * 1319 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   799080926105, 479448555663, 342463254045, 217931161665, 159816185221, 114154418015, 72643720555, 68492650809,
   43586232333, 31133023095, 22830883603, 14528744111, 10377674365, 6226604619, 2075534873, 2009423955,
   1817469885, 669807985, 605823295, 401884791, 363493977, 287060565, 259638555, 182674905,
   165224535, 133961597, 121164659, 95686855, 86546185, 60891635, 57412113, 55074845,
   51927711, 36534981, 33044907, 26096415, 23603505, 19137371, 17309237, 12178327,
   11014969, 8698805, 7867835, 5219283, 4720701, 1739761, 1573567, 1523445,
   1377915, 507815, 459305, 304689, 275583, 217635, 196845, 138495,
   125265, 101563, 91861, 72545, 65615, 46165, 43527, 41755,
   39369, 27699, 25053, 19785, 17895, 14509, 13123, 9233,
   8351, 6595, 5965, 3957, 3579, 1319, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1193 ^ e * 1319 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1319 a) &&
  decide (1999 ≤ d1) &&
  decide (1813818435 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1999) && decide (S - 1999 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 7) && decide (677 ≤ iv.2)) &&
  (List.range 167).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1998) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

/- ### Part 5: Main theorem -/

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1319,1,false)] 1321 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1193, e), (1319, a1)]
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
  rcases hys with ⟨hp2_1321, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1193 e * (sigmaPE 1319 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1193) e
    have h2 := pow_pos (by decide : 0 < 1319) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1323 : 1323 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1193 ^ e * 1319 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1319 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1992 := p2_lt_1992 hp23 hAb_raw
  have hp3_lt : p3 < 4058 := p3_lt_4058 hp2_1321 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1321 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1193 ≤ 1193 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1193) he_lo
  have hB_le_pow : 1319 ≤ 1319 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1193 ^ 3 ≤ 1193 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 ^ 3 * 1319 * 1321 * 1323 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1321 hp2_le_pow)) (le_trans hp3_1323 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 3 * 1319 * 1321 * 1323 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 * 1319 ^ 3 * 1321 * 1323 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1321 hp2_le_pow)) (le_trans hp3_1323 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 * 1319 ^ 3 * 1321 * 1323 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1193 ^ 2 * 1319 ^ 2 * 1321 * 1323 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1193 ^ 2 * 1319 ^ 2))
        (le_trans hp2_1321 hp2_le_pow)) (le_trans hp3_1323 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 2 * 1319 ^ 2 * 1321 * 1323 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1193))).mul
        (Odd.pow (by decide : Odd 1319))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1193 ^ e * 1319 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1319 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1999 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1813818435 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1999 ≤ t → t ≤ (∑ d ∈ A0, d) - 1999 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1999 := of_decide_eq_true hcond.1
    have hhi : S0 - 1999 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1321 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1321
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1999 (lifted interval) vs Δ < 1999 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1999 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1999 + p2 * 1999 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1321; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1813818435 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1999 + p3 * 1999 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1323; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1999 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1999 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 167 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1998: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1998 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 7 := of_decide_eq_true hcond.1
        have hhi : 677 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 7 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 677 := by clear * - hp2_1321 hD; omega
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

end Box1193x1319

namespace Box1193x1321

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1192 * 1320 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1193 * 1321 * b2 * b3) := by
  have hA : sigmaPE 1193 e * 1192 < 1193 ^ e * 1193 :=
    sigmaPE_mul_sub_lt_of_le (b := 1193) (by decide) le_rfl e
  have hB : sigmaPE 1321 a1 * 1320 < 1321 ^ a1 * 1321 :=
    sigmaPE_mul_sub_lt_of_le (b := 1321) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1192 * 1320 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1193 e * 1192) * (sigmaPE 1321 a1 * 1320)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1193 ^ e * 1193) * (1321 ^ a1 * 1321)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1193 * 1321 * b2 * b3) := by ring

private lemma p2_lt_1990 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1990 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1990) (b3 := 1992) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1193 * 1321 * 1990 * 1992 ≤
      2 * (1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155) <
      (2 * n) * ((1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155) := by
    calc s * ((1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155)
        = s * (1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1321 * 1990 * 1992) := hlt
      _ ≤ n * (2 * (1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1320 * (1990 - 1) * (1992 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_4021 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1323 ≤ p2)
    (hAb : 2 * (1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 4021 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1323) (b3 := 4021) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1193 * 1321 * 1323 * 4021 ≤
      2 * (1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155 := by norm_num
  set n := 1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155) <
      (2 * n) * ((1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155) := by
    calc s * ((1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155)
        = s * (1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155 := by ring
      _ < n * (2304 * 1193 * 1321 * 1323 * 4021) := hlt
      _ ≤ n * (2 * (1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1192 * 1320 * (1323 - 1) * (4021 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1323 ≤ p2) (hp3 : 1323 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1322 < p2 ^ a2 * 1323 :=
    sigmaPE_mul_sub_lt_of_le (b := 1323) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1322 < p3 ^ a3 * 1323 :=
    sigmaPE_mul_sub_lt_of_le (b := 1323) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1322 * 1322) <
      (p2 ^ a2 * p3 ^ a3) * (1323 * 1323) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1322 * 1322)
        = (sigmaPE p2 a2 * 1322) * (sigmaPE p3 a3 * 1322) := by ring
      _ < (p2 ^ a2 * 1323) * (p3 ^ a3 * 1323) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1323 * 1323) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1323 * 1323) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1322 * 1322) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1323 * 1323)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1322 * 1322)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1322 * 1322) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1193 * 1321, in decreasing order. -/
private def base11 : List ℕ :=
  [
   606741905, 364045143, 260032245, 165475065, 121348381, 86677415, 55158355, 52006449,
   33095013, 23639295, 17335483, 11031671, 7879765, 4727859, 1575953, 1525755,
   1377915, 508585, 459305, 305151, 275583, 217965, 196845, 138705,
   125265, 101717, 91861, 72655, 65615, 46235, 43593, 41755,
   39369, 27741, 25053, 19815, 17895, 14531, 13123, 9247,
   8351, 6605, 5965, 3963, 3579, 1321, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 ^ 2 * 1321, in decreasing order. -/
private def base21 : List ℕ :=
  [
   723843092665, 434305855599, 310218468285, 197411752545, 144768618533, 103406156095, 65803917515, 62043693657,
   39482350509, 28201678935, 20681231219, 13160783503, 9400559645, 5640335787, 1880111929, 1820225715,
   1643852595, 606741905, 547950865, 364045143, 328770519, 260032245, 234836085, 165475065,
   149441145, 121348381, 109590173, 86677415, 78278695, 55158355, 52006449, 49813715,
   46967217, 33095013, 29888229, 23639295, 21348735, 17335483, 15655739, 11031671,
   9962743, 7879765, 7116245, 4727859, 4269747, 1575953, 1525755, 1423249,
   1377915, 508585, 459305, 305151, 275583, 217965, 196845, 138705,
   125265, 101717, 91861, 72655, 65615, 46235, 43593, 41755,
   39369, 27741, 25053, 19815, 17895, 14531, 13123, 9247,
   8351, 6605, 5965, 3963, 3579, 1321, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1193 * 1321 ^ 2, in decreasing order. -/
private def base12 : List ℕ :=
  [
   801506056505, 480903633903, 343502595645, 218592560865, 160301211301, 114500865215, 72864186955, 68700519129,
   43718512173, 31227508695, 22900173043, 14572837391, 10409169565, 6245501739, 2081833913, 2015522355,
   1820225715, 671840785, 606741905, 403104471, 364045143, 287931765, 260032245, 183229305,
   165475065, 134368157, 121348381, 95977255, 86677415, 61076435, 57586353, 55158355,
   52006449, 36645861, 33095013, 26175615, 23639295, 19195451, 17335483, 12215287,
   11031671, 8725205, 7879765, 5235123, 4727859, 1745041, 1575953, 1525755,
   1377915, 508585, 459305, 305151, 275583, 217965, 196845, 138705,
   125265, 101717, 91861, 72655, 65615, 46235, 43593, 41755,
   39369, 27741, 25053, 19815, 17895, 14531, 13123, 9247,
   8351, 6605, 5965, 3963, 3579, 1321, 1193, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1193 ^ e * 1321 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1321 a) &&
  decide (1999 ≤ d1) &&
  decide (1816564557 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1999) && decide (S - 1999 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 9) && decide (675 ≤ iv.2)) &&
  (List.range 167).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1998) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

/- ### Part 5: Main theorem -/

lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1321,1,false)] 1323 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1193, e), (1321, a1)]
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
  rcases hys with ⟨hp2_1323, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1193 e * (sigmaPE 1321 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1193) e
    have h2 := pow_pos (by decide : 0 < 1321) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1325 : 1325 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1193 ^ e * 1321 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1193 e * sigmaPE 1321 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1990 := p2_lt_1990 hp23 hAb_raw
  have hp3_lt : p3 < 4021 := p3_lt_4021 hp2_1323 hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_1323 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1193 ≤ 1193 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1193) he_lo
  have hB_le_pow : 1321 ≤ 1321 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1321) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1193 ^ 3 ≤ 1193 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 ^ 3 * 1321 * 1323 * 1325 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1323 hp2_le_pow)) (le_trans hp3_1325 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 3 * 1321 * 1323 * 1325 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1321 ^ 3 ≤ 1321 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1193 * 1321 ^ 3 * 1323 * 1325 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1323 hp2_le_pow)) (le_trans hp3_1325 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 * 1321 ^ 3 * 1323 * 1325 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1193 ^ 2 * 1321 ^ 2 * 1323 * 1325 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1193 ^ 2 * 1321 ^ 2))
        (le_trans hp2_1323 hp2_le_pow)) (le_trans hp3_1325 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1193 ^ 2 * 1321 ^ 2 * 1323 * 1325 := by norm_num [LIMIT]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1193))).mul
        (Odd.pow (by decide : Odd 1321))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1193 ^ e * 1321 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1193 e * sigmaPE 1321 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1999 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1816564557 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1999 ≤ t → t ≤ (∑ d ∈ A0, d) - 1999 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1999 := of_decide_eq_true hcond.1
    have hhi : S0 - 1999 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1323 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1323
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1999 (lifted interval) vs Δ < 1999 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1999 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1999 + p2 * 1999 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1323; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1816564557 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1999 + p3 * 1999 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1325; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1999 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1999 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 167 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1998: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1998 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 9 := of_decide_eq_true hcond.1
        have hhi : 675 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 9 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 675 := by clear * - hp2_1323 hD; omega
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

end Box1193x1321

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma link
    (h1297 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1297,1,false)] 1299 2 (10^21))
    (h1301 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1301,1,false)] 1303 2 (10^21))
    (h1303 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1303,1,false)] 1305 2 (10^21))
    (h1307 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1307,1,false)] 1309 2 (10^21))
    (h1319 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1319,1,false)] 1321 2 (10^21))
    (h1321 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1321,1,false)] 1323 2 (10^21))
    (h1327 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1327,1,false)] 1329 2 (10^21))
    (hrest3 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] 1329 3 (10^21)) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] 1293 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1329 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1297 ∨ q = 1301 ∨ q = 1303 ∨ q = 1307 ∨ q = 1319 ∨ q = 1321 ∨ q = 1327 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 646 ≤ k := by omega
    have hk2 : k ≤ 663 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1297 (xs ++ [(1297, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1297 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1301 (xs ++ [(1301, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1301 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1303 (xs ++ [(1303, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1303 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1307 (xs ++ [(1307, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1307 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1319 (xs ++ [(1319, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1319 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1321 (xs ++ [(1321, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1321 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1327 (xs ++ [(1327, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1327 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Link1193

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro ⟨h1297, h1301, h1327, hrest⟩
  exact Erdos470Link1193.link h1297 h1301 Erdos470Link1193.Box1193x1303.box Erdos470Link1193.Box1193x1307.box Erdos470Link1193.Box1193x1319.box Erdos470Link1193.Box1193x1321.box h1327 hrest
