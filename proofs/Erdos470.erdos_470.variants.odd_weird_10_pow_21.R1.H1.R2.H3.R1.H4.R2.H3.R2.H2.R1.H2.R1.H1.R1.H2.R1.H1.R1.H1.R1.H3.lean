import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3:
-- hypothesis H3 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1367, 1381).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1367 ≤ A < 1381 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n not covered directly are listed as exceptions
and each is covered by adding the prime p2 (or p3) to a subset. All box data is checked by kernel
computation; the divisor lists are generated and validated inside it.
-/

namespace Erdos470Band1367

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

private lemma ratio4 {p1 p2 p3 p4 e1 e2 e3 e4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 2304 * b1 * b2 * b3 * b4 ≤ 2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 1155) :
    2304 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
  have h1 := sigmaPE_mul_sub_lt_of_le hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le hb4 hp4 e4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
  set s := sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4) := by
    calc s * M = sigmaPE p1 e1 * (b1 - 1) * (sigmaPE p2 e2 * (b2 - 1)) * (sigmaPE p3 e3 * (b3 - 1)) *
          (sigmaPE p4 e4 * (b4 - 1)) := by rw [hs, hM]; ring
      _ < p1 ^ e1 * b1 * (p2 ^ e2 * b2) * (p3 ^ e3 * b3) * (p4 ^ e4 * b4) := hm
      _ = N * (b1 * b2 * b3 * b4) := by rw [hN]; ring
  have hMpos : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hkey : 2304 * s * M ≤ 2 * 1155 * N * M := by
    calc 2304 * s * M = 2304 * (s * M) := by ring
      _ ≤ 2304 * (N * (b1 * b2 * b3 * b4)) := Nat.mul_le_mul_left _ hm'.le
      _ = N * (2304 * b1 * b2 * b3 * b4) := by ring
      _ ≤ N * (2 * M * 1155) := Nat.mul_le_mul_left _ hconst
      _ = 2 * 1155 * N * M := by ring
  have hfin := Nat.le_of_mul_le_mul_right hkey hMpos
  calc 2304 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by rw [hN]; ring

private lemma sigma_tail_lt_twoG {C p2 a2 p3 a3 : ℕ} (hC : 2 ≤ C) (hCC : C * C ≤ 2 * ((C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * (C - 1) < p2 ^ a2 * C := sigmaPE_mul_sub_lt_of_le hC hp2 a2
  have hq3 : sigmaPE p3 a3 * (C - 1) < p3 ^ a3 * C := sigmaPE_mul_sub_lt_of_le hC hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * ((C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3) * (C * C) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * ((C - 1) * (C - 1))
        = (sigmaPE p2 a2 * (C - 1)) * (sigmaPE p3 a3 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (C * C) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * ((C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3) * (C * C)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * ((C - 1) * (C - 1))) := Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * ((C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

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

private def exOK (ivs : List (ℕ × ℕ)) (C cap2 cap3 t : ℕ) : Bool :=
  (List.range (cap2 - C)).all (fun i =>
    smallF (C + i) || (decide (C + i ≤ t) && covd ivs (t - (C + i))) ||
    (decide (cap3 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 ≤ t + 1 - cap3) && decide (t - (C + i) - 1 ≤ iv.2))))

private def checkPairG (A B LL K Smin cap2 cap3 : ℕ) (exs : List ℕ) (L : List ℕ) (e a : ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A ^ e * B ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE A e * sigmaPE B a) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOK ivs (B + 2) cap2 cap3 t) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    exs.any (fun x => decide (t = x)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum (A B cap2 cap3 LL K Smin : ℕ) : Prop :=
  1155 < A ∧ A < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ 2 ≤ cap2 ∧ 2 ≤ cap3 ∧
  2304 * A * B * cap2 * (cap2 + 2) ≤ 2 * ((A - 1) * (B - 1) * (cap2 - 1) * (cap2 + 2 - 1)) * 1155 ∧
  2304 * A * B * (B + 2) * cap3 ≤ 2 * ((A - 1) * (B - 1) * (B + 2 - 1) * (cap3 - 1)) * 1155 ∧
  1000000000000000000000 ≤ 1155 * A ^ 3 * B * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A * B ^ 3 * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A ^ 2 * B ^ 2 * (B + 2) * (B + 4) ∧
  (B + 2) * (B + 2) ≤ 2 * ((B + 2 - 1) * (B + 2 - 1)) ∧
  2 ≤ LL ∧ LL ≤ 12 * K + 6 ∧
  2 * LL + cap2 * LL ≤ Smin + 1 ∧ 2 * LL + cap3 * LL ≤ Smin * (B + 2) + 1

private def boxNumD (A B cap2 cap3 LL K Smin : ℕ) :
    Decidable (boxNum A B cap2 cap3 LL K Smin) := by
  delta boxNum; infer_instance

private def boxOK (A B cap2 cap3 LL K Smin : ℕ) (exs b11 b21 b12 : List ℕ) : Bool :=
  @decide (boxNum A B cap2 cap3 LL K Smin) (boxNumD A B cap2 cap3 LL K Smin) &&
  checkPairG A B LL K Smin cap2 cap3 exs b11 1 1 &&
  checkPairG A B LL K Smin cap2 cap3 exs b21 2 1 &&
  checkPairG A B LL K Smin cap2 cap3 exs b12 1 2

private lemma boxG {A B cap2 cap3 LL K Smin : ℕ} {exs b11 b21 b12 : List ℕ}
    (hok : boxOK A B cap2 cap3 LL K Smin exs b11 b21 b12 = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 2 (10^21) := by
  simp only [boxOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnumb, hc11⟩, hc21⟩, hc12⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap3_2, hcap2, hcap3, hlimA, hlimB, hlimAB, hCC,
    hLL2, hLLK, hstep2c, hstep3c⟩ :=
    @of_decide_eq_true _ (boxNumD A B cap2 cap3 LL K Smin) hnumb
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
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_C, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * A ^ e * B ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE A e * (sigmaPE B a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hApos : 0 < A := by omega
  have hBpos : 0 < B := by omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos hApos e
    have h2 := pow_pos hBpos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_C2 : B + 4 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * A ^ e * B ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < cap2 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio4 (b1 := A) (b2 := B) (b3 := cap2) (b4 := cap2 + 2)
      (by omega) (by omega) hcap2_2 (by omega) le_rfl le_rfl (by omega) (by omega) hcap2))
  have hp3_lt : p3 < cap3 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio4 (b1 := A) (b2 := B) (b3 := B + 2) (b4 := cap3)
      (by omega) (by omega) (by omega) hcap3_2 le_rfl le_rfl hp2_C (by omega) hcap3))
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_twoG (C := B + 2) (by omega) hCC hp2_C (by omega)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : A ≤ A ^ e := by simpa using Nat.pow_le_pow_right hApos he_lo
  have hB_le_pow : B ≤ B ^ a1 := by simpa using Nat.pow_le_pow_right hBpos ha1_lo
  have hp2_le : B + 2 ≤ p2 ^ a2 := le_trans hp2_C hp2_le_pow
  have hp3_le : B + 4 ≤ p3 ^ a3 := le_trans hp3_C2 hp3_le_pow
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : A ^ 3 ≤ A ^ e := Nat.pow_le_pow_right hApos (by omega)
    have h1 : 1155 * A ^ 3 * B * (B + 2) * (B + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) hp2_le) hp3_le
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : B ^ 3 ≤ B ^ a1 := Nat.pow_le_pow_right hBpos (by omega)
    have h1 : 1155 * A * B ^ 3 * (B + 2) * (B + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) hp2_le) hp3_le
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * A ^ 2 * B ^ 2 * (B + 2) * (B + 4) ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * A ^ 2 * B ^ 2)) hp2_le) hp3_le
    omega
  have hcases : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (Nat.odd_iff.mpr hAodd))).mul
        (Odd.pow (Nat.odd_iff.mpr hBodd))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  obtain ⟨L0, hck⟩ : ∃ L, checkPairG A B LL K Smin cap2 cap3 exs L e a1 = true := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨b11, hc11⟩, ⟨b21, hc21⟩, ⟨b12, hc12⟩]
  dsimp only [checkPairG] at hck
  set S0 := L0.sum
  set d1 := 1155 * A ^ e * B ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE A e * sigmaPE B a1 := of_decide_eq_true hsig_b
  have hd1_ge : LL ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : Smin ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, LL ≤ t → t ≤ (∑ d ∈ A0, d) - LL → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ LL := of_decide_eq_true hcond.1
    have hhi : S0 - LL ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → B + 2 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd hApos (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd hBpos (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_C
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - LL := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range K := List.mem_range.mpr (by clear * - hDel_big hDel_mod12 hLLK; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · obtain ⟨t0, ht0, hDt⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = t0 := of_decide_eq_true hDt
        have hex : exOK ivs0 (B + 2) cap2 cap3 t0 = true := List.all_eq_true.mp hexs_all t0 ht0
        have hins : ∀ q, q.Prime → B + 2 ≤ q → q ∣ p2 ^ a2 * p3 ^ a3 → ∀ x,
            (∃ T ⊆ A0, ∑ d ∈ T, d = x) → x + q = Δ → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
          intro q hq hqB hqd x ⟨T, hT, hs⟩ hx
          have hq_notMem : q ∉ T := fun hmem => hndvd_d1 q hq hqB (hA0_div q (hT hmem)).1
          have hq_prop : q ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors]
            have hq_ge : q ≤ p2 ^ a2 * p3 ^ a3 := Nat.le_of_dvd hq_pos hqd
            have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
              Nat.mul_le_mul_right _ (by clear * - hd1_ge hLL2; omega)
            refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hqd d1), ?_⟩
            rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
          refine ⟨insert q T, Finset.insert_subset hq_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
          rw [Finset.sum_insert hq_notMem, hs]; omega
        have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
          dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
        have hp3_dvd : p3 ∣ p2 ^ a2 * p3 ^ a3 :=
          dvd_mul_of_dvd_right (dvd_pow_self p3 (by clear * - ha3_pos; omega)) _
        have hi : p2 - (B + 2) ∈ List.range (cap2 - (B + 2)) := List.mem_range.mpr (by omega)
        have hexi := List.all_eq_true.mp hex _ hi
        have hpi : B + 2 + (p2 - (B + 2)) = p2 := by omega
        simp only [hpi, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hexi
        rcases hexi with (hsm | ⟨hpt, hcv⟩) | ⟨hc3, hcv3⟩
        · exact (smallF_spec hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec hvalid0 (by rw [hD]; exact hcv))
            (by clear * - hpt hD; omega)
        · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcv3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3)
            (by clear * - hcond hc3 hp3_lt hD; omega) (by clear * - hcond hp23 hp3_lt hc3 hD; omega)
          exact hins p3 hp3_p (by omega) hp3_dvd (Δ - p3) ⟨T, hT, hs⟩ (by clear * - hc3 hp3_lt hD; omega)
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)


/- ### Part 6: Divisor lists generated in the kernel, the tail bound and the window -/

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

private def certOK (A : ℕ) (c : List ℕ) : Bool :=
  boxOK A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.drop 6)
    (genBase A (c.getD 0 0) 1 1) (genBase A (c.getD 0 0) 2 1) (genBase A (c.getD 0 0) 1 2)

private def tailNum (A Q : ℕ) : Prop :=
  1155 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
  2304 * A * Q * (Q + 2) * (Q + 4) ≤ 2 * ((A - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155

private def tailNumD (A Q : ℕ) : Decidable (tailNum A Q) := by
  delta tailNum; infer_instance

private def tailOK (A Q : ℕ) : Bool := @decide (tailNum A Q) (tailNumD A Q)

private lemma tailG {A Q : ℕ} (hok : tailOK A Q = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] Q 3 (10^21) := by
  obtain ⟨hA1155, _, hQ2, hc⟩ := @of_decide_eq_true _ (tailNumD A Q) hok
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
  rcases ys with _ | ⟨⟨q1, b1⟩, _ | ⟨⟨q2, b2⟩, _ | ⟨⟨q3, b3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1, _, hq1p, _, _, hq12, _, hq2p, _, _, hq23, _, hq3p, _, _, _⟩
  have hn_eq : n = 1155 * A ^ e * q1 ^ b1 * q2 ^ b2 * q3 ^ b3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE A e * (sigmaPE q1 b1 * (sigmaPE q2 b2 * (sigmaPE q3 b3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 := by ring
      _ = 2304 * sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 := by rw [hc]
  have hApos : 0 < A := by omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos hApos e
    have h2 := pow_pos hq1p.pos b1
    have h3 := pow_pos hq2p.pos b2
    have h4 := pow_pos hq3p.pos b3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (1155 * A ^ e * q1 ^ b1 * q2 ^ b2 * q3 ^ b3) <
      2304 * sigmaPE A e * sigmaPE q1 b1 * sigmaPE q2 b2 * sigmaPE q3 b3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  exact absurd hAb_raw (not_lt.mpr (ratio4 (b1 := A) (b2 := Q) (b3 := Q + 2) (b4 := Q + 4)
    (by omega) hQ2 (by omega) (by omega) le_rfl hq1 (by omega) (by omega) hc))

private def winBody (Q : ℕ) (Bs : List ℕ) (m : ℕ) : Bool :=
  decide (Q ≤ m) ||
  smallF m || Bs.contains m

private def windowOK (A HI Q : ℕ) (Bs : List ℕ) : Bool :=
  tailOK A Q && decide (HI % 2 = 1) &&
  (List.range ((Q - HI) / 2 + 1)).all (fun k => winBody Q Bs (HI + 2 * k))

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

private lemma linkG {A HI Q : ℕ} {Bs : List ℕ} (hok : windowOK A HI Q Bs = true)
    (hbox : ∀ q ∈ Bs, Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q,1,false)]
      (q + 2) 2 (10^21)) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 3 (10^21) := by
  simp only [windowOK, Bool.and_eq_true] at hok
  obtain ⟨⟨htail, hHIodd⟩, hwin⟩ := hok
  have hHI : HI % 2 = 1 := of_decide_eq_true hHIodd
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : Q ≤ q
  · exact tailG htail xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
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
    have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
        (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
      rw [List.append_assoc]; exact hpp
    have key := key0 (xs ++ [(q, a)]) [y2, y3] ⟨forall₂_snoc hxs hR, hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key


/- ### Part 8: Boxes with three free tail primes (all exponents of A and B forced to 1) -/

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

private def boxNum3 (A B cap2 cap3 cap4 LL K Smin : ℕ) : Prop :=
  1155 < A ∧ A < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ 2 ≤ cap2 ∧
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

private def boxOK3 (A B cap2 cap3 cap4 LL K Smin : ℕ) (exs L : List ℕ) : Bool :=
  @decide (boxNum3 A B cap2 cap3 cap4 LL K Smin) (boxNum3D A B cap2 cap3 cap4 LL K Smin) &&
  checkPairG A B LL K Smin cap2 cap3 exs L 1 1

private lemma boxG3 {A B cap2 cap3 cap4 LL K Smin : ℕ} {exs L0 : List ℕ}
    (hok : boxOK3 A B cap2 cap3 cap4 LL K Smin exs L0 = true) :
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
  dsimp only [checkPairG] at hck
  simp only [pow_one] at hck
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
      · have := Nat.le_of_dvd (by decide) h1155; omega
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
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · obtain ⟨t0, ht0, hDt⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = t0 := of_decide_eq_true hDt
        have hex : exOK ivs0 (B + 2) cap2 cap3 t0 = true := List.all_eq_true.mp hexs_all t0 ht0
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
        rcases hexi with (hsm | ⟨hpt, hcv⟩) | ⟨hc3, hcv3⟩
        · exact (smallF_spec hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec hvalid0 (by rw [hD]; exact hcv))
            (by clear * - hpt hD; omega)
        · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcv3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3)
            (by clear * - hcond hc3 hp3_lt hD; omega) (by clear * - hcond hp23 hp3_lt hc3 hD; omega)
          exact hins p3 hp3_p (by omega) hp3_dvd (Δ - p3) ⟨T, hT, hs⟩ (by clear * - hc3 hp3_lt hD; omega)
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

private def certOK3 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK3 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    (c.drop 7) (genBase A (c.getD 0 0) 1 1)

private def tailNum4 (A Q : ℕ) : Prop :=
  1155 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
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

private def ok1367_1373C : PLift (certOK3 1367 [1373, 2630, 18317, 243637, 3898, 325, 2162863023, 3894] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1373 : certOK3 1367 [1373, 2630, 18317, 243637, 3898, 325, 2162863023, 3894] = true := ok1367_1373C.down
private def ok1367_1381C : PLift (certOK3 1367 [1381, 2620, 18211, 239433, 3906, 325, 2175446919] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1381 : certOK3 1367 [1381, 2620, 18211, 239433, 3906, 325, 2175446919] = true := ok1367_1381C.down
private def ok1367_1399C : PLift (certOK3 1367 [1399, 2599, 17977, 230323, 3924, 327, 2203760685, 3918] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1399 : certOK3 1367 [1399, 2599, 17977, 230323, 3924, 327, 2203760685, 3918] = true := ok1367_1399C.down
private def ok1367_1409C : PLift (certOK3 1367 [1409, 2587, 17849, 225460, 3934, 328, 2219490555, 3930] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1409 : certOK3 1367 [1409, 2587, 17849, 225460, 3934, 328, 2219490555, 3930] = true := ok1367_1409C.down
private def ok1367_1423C : PLift (certOK3 1367 [1423, 2572, 17674, 218880, 3948, 329, 2241512373, 3942] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1423 : certOK3 1367 [1423, 2572, 17674, 218880, 3948, 329, 2241512373, 3942] = true := ok1367_1423C.down
private def ok1367_1427C : PLift (certOK3 1367 [1427, 2568, 17624, 217047, 3952, 329, 2247804321] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1427 : certOK3 1367 [1427, 2568, 17624, 217047, 3952, 329, 2247804321] = true := ok1367_1427C.down
private def ok1367_1429C : PLift (certOK3 1367 [1429, 2565, 17600, 216139, 3954, 329, 2250950295] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1429 : certOK3 1367 [1429, 2565, 17600, 216139, 3954, 329, 2250950295] = true := ok1367_1429C.down
private def ok1367_1433C : PLift (certOK3 1367 [1433, 2561, 17550, 214336, 3958, 330, 2257242243, 3954] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1433 : certOK3 1367 [1433, 2561, 17550, 214336, 3958, 330, 2257242243, 3954] = true := ok1367_1433C.down
private def ok1367_1439C : PLift (certOK3 1367 [1439, 2555, 17477, 211670, 3964, 330, 2266680165] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1439 : certOK3 1367 [1439, 2555, 17477, 211670, 3964, 330, 2266680165] = true := ok1367_1439C.down
private def ok1367_1447C : PLift (certOK3 1367 [1447, 2546, 17381, 208183, 3972, 331, 2279264061, 3966] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1447 : certOK3 1367 [1447, 2546, 17381, 208183, 3972, 331, 2279264061, 3966] = true := ok1367_1447C.down
private def ok1367_1451C : PLift (certOK3 1367 [1451, 2542, 17333, 206469, 3976, 331, 2285556009] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1451 : certOK3 1367 [1451, 2542, 17333, 206469, 3976, 331, 2285556009] = true := ok1367_1451C.down
private def ok1367_1453C : PLift (certOK3 1367 [1453, 2540, 17309, 205619, 3978, 331, 2288701983] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1453 : certOK3 1367 [1453, 2540, 17309, 205619, 3978, 331, 2288701983] = true := ok1367_1453C.down
private def ok1367_1459C : PLift (certOK3 1367 [1459, 2534, 17238, 203096, 3984, 332, 2298139905, 3978] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1459 : certOK3 1367 [1459, 2534, 17238, 203096, 3984, 332, 2298139905, 3978] = true := ok1367_1459C.down
private def ok1367_1471C : PLift (certOK3 1367 [1471, 2522, 17097, 198172, 3996, 333, 2317015749, 3990] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1471 : certOK3 1367 [1471, 2522, 17097, 198172, 3996, 333, 2317015749, 3990] = true := ok1367_1471C.down
private def ok1367_1481C : PLift (certOK3 1367 [1481, 2513, 16982, 194190, 4006, 334, 2332745619, 4002] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1481 : certOK3 1367 [1481, 2513, 16982, 194190, 4006, 334, 2332745619, 4002] = true := ok1367_1481C.down
private def ok1367_1483C : PLift (certOK3 1367 [1483, 2511, 16959, 193407, 4008, 334, 2335891593, 4002] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1483 : certOK3 1367 [1483, 2511, 16959, 193407, 4008, 334, 2335891593, 4002] = true := ok1367_1483C.down
private def ok1367_1487C : PLift (certOK3 1367 [1487, 2507, 16914, 191852, 4012, 334, 2342183541] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1487 : certOK3 1367 [1487, 2507, 16914, 191852, 4012, 334, 2342183541] = true := ok1367_1487C.down
private def ok1367_1489C : PLift (certOK3 1367 [1489, 2505, 16891, 191081, 4014, 334, 2345329515] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1489 : certOK3 1367 [1489, 2505, 16891, 191081, 4014, 334, 2345329515] = true := ok1367_1489C.down
private def ok1367_1493C : PLift (certOK3 1367 [1493, 2501, 16846, 189552, 4018, 335, 2351621463, 4014] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1493 : certOK3 1367 [1493, 2501, 16846, 189552, 4018, 335, 2351621463, 4014] = true := ok1367_1493C.down
private def ok1367_1499C : PLift (certOK3 1367 [1499, 2496, 16778, 187288, 4024, 335, 2361059385] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1499 : certOK3 1367 [1499, 2496, 16778, 187288, 4024, 335, 2361059385] = true := ok1367_1499C.down
private def ok1367_1511C : PLift (certOK3 1367 [1511, 2485, 16645, 182867, 4036, 336, 2379935229] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1511 : certOK3 1367 [1511, 2485, 16645, 182867, 4036, 336, 2379935229] = true := ok1367_1511C.down
private def ok1367_1523C : PLift (certOK3 1367 [1523, 2474, 16514, 178584, 4048, 337, 2398811073] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1523 : certOK3 1367 [1523, 2474, 16514, 178584, 4048, 337, 2398811073] = true := ok1367_1523C.down
private def ok1367_1531C : PLift (certOK3 1367 [1531, 2467, 16428, 175802, 4056, 338, 2411394969, 4050] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1531 : certOK3 1367 [1531, 2467, 16428, 175802, 4056, 338, 2411394969, 4050] = true := ok1367_1531C.down
private def ok1367_1543C : PLift (certOK3 1367 [1543, 2457, 16300, 171738, 4068, 339, 2430270813, 4062] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1543 : certOK3 1367 [1543, 2457, 16300, 171738, 4068, 339, 2430270813, 4062] = true := ok1367_1543C.down
private def ok1367_1549C : PLift (certOK3 1367 [1549, 2452, 16237, 169752, 4074, 339, 2439708735] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1549 : certOK3 1367 [1549, 2452, 16237, 169752, 4074, 339, 2439708735] = true := ok1367_1549C.down
private def ok1367_1553C : PLift (certOK3 1367 [1553, 2448, 16195, 168446, 4078, 340, 2446000683, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1553 : certOK3 1367 [1553, 2448, 16195, 168446, 4078, 340, 2446000683, 4074] = true := ok1367_1553C.down
private def ok1367_1559C : PLift (certOK3 1367 [1559, 2443, 16133, 166511, 4084, 340, 2455438605] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1559 : certOK3 1367 [1559, 2443, 16133, 166511, 4084, 340, 2455438605] = true := ok1367_1559C.down
private def ok1367_1567C : PLift (certOK3 1367 [1567, 2437, 16051, 163977, 4092, 341, 2468022501, 4086] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1567 : certOK3 1367 [1567, 2437, 16051, 163977, 4092, 341, 2468022501, 4086] = true := ok1367_1567C.down
private def ok1367_1571C : PLift (certOK3 1367 [1571, 2434, 16010, 162729, 4096, 341, 2474314449] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1571 : certOK3 1367 [1571, 2434, 16010, 162729, 4096, 341, 2474314449] = true := ok1367_1571C.down
private def ok1367_1579C : PLift (certOK3 1367 [1579, 2427, 15929, 160271, 4104, 342, 2486898345, 4098] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1579 : certOK3 1367 [1579, 2427, 15929, 160271, 4104, 342, 2486898345, 4098] = true := ok1367_1579C.down
private def ok1367_1583C : PLift (certOK3 1367 [1583, 2424, 15889, 159061, 4104, 342, 2493190293] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1583 : certOK3 1367 [1583, 2424, 15889, 159061, 4104, 342, 2493190293] = true := ok1367_1583C.down
private def ok1367_1597C : PLift (certOK3 1367 [1597, 2413, 15749, 154920, 1158, 96, 2515212111] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1597 : certOK3 1367 [1597, 2413, 15749, 154920, 1158, 96, 2515212111] = true := ok1367_1597C.down
private def ok1367_1601C : PLift (certOK3 1367 [1601, 2410, 15710, 153763, 1158, 96, 2521504059] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1601 : certOK3 1367 [1601, 2410, 15710, 153763, 1158, 96, 2521504059] = true := ok1367_1601C.down
private def ok1367_1607C : PLift (certOK3 1367 [1607, 2406, 15651, 152049, 1158, 96, 2530941981] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1607 : certOK3 1367 [1607, 2406, 15651, 152049, 1158, 96, 2530941981] = true := ok1367_1607C.down
private def ok1367_1609C : PLift (certOK3 1367 [1609, 2404, 15632, 151483, 1158, 96, 2534087955] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1609 : certOK3 1367 [1609, 2404, 15632, 151483, 1158, 96, 2534087955] = true := ok1367_1609C.down
private def ok1367_1613C : PLift (certOK3 1367 [1613, 2401, 15593, 150361, 1158, 96, 2540379903] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1613 : certOK3 1367 [1613, 2401, 15593, 150361, 1158, 96, 2540379903] = true := ok1367_1613C.down
private def ok1367_1619C : PLift (certOK3 1367 [1619, 2397, 15535, 148697, 1158, 96, 2549817825] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1619 : certOK3 1367 [1619, 2397, 15535, 148697, 1158, 96, 2549817825] = true := ok1367_1619C.down
private def ok1367_1621C : PLift (certOK3 1367 [1621, 2395, 15516, 148148, 1158, 96, 2552963799] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1621 : certOK3 1367 [1621, 2395, 15516, 148148, 1158, 96, 2552963799] = true := ok1367_1621C.down
private def ok1367_1627C : PLift (certOK3 1367 [1627, 2391, 15459, 146517, 1158, 96, 2562401721] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1627 : certOK3 1367 [1627, 2391, 15459, 146517, 1158, 96, 2562401721] = true := ok1367_1627C.down
private def ok1367_1637C : PLift (certOK3 1367 [1637, 2384, 15365, 143852, 1158, 96, 2578131591] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1637 : certOK3 1367 [1637, 2384, 15365, 143852, 1158, 96, 2578131591] = true := ok1367_1637C.down
private def ok1367_1657C : PLift (certOK3 1367 [1657, 2370, 15179, 138712, 1158, 96, 2609591331] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1657 : certOK3 1367 [1657, 2370, 15179, 138712, 1158, 96, 2609591331] = true := ok1367_1657C.down
private def ok1367_1663C : PLift (certOK3 1367 [1663, 2366, 15125, 137217, 1158, 96, 2619029253] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1663 : certOK3 1367 [1663, 2366, 15125, 137217, 1158, 96, 2619029253] = true := ok1367_1663C.down
private def ok1367_1667C : PLift (certOK3 1367 [1667, 2363, 15088, 136233, 1158, 96, 2625321201] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1667 : certOK3 1367 [1667, 2363, 15088, 136233, 1158, 96, 2625321201] = true := ok1367_1667C.down
private def ok1367_1669C : PLift (certOK3 1367 [1669, 2362, 15070, 135745, 1158, 96, 2628467175] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1669 : certOK3 1367 [1669, 2362, 15070, 135745, 1158, 96, 2628467175] = true := ok1367_1669C.down
private def ok1367_1693C : PLift (certOK3 1367 [1693, 2346, 14857, 130060, 1158, 96, 2666218863] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1693 : certOK3 1367 [1693, 2346, 14857, 130060, 1158, 96, 2666218863] = true := ok1367_1693C.down
private def ok1367_1697C : PLift (certOK3 1367 [1697, 2344, 14822, 129143, 1158, 96, 2672510811] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1697 : certOK3 1367 [1697, 2344, 14822, 129143, 1158, 96, 2672510811] = true := ok1367_1697C.down
private def ok1367_1699C : PLift (certOK3 1367 [1699, 2342, 14804, 128688, 1158, 96, 2675656785] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1699 : certOK3 1367 [1699, 2342, 14804, 128688, 1158, 96, 2675656785] = true := ok1367_1699C.down
private def ok1367_1709C : PLift (certOK3 1367 [1709, 2336, 14718, 126445, 1158, 96, 2691386655] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1709 : certOK3 1367 [1709, 2336, 14718, 126445, 1158, 96, 2691386655] = true := ok1367_1709C.down
private def ok1367_1721C : PLift (certOK3 1367 [1721, 2329, 14615, 123821, 1158, 96, 2710262499] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1721 : certOK3 1367 [1721, 2329, 14615, 123821, 1158, 96, 2710262499] = true := ok1367_1721C.down
private def ok1367_1723C : PLift (certOK3 1367 [1723, 2327, 14598, 123391, 1158, 96, 2713408473] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1723 : certOK3 1367 [1723, 2327, 14598, 123391, 1158, 96, 2713408473] = true := ok1367_1723C.down
private def ok1367_1733C : PLift (certOK3 1367 [1733, 2321, 14514, 121270, 1158, 96, 2729138343] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1733 : certOK3 1367 [1733, 2321, 14514, 121270, 1158, 96, 2729138343] = true := ok1367_1733C.down
private def ok1367_1741C : PLift (certOK3 1367 [1741, 2317, 14447, 119608, 1158, 96, 2741722239] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1741 : certOK3 1367 [1741, 2317, 14447, 119608, 1158, 96, 2741722239] = true := ok1367_1741C.down
private def ok1367_1747C : PLift (certOK3 1367 [1747, 2313, 14398, 118381, 1158, 96, 2751160161] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1747 : certOK3 1367 [1747, 2313, 14398, 118381, 1158, 96, 2751160161] = true := ok1367_1747C.down
private def ok1367_1753C : PLift (certOK3 1367 [1753, 2310, 14349, 117171, 1158, 96, 2760598083] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1753 : certOK3 1367 [1753, 2310, 14349, 117171, 1158, 96, 2760598083] = true := ok1367_1753C.down
private def ok1367_1759C : PLift (certOK3 1367 [1759, 2306, 14300, 115978, 1158, 96, 2770036005] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1759 : certOK3 1367 [1759, 2306, 14300, 115978, 1158, 96, 2770036005] = true := ok1367_1759C.down
private def ok1367_1777C : PLift (certOK3 1367 [1777, 2296, 14155, 112493, 1158, 96, 2798349771] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1777 : certOK3 1367 [1777, 2296, 14155, 112493, 1158, 96, 2798349771] = true := ok1367_1777C.down
private def ok1367_1783C : PLift (certOK3 1367 [1783, 2293, 14107, 111362, 1158, 96, 2807787693] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1783 : certOK3 1367 [1783, 2293, 14107, 111362, 1158, 96, 2807787693] = true := ok1367_1783C.down
private def ok1367_1787C : PLift (certOK3 1367 [1787, 2290, 14076, 110617, 1158, 96, 2814079641] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1787 : certOK3 1367 [1787, 2290, 14076, 110617, 1158, 96, 2814079641] = true := ok1367_1787C.down
private def ok1367_1789C : PLift (certOK3 1367 [1789, 2289, 14060, 110247, 1158, 96, 2817225615] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1789 : certOK3 1367 [1789, 2289, 14060, 110247, 1158, 96, 2817225615] = true := ok1367_1789C.down
private def ok1367_1801C : PLift (certOK3 1367 [1801, 2283, 13966, 108060, 1158, 96, 2836101459] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1801 : certOK3 1367 [1801, 2283, 13966, 108060, 1158, 96, 2836101459] = true := ok1367_1801C.down
private def ok1367_1811C : PLift (certOK3 1367 [1811, 2278, 13889, 106282, 1158, 96, 2851831329] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1811 : certOK3 1367 [1811, 2278, 13889, 106282, 1158, 96, 2851831329] = true := ok1367_1811C.down
private def ok1367_1823C : PLift (certOK3 1367 [1823, 2271, 13798, 104199, 1158, 96, 2870707173] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1823 : certOK3 1367 [1823, 2271, 13798, 104199, 1158, 96, 2870707173] = true := ok1367_1823C.down
private def ok1367_1831C : PLift (certOK3 1367 [1831, 2267, 13738, 102841, 1158, 96, 2883291069] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1831 : certOK3 1367 [1831, 2267, 13738, 102841, 1158, 96, 2883291069] = true := ok1367_1831C.down
private def ok1367_1847C : PLift (certOK3 1367 [1847, 2259, 13619, 100194, 1158, 96, 2908458861] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1847 : certOK3 1367 [1847, 2259, 13619, 100194, 1158, 96, 2908458861] = true := ok1367_1847C.down
private def ok1367_1861C : PLift (certOK3 1367 [1861, 2252, 13516, 97952, 1158, 96, 2930480679] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1861 : certOK3 1367 [1861, 2252, 13516, 97952, 1158, 96, 2930480679] = true := ok1367_1861C.down
private def ok1367_1867C : PLift (certOK3 1367 [1867, 2249, 13473, 97012, 1158, 96, 2939918601] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1867 : certOK3 1367 [1867, 2249, 13473, 97012, 1158, 96, 2939918601] = true := ok1367_1867C.down
private def ok1367_1871C : PLift (certOK3 1367 [1871, 2247, 13444, 96392, 1158, 96, 2946210549] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1871 : certOK3 1367 [1871, 2247, 13444, 96392, 1158, 96, 2946210549] = true := ok1367_1871C.down
private def ok1367_1873C : PLift (certOK3 1367 [1873, 2246, 13430, 96083, 1158, 96, 2949356523] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1873 : certOK3 1367 [1873, 2246, 13430, 96083, 1158, 96, 2949356523] = true := ok1367_1873C.down
private def ok1367_1877C : PLift (certOK3 1367 [1877, 2244, 13401, 95471, 1158, 96, 2955648471] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1877 : certOK3 1367 [1877, 2244, 13401, 95471, 1158, 96, 2955648471] = true := ok1367_1877C.down
private def ok1367_1879C : PLift (certOK3 1367 [1879, 2243, 13387, 95167, 1158, 96, 2958794445] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1879 : certOK3 1367 [1879, 2243, 13387, 95167, 1158, 96, 2958794445] = true := ok1367_1879C.down
private def ok1367_1889C : PLift (certOK3 1367 [1889, 2239, 13316, 93665, 1158, 96, 2974524315] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1889 : certOK3 1367 [1889, 2239, 13316, 93665, 1158, 96, 2974524315] = true := ok1367_1889C.down
private def ok1367_1901C : PLift (certOK3 1367 [1901, 2233, 13232, 91904, 1158, 96, 2993400159] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1901 : certOK3 1367 [1901, 2233, 13232, 91904, 1158, 96, 2993400159] = true := ok1367_1901C.down
private def ok1367_1907C : PLift (certOK3 1367 [1907, 2230, 13191, 91040, 1158, 96, 3002838081] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1907 : certOK3 1367 [1907, 2230, 13191, 91040, 1158, 96, 3002838081] = true := ok1367_1907C.down
private def ok1367_1913C : PLift (certOK3 1367 [1913, 2228, 13149, 90187, 1158, 96, 3012276003] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1913 : certOK3 1367 [1913, 2228, 13149, 90187, 1158, 96, 3012276003] = true := ok1367_1913C.down
private def ok1367_1931C : PLift (certOK3 1367 [1931, 2220, 13027, 87691, 1158, 96, 3040589769] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1931 : certOK3 1367 [1931, 2220, 13027, 87691, 1158, 96, 3040589769] = true := ok1367_1931C.down
private def ok1367_1933C : PLift (certOK3 1367 [1933, 2219, 13013, 87420, 1158, 96, 3043735743] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1933 : certOK3 1367 [1933, 2219, 13013, 87420, 1158, 96, 3043735743] = true := ok1367_1933C.down
private def ok1367_1949C : PLift (certOK3 1367 [1949, 2212, 12906, 85287, 1158, 96, 3068903535] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1949 : certOK3 1367 [1949, 2212, 12906, 85287, 1158, 96, 3068903535] = true := ok1367_1949C.down
private def ok1367_1951C : PLift (certOK3 1367 [1951, 2211, 12893, 85025, 1158, 96, 3072049509] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1951 : certOK3 1367 [1951, 2211, 12893, 85025, 1158, 96, 3072049509] = true := ok1367_1951C.down
private def ok1367_1973C : PLift (certOK3 1367 [1973, 2202, 12750, 82215, 1158, 96, 3106655223] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1973 : certOK3 1367 [1973, 2202, 12750, 82215, 1158, 96, 3106655223] = true := ok1367_1973C.down
private def ok1367_1979C : PLift (certOK3 1367 [1979, 2199, 12711, 81470, 1158, 96, 3116093145] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1979 : certOK3 1367 [1979, 2199, 12711, 81470, 1158, 96, 3116093145] = true := ok1367_1979C.down
private def ok1367_1987C : PLift (certOK3 1367 [1987, 2196, 12660, 80491, 1158, 96, 3128677041] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1987 : certOK3 1367 [1987, 2196, 12660, 80491, 1158, 96, 3128677041] = true := ok1367_1987C.down
private def ok1367_1993C : PLift (certOK3 1367 [1993, 2193, 12622, 79767, 1158, 96, 3138114963] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1993 : certOK3 1367 [1993, 2193, 12622, 79767, 1158, 96, 3138114963] = true := ok1367_1993C.down
private def ok1367_1997C : PLift (certOK3 1367 [1997, 2192, 12596, 79289, 1158, 96, 3144406911] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1997 : certOK3 1367 [1997, 2192, 12596, 79289, 1158, 96, 3144406911] = true := ok1367_1997C.down
private def ok1367_1999C : PLift (certOK3 1367 [1999, 2191, 12584, 79052, 1158, 96, 3147552885] = true) := ⟨by decide +kernel⟩
private lemma ok1367_1999 : certOK3 1367 [1999, 2191, 12584, 79052, 1158, 96, 3147552885] = true := ok1367_1999C.down
private def ok1367_2003C : PLift (certOK3 1367 [2003, 2189, 12559, 78580, 1158, 96, 3153844833] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2003 : certOK3 1367 [2003, 2189, 12559, 78580, 1158, 96, 3153844833] = true := ok1367_2003C.down
private def ok1367_2011C : PLift (certOK3 1367 [2011, 2186, 12509, 77646, 1158, 96, 3166428729] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2011 : certOK3 1367 [2011, 2186, 12509, 77646, 1158, 96, 3166428729] = true := ok1367_2011C.down
private def ok1367_2017C : PLift (certOK3 1367 [2017, 2184, 12472, 76956, 1158, 96, 3175866651] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2017 : certOK3 1367 [2017, 2184, 12472, 76956, 1158, 96, 3175866651] = true := ok1367_2017C.down
private def ok1367_2027C : PLift (certOK3 1367 [2027, 2180, 12410, 75824, 1158, 96, 3191596521] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2027 : certOK3 1367 [2027, 2180, 12410, 75824, 1158, 96, 3191596521] = true := ok1367_2027C.down
private def ok1367_2029C : PLift (certOK3 1367 [2029, 2179, 12398, 75600, 1158, 96, 3194742495] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2029 : certOK3 1367 [2029, 2179, 12398, 75600, 1158, 96, 3194742495] = true := ok1367_2029C.down
private def ok1367_2039C : PLift (certOK3 1367 [2039, 2175, 12337, 74494, 1158, 96, 3210472365] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2039 : certOK3 1367 [2039, 2175, 12337, 74494, 1158, 96, 3210472365] = true := ok1367_2039C.down
private def ok1367_2053C : PLift (certOK3 1367 [2053, 2170, 12253, 72982, 1158, 96, 3232494183] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2053 : certOK3 1367 [2053, 2170, 12253, 72982, 1158, 96, 3232494183] = true := ok1367_2053C.down
private def ok1367_2063C : PLift (certOK3 1367 [2063, 2166, 12194, 71927, 1158, 96, 3248224053] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2063 : certOK3 1367 [2063, 2166, 12194, 71927, 1158, 96, 3248224053] = true := ok1367_2063C.down
private def ok1367_2069C : PLift (certOK3 1367 [2069, 2164, 12158, 71304, 1158, 96, 3257661975] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2069 : certOK3 1367 [2069, 2164, 12158, 71304, 1158, 96, 3257661975] = true := ok1367_2069C.down
private def ok1367_2081C : PLift (certOK3 1367 [2081, 2160, 12088, 70079, 1158, 96, 3276537819] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2081 : certOK3 1367 [2081, 2160, 12088, 70079, 1158, 96, 3276537819] = true := ok1367_2081C.down
private def ok1367_2083C : PLift (certOK3 1367 [2083, 2159, 12077, 69877, 1158, 96, 3279683793] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2083 : certOK3 1367 [2083, 2159, 12077, 69877, 1158, 96, 3279683793] = true := ok1367_2083C.down
private def ok1367_2087C : PLift (certOK3 1367 [2087, 2158, 12053, 69476, 1158, 96, 3285975741] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2087 : certOK3 1367 [2087, 2158, 12053, 69476, 1158, 96, 3285975741] = true := ok1367_2087C.down
private def ok1367_2089C : PLift (certOK3 1367 [2089, 2157, 12042, 69277, 1158, 96, 3289121715] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2089 : certOK3 1367 [2089, 2157, 12042, 69277, 1158, 96, 3289121715] = true := ok1367_2089C.down
private def ok1367_2099C : PLift (certOK3 1367 [2099, 2153, 11985, 68293, 1158, 96, 3304851585] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2099 : certOK3 1367 [2099, 2153, 11985, 68293, 1158, 96, 3304851585] = true := ok1367_2099C.down
private def ok1367_2111C : PLift (certOK3 1367 [2111, 2149, 11917, 67136, 1158, 96, 3323727429] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2111 : certOK3 1367 [2111, 2149, 11917, 67136, 1158, 96, 3323727429] = true := ok1367_2111C.down
private def ok1367_2113C : PLift (certOK3 1367 [2113, 2149, 11905, 66946, 1158, 96, 3326873403] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2113 : certOK3 1367 [2113, 2149, 11905, 66946, 1158, 96, 3326873403] = true := ok1367_2113C.down
private def ok1367_2129C : PLift (certOK3 1367 [2129, 2143, 11816, 65449, 1158, 96, 3352041195] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2129 : certOK3 1367 [2129, 2143, 11816, 65449, 1158, 96, 3352041195] = true := ok1367_2129C.down
private def ok1367_2131C : PLift (certOK3 1367 [2131, 2142, 11805, 65265, 1158, 96, 3355187169] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2131 : certOK3 1367 [2131, 2142, 11805, 65265, 1158, 96, 3355187169] = true := ok1367_2131C.down
private def ok1367_2137C : PLift (certOK3 1367 [2137, 2140, 11772, 64717, 1158, 96, 3364625091] = true) := ⟨by decide +kernel⟩
private lemma ok1367_2137 : certOK3 1367 [2137, 2140, 11772, 64717, 1158, 96, 3364625091] = true := ok1367_2137C.down

private def window1367C : PLift (windowOK4 1367 1369 2138 [1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137] = true) := ⟨by decide +kernel⟩

private lemma chain1367 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1367,1,false)] (1367 + 2) 4 (10^21) := by
  refine linkG4 window1367C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1367_1373, boxG3 ok1367_1381, boxG3 ok1367_1399, boxG3 ok1367_1409, boxG3 ok1367_1423, boxG3 ok1367_1427, boxG3 ok1367_1429, boxG3 ok1367_1433, boxG3 ok1367_1439, boxG3 ok1367_1447, boxG3 ok1367_1451, boxG3 ok1367_1453, boxG3 ok1367_1459, boxG3 ok1367_1471, boxG3 ok1367_1481, boxG3 ok1367_1483, boxG3 ok1367_1487, boxG3 ok1367_1489, boxG3 ok1367_1493, boxG3 ok1367_1499, boxG3 ok1367_1511, boxG3 ok1367_1523, boxG3 ok1367_1531, boxG3 ok1367_1543, boxG3 ok1367_1549, boxG3 ok1367_1553, boxG3 ok1367_1559, boxG3 ok1367_1567, boxG3 ok1367_1571, boxG3 ok1367_1579, boxG3 ok1367_1583, boxG3 ok1367_1597, boxG3 ok1367_1601, boxG3 ok1367_1607, boxG3 ok1367_1609, boxG3 ok1367_1613, boxG3 ok1367_1619, boxG3 ok1367_1621, boxG3 ok1367_1627, boxG3 ok1367_1637, boxG3 ok1367_1657, boxG3 ok1367_1663, boxG3 ok1367_1667, boxG3 ok1367_1669, boxG3 ok1367_1693, boxG3 ok1367_1697, boxG3 ok1367_1699, boxG3 ok1367_1709, boxG3 ok1367_1721, boxG3 ok1367_1723, boxG3 ok1367_1733, boxG3 ok1367_1741, boxG3 ok1367_1747, boxG3 ok1367_1753, boxG3 ok1367_1759, boxG3 ok1367_1777, boxG3 ok1367_1783, boxG3 ok1367_1787, boxG3 ok1367_1789, boxG3 ok1367_1801, boxG3 ok1367_1811, boxG3 ok1367_1823, boxG3 ok1367_1831, boxG3 ok1367_1847, boxG3 ok1367_1861, boxG3 ok1367_1867, boxG3 ok1367_1871, boxG3 ok1367_1873, boxG3 ok1367_1877, boxG3 ok1367_1879, boxG3 ok1367_1889, boxG3 ok1367_1901, boxG3 ok1367_1907, boxG3 ok1367_1913, boxG3 ok1367_1931, boxG3 ok1367_1933, boxG3 ok1367_1949, boxG3 ok1367_1951, boxG3 ok1367_1973, boxG3 ok1367_1979, boxG3 ok1367_1987, boxG3 ok1367_1993, boxG3 ok1367_1997, boxG3 ok1367_1999, boxG3 ok1367_2003, boxG3 ok1367_2011, boxG3 ok1367_2017, boxG3 ok1367_2027, boxG3 ok1367_2029, boxG3 ok1367_2039, boxG3 ok1367_2053, boxG3 ok1367_2063, boxG3 ok1367_2069, boxG3 ok1367_2081, boxG3 ok1367_2083, boxG3 ok1367_2087, boxG3 ok1367_2089, boxG3 ok1367_2099, boxG3 ok1367_2111, boxG3 ok1367_2113, boxG3 ok1367_2129, boxG3 ok1367_2131, boxG3 ok1367_2137]

private def ok1373_1381C : PLift (certOK3 1373 [1381, 2613, 18171, 238387, 3912, 326, 2184981357, 3906] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1381 : certOK3 1373 [1381, 2613, 18171, 238387, 3912, 326, 2184981357, 3906] = true := ok1373_1381C.down
private def ok1373_1399C : PLift (certOK3 1373 [1399, 2592, 17937, 229316, 3930, 327, 2213419215] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1399 : certOK3 1373 [1399, 2592, 17937, 229316, 3930, 327, 2213419215] = true := ok1373_1399C.down
private def ok1373_1409C : PLift (certOK3 1373 [1409, 2580, 17810, 224475, 3940, 328, 2229218025] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1409 : certOK3 1373 [1409, 2580, 17810, 224475, 3940, 328, 2229218025] = true := ok1373_1409C.down
private def ok1373_1423C : PLift (certOK3 1373 [1423, 2565, 17635, 217924, 3954, 329, 2251336359] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1423 : certOK3 1373 [1423, 2565, 17635, 217924, 3954, 329, 2251336359] = true := ok1373_1423C.down
private def ok1373_1427C : PLift (certOK3 1373 [1427, 2561, 17586, 216099, 3958, 330, 2257655883, 3954] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1427 : certOK3 1373 [1427, 2561, 17586, 216099, 3958, 330, 2257655883, 3954] = true := ok1373_1427C.down
private def ok1373_1429C : PLift (certOK3 1373 [1429, 2558, 17561, 215194, 3960, 330, 2260815645, 3954] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1429 : certOK3 1373 [1429, 2558, 17561, 215194, 3960, 330, 2260815645, 3954] = true := ok1373_1429C.down
private def ok1373_1433C : PLift (certOK3 1373 [1433, 2554, 17512, 213400, 3964, 330, 2267135169] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1433 : certOK3 1373 [1433, 2554, 17512, 213400, 3964, 330, 2267135169] = true := ok1373_1433C.down
private def ok1373_1439C : PLift (certOK3 1373 [1439, 2548, 17439, 210745, 3970, 331, 2276614455, 3966] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1439 : certOK3 1373 [1439, 2548, 17439, 210745, 3970, 331, 2276614455, 3966] = true := ok1373_1439C.down
private def ok1373_1447C : PLift (certOK3 1373 [1447, 2540, 17343, 207274, 3978, 331, 2289253503] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1447 : certOK3 1373 [1447, 2540, 17343, 207274, 3978, 331, 2289253503] = true := ok1373_1447C.down
private def ok1373_1451C : PLift (certOK3 1373 [1451, 2535, 17295, 205567, 3982, 332, 2295573027, 3978] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1451 : certOK3 1373 [1451, 2535, 17295, 205567, 3982, 332, 2295573027, 3978] = true := ok1373_1451C.down
private def ok1373_1453C : PLift (certOK3 1373 [1453, 2533, 17271, 204720, 3984, 332, 2298732789, 3978] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1453 : certOK3 1373 [1453, 2533, 17271, 204720, 3984, 332, 2298732789, 3978] = true := ok1373_1453C.down
private def ok1373_1459C : PLift (certOK3 1373 [1459, 2527, 17200, 202208, 3990, 332, 2308212075] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1459 : certOK3 1373 [1459, 2527, 17200, 202208, 3990, 332, 2308212075] = true := ok1373_1459C.down
private def ok1373_1471C : PLift (certOK3 1373 [1471, 2515, 17060, 197306, 4002, 333, 2327170647] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1471 : certOK3 1373 [1471, 2515, 17060, 197306, 4002, 333, 2327170647] = true := ok1373_1471C.down
private def ok1373_1481C : PLift (certOK3 1373 [1481, 2506, 16945, 193342, 4012, 334, 2342969457] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1481 : certOK3 1373 [1481, 2506, 16945, 193342, 4012, 334, 2342969457] = true := ok1373_1481C.down
private def ok1373_1483C : PLift (certOK3 1373 [1483, 2504, 16922, 192562, 4014, 334, 2346129219] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1483 : certOK3 1373 [1483, 2504, 16922, 192562, 4014, 334, 2346129219] = true := ok1373_1483C.down
private def ok1373_1487C : PLift (certOK3 1373 [1487, 2500, 16877, 191014, 4018, 335, 2352448743, 4014] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1487 : certOK3 1373 [1487, 2500, 16877, 191014, 4018, 335, 2352448743, 4014] = true := ok1373_1487C.down
private def ok1373_1489C : PLift (certOK3 1373 [1489, 2498, 16854, 190246, 4020, 335, 2355608505, 4014] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1489 : certOK3 1373 [1489, 2498, 16854, 190246, 4020, 335, 2355608505, 4014] = true := ok1373_1489C.down
private def ok1373_1493C : PLift (certOK3 1373 [1493, 2494, 16809, 188723, 4024, 335, 2361928029] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1493 : certOK3 1373 [1493, 2494, 16809, 188723, 4024, 335, 2361928029] = true := ok1373_1493C.down
private def ok1373_1499C : PLift (certOK3 1373 [1499, 2489, 16742, 186469, 4030, 336, 2371407315, 4026] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1499 : certOK3 1373 [1499, 2489, 16742, 186469, 4030, 336, 2371407315, 4026] = true := ok1373_1499C.down
private def ok1373_1511C : PLift (certOK3 1373 [1511, 2478, 16609, 182068, 4042, 337, 2390365887, 4038] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1511 : certOK3 1373 [1511, 2478, 16609, 182068, 4042, 337, 2390365887, 4038] = true := ok1373_1511C.down
private def ok1373_1523C : PLift (certOK3 1373 [1523, 2467, 16478, 177803, 4054, 338, 2409324459, 4050] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1523 : certOK3 1373 [1523, 2467, 16478, 177803, 4054, 338, 2409324459, 4050] = true := ok1373_1523C.down
private def ok1373_1531C : PLift (certOK3 1373 [1531, 2460, 16392, 175034, 4062, 338, 2421963507] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1531 : certOK3 1373 [1531, 2460, 16392, 175034, 4062, 338, 2421963507] = true := ok1373_1531C.down
private def ok1373_1543C : PLift (certOK3 1373 [1543, 2450, 16264, 170987, 4074, 339, 2440922079] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1543 : certOK3 1373 [1543, 2450, 16264, 170987, 4074, 339, 2440922079] = true := ok1373_1543C.down
private def ok1373_1549C : PLift (certOK3 1373 [1549, 2445, 16202, 169011, 4080, 340, 2450401365, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1549 : certOK3 1373 [1549, 2445, 16202, 169011, 4080, 340, 2450401365, 4074] = true := ok1373_1549C.down
private def ok1373_1553C : PLift (certOK3 1373 [1553, 2442, 16160, 167710, 4084, 340, 2456720889] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1553 : certOK3 1373 [1553, 2442, 16160, 167710, 4084, 340, 2456720889] = true := ok1373_1553C.down
private def ok1373_1559C : PLift (certOK3 1373 [1559, 2437, 16098, 165783, 4090, 341, 2466200175, 4086] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1559 : certOK3 1373 [1559, 2437, 16098, 165783, 4090, 341, 2466200175, 4086] = true := ok1373_1559C.down
private def ok1373_1567C : PLift (certOK3 1373 [1567, 2430, 16016, 163260, 4098, 341, 2478839223] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1567 : certOK3 1373 [1567, 2430, 16016, 163260, 4098, 341, 2478839223] = true := ok1373_1567C.down
private def ok1373_1571C : PLift (certOK3 1373 [1571, 2427, 15975, 162018, 4102, 342, 2485158747, 4098] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1571 : certOK3 1373 [1571, 2427, 15975, 162018, 4102, 342, 2485158747, 4098] = true := ok1373_1571C.down
private def ok1373_1579C : PLift (certOK3 1373 [1579, 2421, 15894, 159571, 4110, 342, 2497797795] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1579 : certOK3 1373 [1579, 2421, 15894, 159571, 4110, 342, 2497797795] = true := ok1373_1579C.down
private def ok1373_1583C : PLift (certOK3 1373 [1583, 2418, 15854, 158366, 4114, 343, 2504117319, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1583 : certOK3 1373 [1583, 2418, 15854, 158366, 4114, 343, 2504117319, 4110] = true := ok1373_1583C.down
private def ok1373_1597C : PLift (certOK3 1373 [1597, 2407, 15715, 154243, 4122, 343, 2526235653] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1597 : certOK3 1373 [1597, 2407, 15715, 154243, 4122, 343, 2526235653] = true := ok1373_1597C.down
private def ok1373_1601C : PLift (certOK3 1373 [1601, 2404, 15676, 153091, 4122, 343, 2532555177] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1601 : certOK3 1373 [1601, 2404, 15676, 153091, 4122, 343, 2532555177] = true := ok1373_1601C.down
private def ok1373_1607C : PLift (certOK3 1373 [1607, 2400, 15617, 151385, 1158, 96, 2542034463] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1607 : certOK3 1373 [1607, 2400, 15617, 151385, 1158, 96, 2542034463] = true := ok1373_1607C.down
private def ok1373_1609C : PLift (certOK3 1373 [1609, 2398, 15598, 150821, 1158, 96, 2545194225] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1609 : certOK3 1373 [1609, 2398, 15598, 150821, 1158, 96, 2545194225] = true := ok1373_1609C.down
private def ok1373_1613C : PLift (certOK3 1373 [1613, 2395, 15559, 149704, 1158, 96, 2551513749] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1613 : certOK3 1373 [1613, 2395, 15559, 149704, 1158, 96, 2551513749] = true := ok1373_1613C.down
private def ok1373_1619C : PLift (certOK3 1373 [1619, 2391, 15501, 148047, 1158, 96, 2560993035] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1619 : certOK3 1373 [1619, 2391, 15501, 148047, 1158, 96, 2560993035] = true := ok1373_1619C.down
private def ok1373_1621C : PLift (certOK3 1373 [1621, 2389, 15482, 147501, 1158, 96, 2564152797] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1621 : certOK3 1373 [1621, 2389, 15482, 147501, 1158, 96, 2564152797] = true := ok1373_1621C.down
private def ok1373_1627C : PLift (certOK3 1373 [1627, 2385, 15425, 145877, 1158, 96, 2573632083] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1627 : certOK3 1373 [1627, 2385, 15425, 145877, 1158, 96, 2573632083] = true := ok1373_1627C.down
private def ok1373_1637C : PLift (certOK3 1373 [1637, 2378, 15331, 143223, 1158, 96, 2589430893] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1637 : certOK3 1373 [1637, 2378, 15331, 143223, 1158, 96, 2589430893] = true := ok1373_1637C.down
private def ok1373_1657C : PLift (certOK3 1373 [1657, 2364, 15146, 138105, 1158, 96, 2621028513] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1657 : certOK3 1373 [1657, 2364, 15146, 138105, 1158, 96, 2621028513] = true := ok1373_1657C.down
private def ok1373_1663C : PLift (certOK3 1373 [1663, 2360, 15092, 136618, 1158, 96, 2630507799] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1663 : certOK3 1373 [1663, 2360, 15092, 136618, 1158, 96, 2630507799] = true := ok1373_1663C.down
private def ok1373_1667C : PLift (certOK3 1373 [1667, 2357, 15055, 135638, 1158, 96, 2636827323] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1667 : certOK3 1373 [1667, 2357, 15055, 135638, 1158, 96, 2636827323] = true := ok1373_1667C.down
private def ok1373_1669C : PLift (certOK3 1373 [1669, 2356, 15037, 135151, 1158, 96, 2639987085] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1669 : certOK3 1373 [1669, 2356, 15037, 135151, 1158, 96, 2639987085] = true := ok1373_1669C.down
private def ok1373_1693C : PLift (certOK3 1373 [1693, 2340, 14824, 129491, 1158, 96, 2677904229] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1693 : certOK3 1373 [1693, 2340, 14824, 129491, 1158, 96, 2677904229] = true := ok1373_1693C.down
private def ok1373_1697C : PLift (certOK3 1373 [1697, 2338, 14789, 128579, 1158, 96, 2684223753] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1697 : certOK3 1373 [1697, 2338, 14789, 128579, 1158, 96, 2684223753] = true := ok1373_1697C.down
private def ok1373_1699C : PLift (certOK3 1373 [1699, 2336, 14772, 128126, 1158, 96, 2687383515] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1699 : certOK3 1373 [1699, 2336, 14772, 128126, 1158, 96, 2687383515] = true := ok1373_1699C.down
private def ok1373_1709C : PLift (certOK3 1373 [1709, 2330, 14686, 125892, 1158, 96, 2703182325] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1709 : certOK3 1373 [1709, 2330, 14686, 125892, 1158, 96, 2703182325] = true := ok1373_1709C.down
private def ok1373_1721C : PLift (certOK3 1373 [1721, 2323, 14583, 123280, 1158, 96, 2722140897] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1721 : certOK3 1373 [1721, 2323, 14583, 123280, 1158, 96, 2722140897] = true := ok1373_1721C.down
private def ok1373_1723C : PLift (certOK3 1373 [1723, 2322, 14566, 122852, 1158, 96, 2725300659] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1723 : certOK3 1373 [1723, 2322, 14566, 122852, 1158, 96, 2725300659] = true := ok1373_1723C.down
private def ok1373_1733C : PLift (certOK3 1373 [1733, 2316, 14482, 120740, 1158, 96, 2741099469] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1733 : certOK3 1373 [1733, 2316, 14482, 120740, 1158, 96, 2741099469] = true := ok1373_1733C.down
private def ok1373_1741C : PLift (certOK3 1373 [1741, 2311, 14416, 119085, 1158, 96, 2753738517] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1741 : certOK3 1373 [1741, 2311, 14416, 119085, 1158, 96, 2753738517] = true := ok1373_1741C.down
private def ok1373_1747C : PLift (certOK3 1373 [1747, 2307, 14366, 117864, 1158, 96, 2763217803] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1747 : certOK3 1373 [1747, 2307, 14366, 117864, 1158, 96, 2763217803] = true := ok1373_1747C.down
private def ok1373_1753C : PLift (certOK3 1373 [1753, 2304, 14317, 116659, 1158, 96, 2772697089] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1753 : certOK3 1373 [1753, 2304, 14317, 116659, 1158, 96, 2772697089] = true := ok1373_1753C.down
private def ok1373_1759C : PLift (certOK3 1373 [1759, 2300, 14268, 115471, 1158, 96, 2782176375] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1759 : certOK3 1373 [1759, 2300, 14268, 115471, 1158, 96, 2782176375] = true := ok1373_1759C.down
private def ok1373_1777C : PLift (certOK3 1373 [1777, 2290, 14124, 112001, 1158, 96, 2810614233] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1777 : certOK3 1373 [1777, 2290, 14124, 112001, 1158, 96, 2810614233] = true := ok1373_1777C.down
private def ok1373_1783C : PLift (certOK3 1373 [1783, 2287, 14076, 110875, 1158, 96, 2820093519] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1783 : certOK3 1373 [1783, 2287, 14076, 110875, 1158, 96, 2820093519] = true := ok1373_1783C.down
private def ok1373_1787C : PLift (certOK3 1373 [1787, 2285, 14045, 110133, 1158, 96, 2826413043] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1787 : certOK3 1373 [1787, 2285, 14045, 110133, 1158, 96, 2826413043] = true := ok1373_1787C.down
private def ok1373_1789C : PLift (certOK3 1373 [1789, 2284, 14029, 109765, 1158, 96, 2829572805] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1789 : certOK3 1373 [1789, 2284, 14029, 109765, 1158, 96, 2829572805] = true := ok1373_1789C.down
private def ok1373_1801C : PLift (certOK3 1373 [1801, 2277, 13936, 107588, 1158, 96, 2848531377] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1801 : certOK3 1373 [1801, 2277, 13936, 107588, 1158, 96, 2848531377] = true := ok1373_1801C.down
private def ok1373_1811C : PLift (certOK3 1373 [1811, 2272, 13859, 105817, 1158, 96, 2864330187] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1811 : certOK3 1373 [1811, 2272, 13859, 105817, 1158, 96, 2864330187] = true := ok1373_1811C.down
private def ok1373_1823C : PLift (certOK3 1373 [1823, 2266, 13768, 103744, 1158, 96, 2883288759] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1823 : certOK3 1373 [1823, 2266, 13768, 103744, 1158, 96, 2883288759] = true := ok1373_1823C.down
private def ok1373_1831C : PLift (certOK3 1373 [1831, 2262, 13708, 102391, 1158, 96, 2895927807] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1831 : certOK3 1373 [1831, 2262, 13708, 102391, 1158, 96, 2895927807] = true := ok1373_1831C.down
private def ok1373_1847C : PLift (certOK3 1373 [1847, 2254, 13589, 99756, 1158, 96, 2921205903] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1847 : certOK3 1373 [1847, 2254, 13589, 99756, 1158, 96, 2921205903] = true := ok1373_1847C.down
private def ok1373_1861C : PLift (certOK3 1373 [1861, 2247, 13487, 97524, 1158, 96, 2943324237] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1861 : certOK3 1373 [1861, 2247, 13487, 97524, 1158, 96, 2943324237] = true := ok1373_1861C.down
private def ok1373_1867C : PLift (certOK3 1373 [1867, 2244, 13444, 96588, 1158, 96, 2952803523] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1867 : certOK3 1373 [1867, 2244, 13444, 96588, 1158, 96, 2952803523] = true := ok1373_1867C.down
private def ok1373_1871C : PLift (certOK3 1373 [1871, 2242, 13415, 95970, 1158, 96, 2959123047] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1871 : certOK3 1373 [1871, 2242, 13415, 95970, 1158, 96, 2959123047] = true := ok1373_1871C.down
private def ok1373_1873C : PLift (certOK3 1373 [1873, 2241, 13400, 95664, 1158, 96, 2962282809] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1873 : certOK3 1373 [1873, 2241, 13400, 95664, 1158, 96, 2962282809] = true := ok1373_1873C.down
private def ok1373_1877C : PLift (certOK3 1373 [1877, 2239, 13372, 95054, 1158, 96, 2968602333] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1877 : certOK3 1373 [1877, 2239, 13372, 95054, 1158, 96, 2968602333] = true := ok1373_1877C.down
private def ok1373_1879C : PLift (certOK3 1373 [1879, 2238, 13358, 94751, 1158, 96, 2971762095] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1879 : certOK3 1373 [1879, 2238, 13358, 94751, 1158, 96, 2971762095] = true := ok1373_1879C.down
private def ok1373_1889C : PLift (certOK3 1373 [1889, 2233, 13287, 93256, 1158, 96, 2987560905] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1889 : certOK3 1373 [1889, 2233, 13287, 93256, 1158, 96, 2987560905] = true := ok1373_1889C.down
private def ok1373_1901C : PLift (certOK3 1373 [1901, 2228, 13203, 91503, 1158, 96, 3006519477] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1901 : certOK3 1373 [1901, 2228, 13203, 91503, 1158, 96, 3006519477] = true := ok1373_1901C.down
private def ok1373_1907C : PLift (certOK3 1373 [1907, 2225, 13162, 90643, 1158, 96, 3015998763] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1907 : certOK3 1373 [1907, 2225, 13162, 90643, 1158, 96, 3015998763] = true := ok1373_1907C.down
private def ok1373_1913C : PLift (certOK3 1373 [1913, 2222, 13120, 89793, 1158, 96, 3025478049] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1913 : certOK3 1373 [1913, 2222, 13120, 89793, 1158, 96, 3025478049] = true := ok1373_1913C.down
private def ok1373_1931C : PLift (certOK3 1373 [1931, 2214, 12998, 87308, 1158, 96, 3053915907] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1931 : certOK3 1373 [1931, 2214, 12998, 87308, 1158, 96, 3053915907] = true := ok1373_1931C.down
private def ok1373_1933C : PLift (certOK3 1373 [1933, 2213, 12985, 87038, 1158, 96, 3057075669] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1933 : certOK3 1373 [1933, 2213, 12985, 87038, 1158, 96, 3057075669] = true := ok1373_1933C.down
private def ok1373_1949C : PLift (certOK3 1373 [1949, 2207, 12878, 84914, 1158, 96, 3082353765] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1949 : certOK3 1373 [1949, 2207, 12878, 84914, 1158, 96, 3082353765] = true := ok1373_1949C.down
private def ok1373_1951C : PLift (certOK3 1373 [1951, 2206, 12865, 84653, 1158, 96, 3085513527] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1951 : certOK3 1373 [1951, 2206, 12865, 84653, 1158, 96, 3085513527] = true := ok1373_1951C.down
private def ok1373_1973C : PLift (certOK3 1373 [1973, 2196, 12722, 81856, 1158, 96, 3120270909] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1973 : certOK3 1373 [1973, 2196, 12722, 81856, 1158, 96, 3120270909] = true := ok1373_1973C.down
private def ok1373_1979C : PLift (certOK3 1373 [1979, 2194, 12683, 81114, 1158, 96, 3129750195] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1979 : certOK3 1373 [1979, 2194, 12683, 81114, 1158, 96, 3129750195] = true := ok1373_1979C.down
private def ok1373_1987C : PLift (certOK3 1373 [1987, 2191, 12632, 80139, 1158, 96, 3142389243] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1987 : certOK3 1373 [1987, 2191, 12632, 80139, 1158, 96, 3142389243] = true := ok1373_1987C.down
private def ok1373_1993C : PLift (certOK3 1373 [1993, 2188, 12594, 79419, 1158, 96, 3151868529] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1993 : certOK3 1373 [1993, 2188, 12594, 79419, 1158, 96, 3151868529] = true := ok1373_1993C.down
private def ok1373_1997C : PLift (certOK3 1373 [1997, 2187, 12569, 78943, 1158, 96, 3158188053] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1997 : certOK3 1373 [1997, 2187, 12569, 78943, 1158, 96, 3158188053] = true := ok1373_1997C.down
private def ok1373_1999C : PLift (certOK3 1373 [1999, 2186, 12556, 78706, 1158, 96, 3161347815] = true) := ⟨by decide +kernel⟩
private lemma ok1373_1999 : certOK3 1373 [1999, 2186, 12556, 78706, 1158, 96, 3161347815] = true := ok1373_1999C.down
private def ok1373_2003C : PLift (certOK3 1373 [2003, 2184, 12531, 78236, 1158, 96, 3167667339] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2003 : certOK3 1373 [2003, 2184, 12531, 78236, 1158, 96, 3167667339] = true := ok1373_2003C.down
private def ok1373_2011C : PLift (certOK3 1373 [2011, 2181, 12481, 77307, 1158, 96, 3180306387] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2011 : certOK3 1373 [2011, 2181, 12481, 77307, 1158, 96, 3180306387] = true := ok1373_2011C.down
private def ok1373_2017C : PLift (certOK3 1373 [2017, 2179, 12444, 76620, 1158, 96, 3189785673] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2017 : certOK3 1373 [2017, 2179, 12444, 76620, 1158, 96, 3189785673] = true := ok1373_2017C.down
private def ok1373_2027C : PLift (certOK3 1373 [2027, 2175, 12383, 75493, 1158, 96, 3205584483] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2027 : certOK3 1373 [2027, 2175, 12383, 75493, 1158, 96, 3205584483] = true := ok1373_2027C.down
private def ok1373_2029C : PLift (certOK3 1373 [2029, 2174, 12371, 75270, 1158, 96, 3208744245] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2029 : certOK3 1373 [2029, 2174, 12371, 75270, 1158, 96, 3208744245] = true := ok1373_2029C.down
private def ok1373_2039C : PLift (certOK3 1373 [2039, 2170, 12310, 74169, 1158, 96, 3224543055] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2039 : certOK3 1373 [2039, 2170, 12310, 74169, 1158, 96, 3224543055] = true := ok1373_2039C.down
private def ok1373_2053C : PLift (certOK3 1373 [2053, 2165, 12226, 72663, 1158, 96, 3246661389] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2053 : certOK3 1373 [2053, 2165, 12226, 72663, 1158, 96, 3246661389] = true := ok1373_2053C.down
private def ok1373_2063C : PLift (certOK3 1373 [2063, 2161, 12167, 71613, 1158, 96, 3262460199] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2063 : certOK3 1373 [2063, 2161, 12167, 71613, 1158, 96, 3262460199] = true := ok1373_2063C.down
private def ok1373_2069C : PLift (certOK3 1373 [2069, 2159, 12132, 70992, 1158, 96, 3271939485] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2069 : certOK3 1373 [2069, 2159, 12132, 70992, 1158, 96, 3271939485] = true := ok1373_2069C.down
private def ok1373_2081C : PLift (certOK3 1373 [2081, 2155, 12062, 69772, 1158, 96, 3290898057] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2081 : certOK3 1373 [2081, 2155, 12062, 69772, 1158, 96, 3290898057] = true := ok1373_2081C.down
private def ok1373_2083C : PLift (certOK3 1373 [2083, 2154, 12050, 69572, 1158, 96, 3294057819] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2083 : certOK3 1373 [2083, 2154, 12050, 69572, 1158, 96, 3294057819] = true := ok1373_2083C.down
private def ok1373_2087C : PLift (certOK3 1373 [2087, 2153, 12027, 69173, 1158, 96, 3300377343] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2087 : certOK3 1373 [2087, 2153, 12027, 69173, 1158, 96, 3300377343] = true := ok1373_2087C.down
private def ok1373_2089C : PLift (certOK3 1373 [2089, 2152, 12016, 68975, 1158, 96, 3303537105] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2089 : certOK3 1373 [2089, 2152, 12016, 68975, 1158, 96, 3303537105] = true := ok1373_2089C.down
private def ok1373_2099C : PLift (certOK3 1373 [2099, 2149, 11958, 67994, 1158, 96, 3319335915] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2099 : certOK3 1373 [2099, 2149, 11958, 67994, 1158, 96, 3319335915] = true := ok1373_2099C.down
private def ok1373_2111C : PLift (certOK3 1373 [2111, 2144, 11890, 66842, 1158, 96, 3338294487] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2111 : certOK3 1373 [2111, 2144, 11890, 66842, 1158, 96, 3338294487] = true := ok1373_2111C.down
private def ok1373_2113C : PLift (certOK3 1373 [2113, 2144, 11879, 66653, 1158, 96, 3341454249] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2113 : certOK3 1373 [2113, 2144, 11879, 66653, 1158, 96, 3341454249] = true := ok1373_2113C.down
private def ok1373_2129C : PLift (certOK3 1373 [2129, 2138, 11790, 65163, 1158, 96, 3366732345] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2129 : certOK3 1373 [2129, 2138, 11790, 65163, 1158, 96, 3366732345] = true := ok1373_2129C.down
private def ok1373_2131C : PLift (certOK3 1373 [2131, 2138, 11779, 64980, 1158, 96, 3369892107] = true) := ⟨by decide +kernel⟩
private lemma ok1373_2131 : certOK3 1373 [2131, 2138, 11779, 64980, 1158, 96, 3369892107] = true := ok1373_2131C.down

private def window1373C : PLift (windowOK4 1373 1375 2135 [1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131] = true) := ⟨by decide +kernel⟩

private lemma chain1373 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1373,1,false)] (1373 + 2) 4 (10^21) := by
  refine linkG4 window1373C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1373_1381, boxG3 ok1373_1399, boxG3 ok1373_1409, boxG3 ok1373_1423, boxG3 ok1373_1427, boxG3 ok1373_1429, boxG3 ok1373_1433, boxG3 ok1373_1439, boxG3 ok1373_1447, boxG3 ok1373_1451, boxG3 ok1373_1453, boxG3 ok1373_1459, boxG3 ok1373_1471, boxG3 ok1373_1481, boxG3 ok1373_1483, boxG3 ok1373_1487, boxG3 ok1373_1489, boxG3 ok1373_1493, boxG3 ok1373_1499, boxG3 ok1373_1511, boxG3 ok1373_1523, boxG3 ok1373_1531, boxG3 ok1373_1543, boxG3 ok1373_1549, boxG3 ok1373_1553, boxG3 ok1373_1559, boxG3 ok1373_1567, boxG3 ok1373_1571, boxG3 ok1373_1579, boxG3 ok1373_1583, boxG3 ok1373_1597, boxG3 ok1373_1601, boxG3 ok1373_1607, boxG3 ok1373_1609, boxG3 ok1373_1613, boxG3 ok1373_1619, boxG3 ok1373_1621, boxG3 ok1373_1627, boxG3 ok1373_1637, boxG3 ok1373_1657, boxG3 ok1373_1663, boxG3 ok1373_1667, boxG3 ok1373_1669, boxG3 ok1373_1693, boxG3 ok1373_1697, boxG3 ok1373_1699, boxG3 ok1373_1709, boxG3 ok1373_1721, boxG3 ok1373_1723, boxG3 ok1373_1733, boxG3 ok1373_1741, boxG3 ok1373_1747, boxG3 ok1373_1753, boxG3 ok1373_1759, boxG3 ok1373_1777, boxG3 ok1373_1783, boxG3 ok1373_1787, boxG3 ok1373_1789, boxG3 ok1373_1801, boxG3 ok1373_1811, boxG3 ok1373_1823, boxG3 ok1373_1831, boxG3 ok1373_1847, boxG3 ok1373_1861, boxG3 ok1373_1867, boxG3 ok1373_1871, boxG3 ok1373_1873, boxG3 ok1373_1877, boxG3 ok1373_1879, boxG3 ok1373_1889, boxG3 ok1373_1901, boxG3 ok1373_1907, boxG3 ok1373_1913, boxG3 ok1373_1931, boxG3 ok1373_1933, boxG3 ok1373_1949, boxG3 ok1373_1951, boxG3 ok1373_1973, boxG3 ok1373_1979, boxG3 ok1373_1987, boxG3 ok1373_1993, boxG3 ok1373_1997, boxG3 ok1373_1999, boxG3 ok1373_2003, boxG3 ok1373_2011, boxG3 ok1373_2017, boxG3 ok1373_2027, boxG3 ok1373_2029, boxG3 ok1373_2039, boxG3 ok1373_2053, boxG3 ok1373_2063, boxG3 ok1373_2069, boxG3 ok1373_2081, boxG3 ok1373_2083, boxG3 ok1373_2087, boxG3 ok1373_2089, boxG3 ok1373_2099, boxG3 ok1373_2111, boxG3 ok1373_2113, boxG3 ok1373_2129, boxG3 ok1373_2131]


private def band_okC : PLift (bandOK 1367 1381 [1367, 1373] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1367, 1373], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [chain1367, chain1373]

end Erdos470Band1367

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := Erdos470Band1367.bandG5 Erdos470Band1367.band_okC.down Erdos470Band1367.chains
