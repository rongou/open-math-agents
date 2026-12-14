import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4:
-- hypothesis H4 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1381, 1409).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1381 ≤ A < 1409 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n not covered directly are listed as exceptions
and each is covered by adding the prime p2 (or p3) to a subset. All box data is checked by kernel
computation; the divisor lists are generated and validated inside it.
-/

namespace Erdos470Band1381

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

private def ok1381_1399C : PLift (certOK3 1381 [1399, 2582, 17885, 227988, 3938, 328, 2226297255, 3930] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1399 : certOK3 1381 [1399, 2582, 17885, 227988, 3938, 328, 2226297255, 3930] = true := ok1381_1399C.down
private def ok1381_1409C : PLift (certOK3 1381 [1409, 2571, 17758, 223175, 3948, 329, 2242187985, 3942] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1409 : certOK3 1381 [1409, 2571, 17758, 223175, 3948, 329, 2242187985, 3942] = true := ok1381_1409C.down
private def ok1381_1423C : PLift (certOK3 1381 [1423, 2556, 17584, 216661, 3962, 330, 2264435007, 3954] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1423 : certOK3 1381 [1423, 2556, 17584, 216661, 3962, 330, 2264435007, 3954] = true := ok1381_1423C.down
private def ok1381_1427C : PLift (certOK3 1381 [1427, 2551, 17535, 214847, 3966, 330, 2270791299] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1427 : certOK3 1381 [1427, 2551, 17535, 214847, 3966, 330, 2270791299] = true := ok1381_1427C.down
private def ok1381_1429C : PLift (certOK3 1381 [1429, 2549, 17510, 213948, 3968, 331, 2273969445] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1429 : certOK3 1381 [1429, 2549, 17510, 213948, 3968, 331, 2273969445] = true := ok1381_1429C.down
private def ok1381_1433C : PLift (certOK3 1381 [1433, 2545, 17461, 212163, 3972, 331, 2280325737, 3966] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1433 : certOK3 1381 [1433, 2545, 17461, 212163, 3972, 331, 2280325737, 3966] = true := ok1381_1433C.down
private def ok1381_1439C : PLift (certOK3 1381 [1439, 2539, 17389, 209524, 3978, 331, 2289860175] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1439 : certOK3 1381 [1439, 2539, 17389, 209524, 3978, 331, 2289860175] = true := ok1381_1439C.down
private def ok1381_1447C : PLift (certOK3 1381 [1447, 2530, 17292, 206073, 3986, 332, 2302572759, 3978] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1447 : certOK3 1381 [1447, 2530, 17292, 206073, 3986, 332, 2302572759, 3978] = true := ok1381_1447C.down
private def ok1381_1451C : PLift (certOK3 1381 [1451, 2526, 17245, 204376, 3990, 332, 2308929051] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1451 : certOK3 1381 [1451, 2526, 17245, 204376, 3990, 332, 2308929051] = true := ok1381_1451C.down
private def ok1381_1453C : PLift (certOK3 1381 [1453, 2524, 17221, 203534, 3992, 333, 2312107197] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1453 : certOK3 1381 [1453, 2524, 17221, 203534, 3992, 333, 2312107197] = true := ok1381_1453C.down
private def ok1381_1459C : PLift (certOK3 1381 [1459, 2518, 17150, 201037, 3998, 333, 2321641635, 3990] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1459 : certOK3 1381 [1459, 2518, 17150, 201037, 3998, 333, 2321641635, 3990] = true := ok1381_1459C.down
private def ok1381_1471C : PLift (certOK3 1381 [1471, 2507, 17011, 196163, 4010, 334, 2340710511, 4002] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1471 : certOK3 1381 [1471, 2507, 17011, 196163, 4010, 334, 2340710511, 4002] = true := ok1381_1471C.down
private def ok1381_1481C : PLift (certOK3 1381 [1481, 2497, 16896, 192222, 4020, 335, 2356601241, 4014] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1481 : certOK3 1381 [1481, 2497, 16896, 192222, 4020, 335, 2356601241, 4014] = true := ok1381_1481C.down
private def ok1381_1483C : PLift (certOK3 1381 [1483, 2495, 16873, 191446, 4022, 335, 2359779387, 4014] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1483 : certOK3 1381 [1483, 2495, 16873, 191446, 4022, 335, 2359779387, 4014] = true := ok1381_1483C.down
private def ok1381_1487C : PLift (certOK3 1381 [1487, 2491, 16828, 189908, 4026, 335, 2366135679] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1487 : certOK3 1381 [1487, 2491, 16828, 189908, 4026, 335, 2366135679] = true := ok1381_1487C.down
private def ok1381_1489C : PLift (certOK3 1381 [1489, 2489, 16805, 189144, 4028, 336, 2369313825] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1489 : certOK3 1381 [1489, 2489, 16805, 189144, 4028, 336, 2369313825] = true := ok1381_1489C.down
private def ok1381_1493C : PLift (certOK3 1381 [1493, 2486, 16760, 187630, 4032, 336, 2375670117, 4026] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1493 : certOK3 1381 [1493, 2486, 16760, 187630, 4032, 336, 2375670117, 4026] = true := ok1381_1493C.down
private def ok1381_1499C : PLift (certOK3 1381 [1499, 2480, 16693, 185389, 4038, 336, 2385204555] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1499 : certOK3 1381 [1499, 2480, 16693, 185389, 4038, 336, 2385204555] = true := ok1381_1499C.down
private def ok1381_1511C : PLift (certOK3 1381 [1511, 2469, 16561, 181013, 4050, 337, 2404273431] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1511 : certOK3 1381 [1511, 2469, 16561, 181013, 4050, 337, 2404273431] = true := ok1381_1511C.down
private def ok1381_1523C : PLift (certOK3 1381 [1523, 2459, 16430, 176773, 4062, 338, 2423342307] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1523 : certOK3 1381 [1523, 2459, 16430, 176773, 4062, 338, 2423342307] = true := ok1381_1523C.down
private def ok1381_1531C : PLift (certOK3 1381 [1531, 2452, 16344, 174020, 4070, 339, 2436054891, 4062] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1531 : certOK3 1381 [1531, 2452, 16344, 174020, 4070, 339, 2436054891, 4062] = true := ok1381_1531C.down
private def ok1381_1543C : PLift (certOK3 1381 [1543, 2442, 16217, 169997, 4082, 340, 2455123767, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1543 : certOK3 1381 [1543, 2442, 16217, 169997, 4082, 340, 2455123767, 4074] = true := ok1381_1543C.down
private def ok1381_1549C : PLift (certOK3 1381 [1549, 2437, 16155, 168032, 4088, 341, 2464658205] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1549 : certOK3 1381 [1549, 2437, 16155, 168032, 4088, 341, 2464658205] = true := ok1381_1549C.down
private def ok1381_1553C : PLift (certOK3 1381 [1553, 2434, 16113, 166738, 4092, 341, 2471014497, 4086] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1553 : certOK3 1381 [1553, 2434, 16113, 166738, 4092, 341, 2471014497, 4086] = true := ok1381_1553C.down
private def ok1381_1559C : PLift (certOK3 1381 [1559, 2429, 16051, 164823, 4098, 341, 2480548935] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1559 : certOK3 1381 [1559, 2429, 16051, 164823, 4098, 341, 2480548935] = true := ok1381_1559C.down
private def ok1381_1567C : PLift (certOK3 1381 [1567, 2422, 15969, 162315, 4106, 342, 2493261519, 4098] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1567 : certOK3 1381 [1567, 2422, 15969, 162315, 4106, 342, 2493261519, 4098] = true := ok1381_1567C.down
private def ok1381_1571C : PLift (certOK3 1381 [1571, 2419, 15928, 161079, 4110, 342, 2499617811] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1571 : certOK3 1381 [1571, 2419, 15928, 161079, 4110, 342, 2499617811] = true := ok1381_1571C.down
private def ok1381_1579C : PLift (certOK3 1381 [1579, 2413, 15848, 158647, 4118, 343, 2512330395, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1579 : certOK3 1381 [1579, 2413, 15848, 158647, 4118, 343, 2512330395, 4110] = true := ok1381_1579C.down
private def ok1381_1583C : PLift (certOK3 1381 [1583, 2410, 15808, 157449, 4122, 343, 2518686687] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1583 : certOK3 1381 [1583, 2410, 15808, 157449, 4122, 343, 2518686687] = true := ok1381_1583C.down
private def ok1381_1597C : PLift (certOK3 1381 [1597, 2399, 15669, 153349, 4136, 345, 2540933709] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1597 : certOK3 1381 [1597, 2399, 15669, 153349, 4136, 345, 2540933709] = true := ok1381_1597C.down
private def ok1381_1601C : PLift (certOK3 1381 [1601, 2396, 15630, 152204, 4140, 345, 2547290001, 4134] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1601 : certOK3 1381 [1601, 2396, 15630, 152204, 4140, 345, 2547290001, 4134] = true := ok1381_1601C.down
private def ok1381_1607C : PLift (certOK3 1381 [1607, 2391, 15572, 150508, 4146, 345, 2556824439] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1607 : certOK3 1381 [1607, 2391, 15572, 150508, 4146, 345, 2556824439] = true := ok1381_1607C.down
private def ok1381_1609C : PLift (certOK3 1381 [1609, 2390, 15553, 149948, 4143, 345, 2560002585] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1609 : certOK3 1381 [1609, 2390, 15553, 149948, 4143, 345, 2560002585] = true := ok1381_1609C.down
private def ok1381_1613C : PLift (certOK3 1381 [1613, 2387, 15514, 148836, 4146, 345, 2566358877] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1613 : certOK3 1381 [1613, 2387, 15514, 148836, 4146, 345, 2566358877] = true := ok1381_1613C.down
private def ok1381_1619C : PLift (certOK3 1381 [1619, 2383, 15457, 147190, 1158, 96, 2575893315] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1619 : certOK3 1381 [1619, 2383, 15457, 147190, 1158, 96, 2575893315] = true := ok1381_1619C.down
private def ok1381_1621C : PLift (certOK3 1381 [1621, 2381, 15437, 146646, 1158, 96, 2579071461] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1621 : certOK3 1381 [1621, 2381, 15437, 146646, 1158, 96, 2579071461] = true := ok1381_1621C.down
private def ok1381_1627C : PLift (certOK3 1381 [1627, 2377, 15381, 145032, 1158, 96, 2588605899] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1627 : certOK3 1381 [1627, 2377, 15381, 145032, 1158, 96, 2588605899] = true := ok1381_1627C.down
private def ok1381_1637C : PLift (certOK3 1381 [1637, 2370, 15287, 142393, 1158, 96, 2604496629] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1637 : certOK3 1381 [1637, 2370, 15287, 142393, 1158, 96, 2604496629] = true := ok1381_1637C.down
private def ok1381_1657C : PLift (certOK3 1381 [1657, 2356, 15102, 137305, 1158, 96, 2636278089] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1657 : certOK3 1381 [1657, 2356, 15102, 137305, 1158, 96, 2636278089] = true := ok1381_1657C.down
private def ok1381_1663C : PLift (certOK3 1381 [1663, 2352, 15048, 135826, 1158, 96, 2645812527] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1663 : certOK3 1381 [1663, 2352, 15048, 135826, 1158, 96, 2645812527] = true := ok1381_1663C.down
private def ok1381_1667C : PLift (certOK3 1381 [1667, 2349, 15012, 134852, 1158, 96, 2652168819] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1667 : certOK3 1381 [1667, 2349, 15012, 134852, 1158, 96, 2652168819] = true := ok1381_1667C.down
private def ok1381_1669C : PLift (certOK3 1381 [1669, 2348, 14994, 134368, 1158, 96, 2655346965] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1669 : certOK3 1381 [1669, 2348, 14994, 134368, 1158, 96, 2655346965] = true := ok1381_1669C.down
private def ok1381_1693C : PLift (certOK3 1381 [1693, 2333, 14781, 128741, 1158, 96, 2693484717] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1693 : certOK3 1381 [1693, 2333, 14781, 128741, 1158, 96, 2693484717] = true := ok1381_1693C.down
private def ok1381_1697C : PLift (certOK3 1381 [1697, 2330, 14747, 127834, 1158, 96, 2699841009] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1697 : certOK3 1381 [1697, 2330, 14747, 127834, 1158, 96, 2699841009] = true := ok1381_1697C.down
private def ok1381_1699C : PLift (certOK3 1381 [1699, 2329, 14729, 127384, 1158, 96, 2703019155] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1699 : certOK3 1381 [1699, 2329, 14729, 127384, 1158, 96, 2703019155] = true := ok1381_1699C.down
private def ok1381_1709C : PLift (certOK3 1381 [1709, 2323, 14643, 125163, 1158, 96, 2718909885] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1709 : certOK3 1381 [1709, 2323, 14643, 125163, 1158, 96, 2718909885] = true := ok1381_1709C.down
private def ok1381_1721C : PLift (certOK3 1381 [1721, 2315, 14541, 122566, 1158, 96, 2737978761] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1721 : certOK3 1381 [1721, 2315, 14541, 122566, 1158, 96, 2737978761] = true := ok1381_1721C.down
private def ok1381_1723C : PLift (certOK3 1381 [1723, 2314, 14524, 122140, 1158, 96, 2741156907] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1723 : certOK3 1381 [1723, 2314, 14524, 122140, 1158, 96, 2741156907] = true := ok1381_1723C.down
private def ok1381_1733C : PLift (certOK3 1381 [1733, 2308, 14440, 120041, 1158, 96, 2757047637] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1733 : certOK3 1381 [1733, 2308, 14440, 120041, 1158, 96, 2757047637] = true := ok1381_1733C.down
private def ok1381_1741C : PLift (certOK3 1381 [1741, 2303, 14374, 118395, 1158, 96, 2769760221] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1741 : certOK3 1381 [1741, 2303, 14374, 118395, 1158, 96, 2769760221] = true := ok1381_1741C.down
private def ok1381_1747C : PLift (certOK3 1381 [1747, 2300, 14325, 117181, 1158, 96, 2779294659] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1747 : certOK3 1381 [1747, 2300, 14325, 117181, 1158, 96, 2779294659] = true := ok1381_1747C.down
private def ok1381_1753C : PLift (certOK3 1381 [1753, 2296, 14276, 115983, 1158, 96, 2788829097] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1753 : certOK3 1381 [1753, 2296, 14276, 115983, 1158, 96, 2788829097] = true := ok1381_1753C.down
private def ok1381_1759C : PLift (certOK3 1381 [1759, 2293, 14227, 114802, 1158, 96, 2798363535] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1759 : certOK3 1381 [1759, 2293, 14227, 114802, 1158, 96, 2798363535] = true := ok1381_1759C.down
private def ok1381_1777C : PLift (certOK3 1381 [1777, 2283, 14083, 111352, 1158, 96, 2826966849] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1777 : certOK3 1381 [1777, 2283, 14083, 111352, 1158, 96, 2826966849] = true := ok1381_1777C.down
private def ok1381_1783C : PLift (certOK3 1381 [1783, 2280, 14036, 110233, 1158, 96, 2836501287] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1783 : certOK3 1381 [1783, 2280, 14036, 110233, 1158, 96, 2836501287] = true := ok1381_1783C.down
private def ok1381_1787C : PLift (certOK3 1381 [1787, 2278, 14004, 109495, 1158, 96, 2842857579] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1787 : certOK3 1381 [1787, 2278, 14004, 109495, 1158, 96, 2842857579] = true := ok1381_1787C.down
private def ok1381_1789C : PLift (certOK3 1381 [1789, 2276, 13989, 109129, 1158, 96, 2846035725] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1789 : certOK3 1381 [1789, 2276, 13989, 109129, 1158, 96, 2846035725] = true := ok1381_1789C.down
private def ok1381_1801C : PLift (certOK3 1381 [1801, 2270, 13895, 106965, 1158, 96, 2865104601] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1801 : certOK3 1381 [1801, 2270, 13895, 106965, 1158, 96, 2865104601] = true := ok1381_1801C.down
private def ok1381_1811C : PLift (certOK3 1381 [1811, 2265, 13819, 105204, 1158, 96, 2880995331] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1811 : certOK3 1381 [1811, 2265, 13819, 105204, 1158, 96, 2880995331] = true := ok1381_1811C.down
private def ok1381_1823C : PLift (certOK3 1381 [1823, 2259, 13728, 103143, 1158, 96, 2900064207] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1823 : certOK3 1381 [1823, 2259, 13728, 103143, 1158, 96, 2900064207] = true := ok1381_1823C.down
private def ok1381_1831C : PLift (certOK3 1381 [1831, 2254, 13668, 101798, 1158, 96, 2912776791] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1831 : certOK3 1381 [1831, 2254, 13668, 101798, 1158, 96, 2912776791] = true := ok1381_1831C.down
private def ok1381_1847C : PLift (certOK3 1381 [1847, 2246, 13550, 99178, 1158, 96, 2938201959] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1847 : certOK3 1381 [1847, 2246, 13550, 99178, 1158, 96, 2938201959] = true := ok1381_1847C.down
private def ok1381_1861C : PLift (certOK3 1381 [1861, 2240, 13448, 96959, 1158, 96, 2960448981] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1861 : certOK3 1381 [1861, 2240, 13448, 96959, 1158, 96, 2960448981] = true := ok1381_1861C.down
private def ok1381_1867C : PLift (certOK3 1381 [1867, 2237, 13405, 96028, 1158, 96, 2969983419] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1867 : certOK3 1381 [1867, 2237, 13405, 96028, 1158, 96, 2969983419] = true := ok1381_1867C.down
private def ok1381_1871C : PLift (certOK3 1381 [1871, 2235, 13376, 95414, 1158, 96, 2976339711] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1871 : certOK3 1381 [1871, 2235, 13376, 95414, 1158, 96, 2976339711] = true := ok1381_1871C.down
private def ok1381_1873C : PLift (certOK3 1381 [1873, 2234, 13362, 95109, 1158, 96, 2979517857] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1873 : certOK3 1381 [1873, 2234, 13362, 95109, 1158, 96, 2979517857] = true := ok1381_1873C.down
private def ok1381_1877C : PLift (certOK3 1381 [1877, 2232, 13333, 94503, 1158, 96, 2985874149] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1877 : certOK3 1381 [1877, 2232, 13333, 94503, 1158, 96, 2985874149] = true := ok1381_1877C.down
private def ok1381_1879C : PLift (certOK3 1381 [1879, 2231, 13319, 94202, 1158, 96, 2989052295] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1879 : certOK3 1381 [1879, 2231, 13319, 94202, 1158, 96, 2989052295] = true := ok1381_1879C.down
private def ok1381_1889C : PLift (certOK3 1381 [1889, 2226, 13249, 92716, 1158, 96, 3004943025] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1889 : certOK3 1381 [1889, 2226, 13249, 92716, 1158, 96, 3004943025] = true := ok1381_1889C.down
private def ok1381_1901C : PLift (certOK3 1381 [1901, 2221, 13165, 90973, 1158, 96, 3024011901] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1901 : certOK3 1381 [1901, 2221, 13165, 90973, 1158, 96, 3024011901] = true := ok1381_1901C.down
private def ok1381_1907C : PLift (certOK3 1381 [1907, 2218, 13124, 90118, 1158, 96, 3033546339] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1907 : certOK3 1381 [1907, 2218, 13124, 90118, 1158, 96, 3033546339] = true := ok1381_1907C.down
private def ok1381_1913C : PLift (certOK3 1381 [1913, 2215, 13082, 89273, 1158, 96, 3043080777] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1913 : certOK3 1381 [1913, 2215, 13082, 89273, 1158, 96, 3043080777] = true := ok1381_1913C.down
private def ok1381_1931C : PLift (certOK3 1381 [1931, 2207, 12961, 86802, 1158, 96, 3071684091] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1931 : certOK3 1381 [1931, 2207, 12961, 86802, 1158, 96, 3071684091] = true := ok1381_1931C.down
private def ok1381_1933C : PLift (certOK3 1381 [1933, 2207, 12947, 86534, 1158, 96, 3074862237] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1933 : certOK3 1381 [1933, 2207, 12947, 86534, 1158, 96, 3074862237] = true := ok1381_1933C.down
private def ok1381_1949C : PLift (certOK3 1381 [1949, 2200, 12841, 84422, 1158, 96, 3100287405] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1949 : certOK3 1381 [1949, 2200, 12841, 84422, 1158, 96, 3100287405] = true := ok1381_1949C.down
private def ok1381_1951C : PLift (certOK3 1381 [1951, 2199, 12828, 84163, 1158, 96, 3103465551] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1951 : certOK3 1381 [1951, 2199, 12828, 84163, 1158, 96, 3103465551] = true := ok1381_1951C.down
private def ok1381_1973C : PLift (certOK3 1381 [1973, 2190, 12685, 81382, 1158, 96, 3138425157] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1973 : certOK3 1381 [1973, 2190, 12685, 81382, 1158, 96, 3138425157] = true := ok1381_1973C.down
private def ok1381_1979C : PLift (certOK3 1381 [1979, 2187, 12646, 80644, 1158, 96, 3147959595] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1979 : certOK3 1381 [1979, 2187, 12646, 80644, 1158, 96, 3147959595] = true := ok1381_1979C.down
private def ok1381_1987C : PLift (certOK3 1381 [1987, 2184, 12595, 79675, 1158, 96, 3160672179] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1987 : certOK3 1381 [1987, 2184, 12595, 79675, 1158, 96, 3160672179] = true := ok1381_1987C.down
private def ok1381_1993C : PLift (certOK3 1381 [1993, 2182, 12558, 78958, 1158, 96, 3170206617] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1993 : certOK3 1381 [1993, 2182, 12558, 78958, 1158, 96, 3170206617] = true := ok1381_1993C.down
private def ok1381_1997C : PLift (certOK3 1381 [1997, 2180, 12532, 78485, 1158, 96, 3176562909] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1997 : certOK3 1381 [1997, 2180, 12532, 78485, 1158, 96, 3176562909] = true := ok1381_1997C.down
private def ok1381_1999C : PLift (certOK3 1381 [1999, 2179, 12520, 78250, 1158, 96, 3179741055] = true) := ⟨by decide +kernel⟩
private lemma ok1381_1999 : certOK3 1381 [1999, 2179, 12520, 78250, 1158, 96, 3179741055] = true := ok1381_1999C.down
private def ok1381_2003C : PLift (certOK3 1381 [2003, 2178, 12495, 77783, 1158, 96, 3186097347] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2003 : certOK3 1381 [2003, 2178, 12495, 77783, 1158, 96, 3186097347] = true := ok1381_2003C.down
private def ok1381_2011C : PLift (certOK3 1381 [2011, 2174, 12445, 76859, 1158, 96, 3198809931] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2011 : certOK3 1381 [2011, 2174, 12445, 76859, 1158, 96, 3198809931] = true := ok1381_2011C.down
private def ok1381_2017C : PLift (certOK3 1381 [2017, 2172, 12408, 76176, 1158, 96, 3208344369] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2017 : certOK3 1381 [2017, 2172, 12408, 76176, 1158, 96, 3208344369] = true := ok1381_2017C.down
private def ok1381_2027C : PLift (certOK3 1381 [2027, 2168, 12347, 75055, 1158, 96, 3224235099] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2027 : certOK3 1381 [2027, 2168, 12347, 75055, 1158, 96, 3224235099] = true := ok1381_2027C.down
private def ok1381_2029C : PLift (certOK3 1381 [2029, 2168, 12335, 74834, 1158, 96, 3227413245] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2029 : certOK3 1381 [2029, 2168, 12335, 74834, 1158, 96, 3227413245] = true := ok1381_2029C.down
private def ok1381_2039C : PLift (certOK3 1381 [2039, 2164, 12274, 73739, 1158, 96, 3243303975] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2039 : certOK3 1381 [2039, 2164, 12274, 73739, 1158, 96, 3243303975] = true := ok1381_2039C.down
private def ok1381_2053C : PLift (certOK3 1381 [2053, 2159, 12191, 72242, 1158, 96, 3265550997] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2053 : certOK3 1381 [2053, 2159, 12191, 72242, 1158, 96, 3265550997] = true := ok1381_2053C.down
private def ok1381_2063C : PLift (certOK3 1381 [2063, 2155, 12132, 71198, 1158, 96, 3281441727] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2063 : certOK3 1381 [2063, 2155, 12132, 71198, 1158, 96, 3281441727] = true := ok1381_2063C.down
private def ok1381_2069C : PLift (certOK3 1381 [2069, 2153, 12097, 70581, 1158, 96, 3290976165] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2069 : certOK3 1381 [2069, 2153, 12097, 70581, 1158, 96, 3290976165] = true := ok1381_2069C.down
private def ok1381_2081C : PLift (certOK3 1381 [2081, 2148, 12027, 69368, 1158, 96, 3310045041] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2081 : certOK3 1381 [2081, 2148, 12027, 69368, 1158, 96, 3310045041] = true := ok1381_2081C.down
private def ok1381_2083C : PLift (certOK3 1381 [2083, 2148, 12015, 69169, 1158, 96, 3313223187] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2083 : certOK3 1381 [2083, 2148, 12015, 69169, 1158, 96, 3313223187] = true := ok1381_2083C.down
private def ok1381_2087C : PLift (certOK3 1381 [2087, 2146, 11992, 68772, 1158, 96, 3319579479] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2087 : certOK3 1381 [2087, 2146, 11992, 68772, 1158, 96, 3319579479] = true := ok1381_2087C.down
private def ok1381_2089C : PLift (certOK3 1381 [2089, 2146, 11981, 68575, 1158, 96, 3322757625] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2089 : certOK3 1381 [2089, 2146, 11981, 68575, 1158, 96, 3322757625] = true := ok1381_2089C.down
private def ok1381_2099C : PLift (certOK3 1381 [2099, 2142, 11924, 67600, 1158, 96, 3338648355] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2099 : certOK3 1381 [2099, 2142, 11924, 67600, 1158, 96, 3338648355] = true := ok1381_2099C.down
private def ok1381_2111C : PLift (certOK3 1381 [2111, 2138, 11856, 66455, 1158, 96, 3357717231] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2111 : certOK3 1381 [2111, 2138, 11856, 66455, 1158, 96, 3357717231] = true := ok1381_2111C.down
private def ok1381_2113C : PLift (certOK3 1381 [2113, 2137, 11845, 66267, 1158, 96, 3360895377] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2113 : certOK3 1381 [2113, 2137, 11845, 66267, 1158, 96, 3360895377] = true := ok1381_2113C.down
private def ok1381_2129C : PLift (certOK3 1381 [2129, 2132, 11756, 64785, 1158, 96, 3386320545] = true) := ⟨by decide +kernel⟩
private lemma ok1381_2129 : certOK3 1381 [2129, 2132, 11756, 64785, 1158, 96, 3386320545] = true := ok1381_2129C.down

private def window1381C : PLift (windowOK4 1381 1383 2130 [1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129] = true) := ⟨by decide +kernel⟩

private lemma chain1381 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1381,1,false)] (1381 + 2) 4 (10^21) := by
  refine linkG4 window1381C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1381_1399, boxG3 ok1381_1409, boxG3 ok1381_1423, boxG3 ok1381_1427, boxG3 ok1381_1429, boxG3 ok1381_1433, boxG3 ok1381_1439, boxG3 ok1381_1447, boxG3 ok1381_1451, boxG3 ok1381_1453, boxG3 ok1381_1459, boxG3 ok1381_1471, boxG3 ok1381_1481, boxG3 ok1381_1483, boxG3 ok1381_1487, boxG3 ok1381_1489, boxG3 ok1381_1493, boxG3 ok1381_1499, boxG3 ok1381_1511, boxG3 ok1381_1523, boxG3 ok1381_1531, boxG3 ok1381_1543, boxG3 ok1381_1549, boxG3 ok1381_1553, boxG3 ok1381_1559, boxG3 ok1381_1567, boxG3 ok1381_1571, boxG3 ok1381_1579, boxG3 ok1381_1583, boxG3 ok1381_1597, boxG3 ok1381_1601, boxG3 ok1381_1607, boxG3 ok1381_1609, boxG3 ok1381_1613, boxG3 ok1381_1619, boxG3 ok1381_1621, boxG3 ok1381_1627, boxG3 ok1381_1637, boxG3 ok1381_1657, boxG3 ok1381_1663, boxG3 ok1381_1667, boxG3 ok1381_1669, boxG3 ok1381_1693, boxG3 ok1381_1697, boxG3 ok1381_1699, boxG3 ok1381_1709, boxG3 ok1381_1721, boxG3 ok1381_1723, boxG3 ok1381_1733, boxG3 ok1381_1741, boxG3 ok1381_1747, boxG3 ok1381_1753, boxG3 ok1381_1759, boxG3 ok1381_1777, boxG3 ok1381_1783, boxG3 ok1381_1787, boxG3 ok1381_1789, boxG3 ok1381_1801, boxG3 ok1381_1811, boxG3 ok1381_1823, boxG3 ok1381_1831, boxG3 ok1381_1847, boxG3 ok1381_1861, boxG3 ok1381_1867, boxG3 ok1381_1871, boxG3 ok1381_1873, boxG3 ok1381_1877, boxG3 ok1381_1879, boxG3 ok1381_1889, boxG3 ok1381_1901, boxG3 ok1381_1907, boxG3 ok1381_1913, boxG3 ok1381_1931, boxG3 ok1381_1933, boxG3 ok1381_1949, boxG3 ok1381_1951, boxG3 ok1381_1973, boxG3 ok1381_1979, boxG3 ok1381_1987, boxG3 ok1381_1993, boxG3 ok1381_1997, boxG3 ok1381_1999, boxG3 ok1381_2003, boxG3 ok1381_2011, boxG3 ok1381_2017, boxG3 ok1381_2027, boxG3 ok1381_2029, boxG3 ok1381_2039, boxG3 ok1381_2053, boxG3 ok1381_2063, boxG3 ok1381_2069, boxG3 ok1381_2081, boxG3 ok1381_2083, boxG3 ok1381_2087, boxG3 ok1381_2089, boxG3 ok1381_2099, boxG3 ok1381_2111, boxG3 ok1381_2113, boxG3 ok1381_2129]

private def ok1399_1409C : PLift (certOK3 1399 [1409, 2551, 17644, 220303, 3966, 330, 2271370395] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1409 : certOK3 1399 [1409, 2551, 17644, 220303, 3966, 330, 2271370395] = true := ok1399_1409C.down
private def ok1399_1423C : PLift (certOK3 1399 [1423, 2535, 17470, 213874, 3980, 332, 2293906965] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1423 : certOK3 1399 [1423, 2535, 17470, 213874, 3980, 332, 2293906965] = true := ok1399_1423C.down
private def ok1399_1427C : PLift (certOK3 1399 [1427, 2531, 17421, 212083, 3984, 332, 2300345985, 3978] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1427 : certOK3 1399 [1427, 2531, 17421, 212083, 3984, 332, 2300345985, 3978] = true := ok1399_1427C.down
private def ok1399_1429C : PLift (certOK3 1399 [1429, 2529, 17397, 211195, 3986, 332, 2303565495, 3978] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1429 : certOK3 1399 [1429, 2529, 17397, 211195, 3986, 332, 2303565495, 3978] = true := ok1399_1429C.down
private def ok1399_1433C : PLift (certOK3 1399 [1433, 2525, 17349, 209434, 3990, 332, 2310004515] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1433 : certOK3 1399 [1433, 2525, 17349, 209434, 3990, 332, 2310004515] = true := ok1399_1433C.down
private def ok1399_1439C : PLift (certOK3 1399 [1439, 2519, 17276, 206828, 3996, 333, 2319663045, 3990] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1439 : certOK3 1399 [1439, 2519, 17276, 206828, 3996, 333, 2319663045, 3990] = true := ok1399_1439C.down
private def ok1399_1447C : PLift (certOK3 1399 [1447, 2511, 17181, 203422, 4004, 334, 2332541085] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1447 : certOK3 1399 [1447, 2511, 17181, 203422, 4004, 334, 2332541085] = true := ok1399_1447C.down
private def ok1399_1451C : PLift (certOK3 1399 [1451, 2507, 17134, 201746, 4008, 334, 2338980105, 4002] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1451 : certOK3 1399 [1451, 2507, 17134, 201746, 4008, 334, 2338980105, 4002] = true := ok1399_1451C.down
private def ok1399_1453C : PLift (certOK3 1399 [1453, 2505, 17110, 200915, 4010, 334, 2342199615, 4002] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1453 : certOK3 1399 [1453, 2505, 17110, 200915, 4010, 334, 2342199615, 4002] = true := ok1399_1453C.down
private def ok1399_1459C : PLift (certOK3 1399 [1459, 2499, 17040, 198450, 4016, 335, 2351858145] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1459 : certOK3 1399 [1459, 2499, 17040, 198450, 4016, 335, 2351858145] = true := ok1399_1459C.down
private def ok1399_1471C : PLift (certOK3 1399 [1471, 2487, 16901, 193640, 4028, 336, 2371175205] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1471 : certOK3 1399 [1471, 2487, 16901, 193640, 4028, 336, 2371175205] = true := ok1399_1471C.down
private def ok1399_1481C : PLift (certOK3 1399 [1481, 2478, 16787, 189749, 4038, 336, 2387272755] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1481 : certOK3 1399 [1481, 2478, 16787, 189749, 4038, 336, 2387272755] = true := ok1399_1481C.down
private def ok1399_1483C : PLift (certOK3 1399 [1483, 2476, 16764, 188983, 4040, 337, 2390492265] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1483 : certOK3 1399 [1483, 2476, 16764, 188983, 4040, 337, 2390492265] = true := ok1399_1483C.down
private def ok1399_1487C : PLift (certOK3 1399 [1487, 2472, 16719, 187464, 4044, 337, 2396931285, 4038] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1487 : certOK3 1399 [1487, 2472, 16719, 187464, 4044, 337, 2396931285, 4038] = true := ok1399_1487C.down
private def ok1399_1489C : PLift (certOK3 1399 [1489, 2470, 16697, 186711, 4046, 337, 2400150795, 4038] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1489 : certOK3 1399 [1489, 2470, 16697, 186711, 4046, 337, 2400150795, 4038] = true := ok1399_1489C.down
private def ok1399_1493C : PLift (certOK3 1399 [1493, 2467, 16652, 185216, 4050, 337, 2406589815] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1493 : certOK3 1399 [1493, 2467, 16652, 185216, 4050, 337, 2406589815] = true := ok1399_1493C.down
private def ok1399_1499C : PLift (certOK3 1399 [1499, 2461, 16585, 183004, 4056, 338, 2416248345, 4050] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1499 : certOK3 1399 [1499, 2461, 16585, 183004, 4056, 338, 2416248345, 4050] = true := ok1399_1499C.down
private def ok1399_1511C : PLift (certOK3 1399 [1511, 2451, 16454, 178684, 4068, 339, 2435565405, 4062] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1511 : certOK3 1399 [1511, 2451, 16454, 178684, 4068, 339, 2435565405, 4062] = true := ok1399_1511C.down
private def ok1399_1523C : PLift (certOK3 1399 [1523, 2440, 16324, 174499, 4080, 340, 2454882465, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1523 : certOK3 1399 [1523, 2440, 16324, 174499, 4080, 340, 2454882465, 4074] = true := ok1399_1523C.down
private def ok1399_1531C : PLift (certOK3 1399 [1531, 2433, 16239, 171781, 4088, 341, 2467760505] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1531 : certOK3 1399 [1531, 2433, 16239, 171781, 4088, 341, 2467760505] = true := ok1399_1531C.down
private def ok1399_1543C : PLift (certOK3 1399 [1543, 2423, 16113, 167810, 4100, 342, 2487077565] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1543 : certOK3 1399 [1543, 2423, 16113, 167810, 4100, 342, 2487077565] = true := ok1399_1543C.down
private def ok1399_1549C : PLift (certOK3 1399 [1549, 2418, 16050, 165870, 4106, 342, 2496736095, 4098] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1549 : certOK3 1399 [1549, 2418, 16050, 165870, 4106, 342, 2496736095, 4098] = true := ok1399_1549C.down
private def ok1399_1553C : PLift (certOK3 1399 [1553, 2415, 16009, 164593, 4110, 342, 2503175115] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1553 : certOK3 1399 [1553, 2415, 16009, 164593, 4110, 342, 2503175115] = true := ok1399_1553C.down
private def ok1399_1559C : PLift (certOK3 1399 [1559, 2410, 15947, 162702, 4116, 343, 2512833645, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1559 : certOK3 1399 [1559, 2410, 15947, 162702, 4116, 343, 2512833645, 4110] = true := ok1399_1559C.down
private def ok1399_1567C : PLift (certOK3 1399 [1567, 2404, 15866, 160226, 4124, 344, 2525711685] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1567 : certOK3 1399 [1567, 2404, 15866, 160226, 4124, 344, 2525711685] = true := ok1399_1567C.down
private def ok1399_1571C : PLift (certOK3 1399 [1571, 2401, 15826, 159007, 4128, 344, 2532150705, 4122] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1571 : certOK3 1399 [1571, 2401, 15826, 159007, 4128, 344, 2532150705, 4122] = true := ok1399_1571C.down
private def ok1399_1579C : PLift (certOK3 1399 [1579, 2395, 15746, 156605, 4136, 345, 2545028745] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1579 : certOK3 1399 [1579, 2395, 15746, 156605, 4136, 345, 2545028745] = true := ok1399_1579C.down
private def ok1399_1583C : PLift (certOK3 1399 [1583, 2392, 15706, 155423, 4140, 345, 2551467765, 4134] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1583 : certOK3 1399 [1583, 2392, 15706, 155423, 4140, 345, 2551467765, 4134] = true := ok1399_1583C.down
private def ok1399_1597C : PLift (certOK3 1399 [1597, 2381, 15568, 151376, 4154, 346, 2574004335, 4146] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1597 : certOK3 1399 [1597, 2381, 15568, 151376, 4154, 346, 2574004335, 4146] = true := ok1399_1597C.down
private def ok1399_1601C : PLift (certOK3 1399 [1601, 2378, 15529, 150246, 4158, 346, 2580443355] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1601 : certOK3 1399 [1601, 2378, 15529, 150246, 4158, 346, 2580443355] = true := ok1399_1601C.down
private def ok1399_1607C : PLift (certOK3 1399 [1607, 2374, 15471, 148571, 4164, 347, 2590101885, 4158] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1607 : certOK3 1399 [1607, 2374, 15471, 148571, 4164, 347, 2590101885, 4158] = true := ok1399_1607C.down
private def ok1399_1609C : PLift (certOK3 1399 [1609, 2372, 15452, 148018, 4166, 347, 2593321395, 4158] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1609 : certOK3 1399 [1609, 2372, 15452, 148018, 4166, 347, 2593321395, 4158] = true := ok1399_1609C.down
private def ok1399_1613C : PLift (certOK3 1399 [1613, 2369, 15414, 146921, 4170, 347, 2599760415] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1613 : certOK3 1399 [1613, 2369, 15414, 146921, 4170, 347, 2599760415] = true := ok1399_1613C.down
private def ok1399_1619C : PLift (certOK3 1399 [1619, 2365, 15357, 145296, 4176, 348, 2609418945, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1619 : certOK3 1399 [1619, 2365, 15357, 145296, 4176, 348, 2609418945, 4170] = true := ok1399_1619C.down
private def ok1399_1621C : PLift (certOK3 1399 [1621, 2364, 15338, 144759, 4178, 348, 2612638455, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1621 : certOK3 1399 [1621, 2364, 15338, 144759, 4178, 348, 2612638455, 4170] = true := ok1399_1621C.down
private def ok1399_1627C : PLift (certOK3 1399 [1627, 2360, 15281, 143166, 4184, 349, 2622296985] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1627 : certOK3 1399 [1627, 2360, 15281, 143166, 4184, 349, 2622296985] = true := ok1399_1627C.down
private def ok1399_1637C : PLift (certOK3 1399 [1637, 2353, 15188, 140561, 4194, 349, 2638394535] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1637 : certOK3 1399 [1637, 2353, 15188, 140561, 4194, 349, 2638394535] = true := ok1399_1637C.down
private def ok1399_1657C : PLift (certOK3 1399 [1657, 2339, 15005, 135539, 1158, 96, 2670589635] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1657 : certOK3 1399 [1657, 2339, 15005, 135539, 1158, 96, 2670589635] = true := ok1399_1657C.down
private def ok1399_1663C : PLift (certOK3 1399 [1663, 2335, 14951, 134079, 1158, 96, 2680248165] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1663 : certOK3 1399 [1663, 2335, 14951, 134079, 1158, 96, 2680248165] = true := ok1399_1663C.down
private def ok1399_1667C : PLift (certOK3 1399 [1667, 2332, 14915, 133117, 1158, 96, 2686687185] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1667 : certOK3 1399 [1667, 2332, 14915, 133117, 1158, 96, 2686687185] = true := ok1399_1667C.down
private def ok1399_1669C : PLift (certOK3 1399 [1669, 2331, 14897, 132640, 1158, 96, 2689906695] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1669 : certOK3 1399 [1669, 2331, 14897, 132640, 1158, 96, 2689906695] = true := ok1399_1669C.down
private def ok1399_1693C : PLift (certOK3 1399 [1693, 2316, 14686, 127085, 1158, 96, 2728540815] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1693 : certOK3 1399 [1693, 2316, 14686, 127085, 1158, 96, 2728540815] = true := ok1399_1693C.down
private def ok1399_1697C : PLift (certOK3 1399 [1697, 2313, 14651, 126189, 1158, 96, 2734979835] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1697 : certOK3 1399 [1697, 2313, 14651, 126189, 1158, 96, 2734979835] = true := ok1399_1697C.down
private def ok1399_1699C : PLift (certOK3 1399 [1699, 2312, 14634, 125745, 1158, 96, 2738199345] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1699 : certOK3 1399 [1699, 2312, 14634, 125745, 1158, 96, 2738199345] = true := ok1399_1699C.down
private def ok1399_1709C : PLift (certOK3 1399 [1709, 2306, 14549, 123553, 1158, 96, 2754296895] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1709 : certOK3 1399 [1709, 2306, 14549, 123553, 1158, 96, 2754296895] = true := ok1399_1709C.down
private def ok1399_1721C : PLift (certOK3 1399 [1721, 2299, 14447, 120989, 1158, 96, 2773613955] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1721 : certOK3 1399 [1721, 2299, 14447, 120989, 1158, 96, 2773613955] = true := ok1399_1721C.down
private def ok1399_1723C : PLift (certOK3 1399 [1723, 2298, 14430, 120569, 1158, 96, 2776833465] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1723 : certOK3 1399 [1723, 2298, 14430, 120569, 1158, 96, 2776833465] = true := ok1399_1723C.down
private def ok1399_1733C : PLift (certOK3 1399 [1733, 2292, 14347, 118496, 1158, 96, 2792931015] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1733 : certOK3 1399 [1733, 2292, 14347, 118496, 1158, 96, 2792931015] = true := ok1399_1733C.down
private def ok1399_1741C : PLift (certOK3 1399 [1741, 2287, 14281, 116872, 1158, 96, 2805809055] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1741 : certOK3 1399 [1741, 2287, 14281, 116872, 1158, 96, 2805809055] = true := ok1399_1741C.down
private def ok1399_1747C : PLift (certOK3 1399 [1747, 2284, 14232, 115673, 1158, 96, 2815467585] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1747 : certOK3 1399 [1747, 2284, 14232, 115673, 1158, 96, 2815467585] = true := ok1399_1747C.down
private def ok1399_1753C : PLift (certOK3 1399 [1753, 2280, 14184, 114491, 1158, 96, 2825126115] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1753 : certOK3 1399 [1753, 2280, 14184, 114491, 1158, 96, 2825126115] = true := ok1399_1753C.down
private def ok1399_1759C : PLift (certOK3 1399 [1759, 2277, 14135, 113325, 1158, 96, 2834784645] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1759 : certOK3 1399 [1759, 2277, 14135, 113325, 1158, 96, 2834784645] = true := ok1399_1759C.down
private def ok1399_1777C : PLift (certOK3 1399 [1777, 2267, 13992, 109920, 1158, 96, 2863760235] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1777 : certOK3 1399 [1777, 2267, 13992, 109920, 1158, 96, 2863760235] = true := ok1399_1777C.down
private def ok1399_1783C : PLift (certOK3 1399 [1783, 2264, 13945, 108815, 1158, 96, 2873418765] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1783 : certOK3 1399 [1783, 2264, 13945, 108815, 1158, 96, 2873418765] = true := ok1399_1783C.down
private def ok1399_1787C : PLift (certOK3 1399 [1787, 2261, 13914, 108087, 1158, 96, 2879857785] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1787 : certOK3 1399 [1787, 2261, 13914, 108087, 1158, 96, 2879857785] = true := ok1399_1787C.down
private def ok1399_1789C : PLift (certOK3 1399 [1789, 2260, 13898, 107725, 1158, 96, 2883077295] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1789 : certOK3 1399 [1789, 2260, 13898, 107725, 1158, 96, 2883077295] = true := ok1399_1789C.down
private def ok1399_1801C : PLift (certOK3 1399 [1801, 2254, 13806, 105588, 1158, 96, 2902394355] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1801 : certOK3 1399 [1801, 2254, 13806, 105588, 1158, 96, 2902394355] = true := ok1399_1801C.down
private def ok1399_1811C : PLift (certOK3 1399 [1811, 2249, 13730, 103851, 1158, 96, 2918491905] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1811 : certOK3 1399 [1811, 2249, 13730, 103851, 1158, 96, 2918491905] = true := ok1399_1811C.down
private def ok1399_1823C : PLift (certOK3 1399 [1823, 2243, 13639, 101816, 1158, 96, 2937808965] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1823 : certOK3 1399 [1823, 2243, 13639, 101816, 1158, 96, 2937808965] = true := ok1399_1823C.down
private def ok1399_1831C : PLift (certOK3 1399 [1831, 2239, 13580, 100488, 1158, 96, 2950687005] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1831 : certOK3 1399 [1831, 2239, 13580, 100488, 1158, 96, 2950687005] = true := ok1399_1831C.down
private def ok1399_1847C : PLift (certOK3 1399 [1847, 2231, 13462, 97902, 1158, 96, 2976443085] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1847 : certOK3 1399 [1847, 2231, 13462, 97902, 1158, 96, 2976443085] = true := ok1399_1847C.down
private def ok1399_1861C : PLift (certOK3 1399 [1861, 2224, 13361, 95712, 1158, 96, 2998979655] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1861 : certOK3 1399 [1861, 2224, 13361, 95712, 1158, 96, 2998979655] = true := ok1399_1861C.down
private def ok1399_1867C : PLift (certOK3 1399 [1867, 2221, 13318, 94793, 1158, 96, 3008638185] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1867 : certOK3 1399 [1867, 2221, 13318, 94793, 1158, 96, 3008638185] = true := ok1399_1867C.down
private def ok1399_1871C : PLift (certOK3 1399 [1871, 2219, 13290, 94187, 1158, 96, 3015077205] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1871 : certOK3 1399 [1871, 2219, 13290, 94187, 1158, 96, 3015077205] = true := ok1399_1871C.down
private def ok1399_1873C : PLift (certOK3 1399 [1873, 2218, 13275, 93886, 1158, 96, 3018296715] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1873 : certOK3 1399 [1873, 2218, 13275, 93886, 1158, 96, 3018296715] = true := ok1399_1873C.down
private def ok1399_1877C : PLift (certOK3 1399 [1877, 2217, 13247, 93287, 1158, 96, 3024735735] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1877 : certOK3 1399 [1877, 2217, 13247, 93287, 1158, 96, 3024735735] = true := ok1399_1877C.down
private def ok1399_1879C : PLift (certOK3 1399 [1879, 2216, 13233, 92990, 1158, 96, 3027955245] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1879 : certOK3 1399 [1879, 2216, 13233, 92990, 1158, 96, 3027955245] = true := ok1399_1879C.down
private def ok1399_1889C : PLift (certOK3 1399 [1889, 2211, 13163, 91523, 1158, 96, 3044052795] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1889 : certOK3 1399 [1889, 2211, 13163, 91523, 1158, 96, 3044052795] = true := ok1399_1889C.down
private def ok1399_1901C : PLift (certOK3 1399 [1901, 2206, 13080, 89802, 1158, 96, 3063369855] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1901 : certOK3 1399 [1901, 2206, 13080, 89802, 1158, 96, 3063369855] = true := ok1399_1901C.down
private def ok1399_1907C : PLift (certOK3 1399 [1907, 2203, 13039, 88958, 1158, 96, 3073028385] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1907 : certOK3 1399 [1907, 2203, 13039, 88958, 1158, 96, 3073028385] = true := ok1399_1907C.down
private def ok1399_1913C : PLift (certOK3 1399 [1913, 2200, 12998, 88125, 1158, 96, 3082686915] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1913 : certOK3 1399 [1913, 2200, 12998, 88125, 1158, 96, 3082686915] = true := ok1399_1913C.down
private def ok1399_1931C : PLift (certOK3 1399 [1931, 2192, 12877, 85686, 1158, 96, 3111662505] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1931 : certOK3 1399 [1931, 2192, 12877, 85686, 1158, 96, 3111662505] = true := ok1399_1931C.down
private def ok1399_1933C : PLift (certOK3 1399 [1933, 2192, 12864, 85420, 1158, 96, 3114882015] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1933 : certOK3 1399 [1933, 2192, 12864, 85420, 1158, 96, 3114882015] = true := ok1399_1933C.down
private def ok1399_1949C : PLift (certOK3 1399 [1949, 2185, 12758, 83336, 1158, 96, 3140638095] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1949 : certOK3 1399 [1949, 2185, 12758, 83336, 1158, 96, 3140638095] = true := ok1399_1949C.down
private def ok1399_1951C : PLift (certOK3 1399 [1951, 2184, 12745, 83080, 1158, 96, 3143857605] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1951 : certOK3 1399 [1951, 2184, 12745, 83080, 1158, 96, 3143857605] = true := ok1399_1951C.down
private def ok1399_1973C : PLift (certOK3 1399 [1973, 2175, 12603, 80335, 1158, 96, 3179272215] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1973 : certOK3 1399 [1973, 2175, 12603, 80335, 1158, 96, 3179272215] = true := ok1399_1973C.down
private def ok1399_1979C : PLift (certOK3 1399 [1979, 2172, 12565, 79607, 1158, 96, 3188930745] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1979 : certOK3 1399 [1979, 2172, 12565, 79607, 1158, 96, 3188930745] = true := ok1399_1979C.down
private def ok1399_1987C : PLift (certOK3 1399 [1987, 2169, 12514, 78650, 1158, 96, 3201808785] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1987 : certOK3 1399 [1987, 2169, 12514, 78650, 1158, 96, 3201808785] = true := ok1399_1987C.down
private def ok1399_1993C : PLift (certOK3 1399 [1993, 2167, 12476, 77943, 1158, 96, 3211467315] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1993 : certOK3 1399 [1993, 2167, 12476, 77943, 1158, 96, 3211467315] = true := ok1399_1993C.down
private def ok1399_1997C : PLift (certOK3 1399 [1997, 2165, 12452, 77476, 1158, 96, 3217906335] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1997 : certOK3 1399 [1997, 2165, 12452, 77476, 1158, 96, 3217906335] = true := ok1399_1997C.down
private def ok1399_1999C : PLift (certOK3 1399 [1999, 2165, 12439, 77244, 1158, 96, 3221125845] = true) := ⟨by decide +kernel⟩
private lemma ok1399_1999 : certOK3 1399 [1999, 2165, 12439, 77244, 1158, 96, 3221125845] = true := ok1399_1999C.down
private def ok1399_2003C : PLift (certOK3 1399 [2003, 2163, 12414, 76782, 1158, 96, 3227564865] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2003 : certOK3 1399 [2003, 2163, 12414, 76782, 1158, 96, 3227564865] = true := ok1399_2003C.down
private def ok1399_2011C : PLift (certOK3 1399 [2011, 2160, 12365, 75870, 1158, 96, 3240442905] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2011 : certOK3 1399 [2011, 2160, 12365, 75870, 1158, 96, 3240442905] = true := ok1399_2011C.down
private def ok1399_2017C : PLift (certOK3 1399 [2017, 2158, 12328, 75196, 1158, 96, 3250101435] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2017 : certOK3 1399 [2017, 2158, 12328, 75196, 1158, 96, 3250101435] = true := ok1399_2017C.down
private def ok1399_2027C : PLift (certOK3 1399 [2027, 2154, 12267, 74090, 1158, 96, 3266198985] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2027 : certOK3 1399 [2027, 2154, 12267, 74090, 1158, 96, 3266198985] = true := ok1399_2027C.down
private def ok1399_2029C : PLift (certOK3 1399 [2029, 2153, 12255, 73871, 1158, 96, 3269418495] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2029 : certOK3 1399 [2029, 2153, 12255, 73871, 1158, 96, 3269418495] = true := ok1399_2029C.down
private def ok1399_2039C : PLift (certOK3 1399 [2039, 2149, 12195, 72790, 1158, 96, 3285516045] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2039 : certOK3 1399 [2039, 2149, 12195, 72790, 1158, 96, 3285516045] = true := ok1399_2039C.down
private def ok1399_2053C : PLift (certOK3 1399 [2053, 2144, 12112, 71313, 1158, 96, 3308052615] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2053 : certOK3 1399 [2053, 2144, 12112, 71313, 1158, 96, 3308052615] = true := ok1399_2053C.down
private def ok1399_2063C : PLift (certOK3 1399 [2063, 2141, 12053, 70282, 1158, 96, 3324150165] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2063 : certOK3 1399 [2063, 2141, 12053, 70282, 1158, 96, 3324150165] = true := ok1399_2063C.down
private def ok1399_2069C : PLift (certOK3 1399 [2069, 2138, 12018, 69673, 1158, 96, 3333808695] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2069 : certOK3 1399 [2069, 2138, 12018, 69673, 1158, 96, 3333808695] = true := ok1399_2069C.down
private def ok1399_2081C : PLift (certOK3 1399 [2081, 2134, 11949, 68476, 1158, 96, 3353125755] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2081 : certOK3 1399 [2081, 2134, 11949, 68476, 1158, 96, 3353125755] = true := ok1399_2081C.down
private def ok1399_2083C : PLift (certOK3 1399 [2083, 2133, 11938, 68279, 1158, 96, 3356345265] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2083 : certOK3 1399 [2083, 2133, 11938, 68279, 1158, 96, 3356345265] = true := ok1399_2083C.down
private def ok1399_2087C : PLift (certOK3 1399 [2087, 2132, 11915, 67887, 1158, 96, 3362784285] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2087 : certOK3 1399 [2087, 2132, 11915, 67887, 1158, 96, 3362784285] = true := ok1399_2087C.down
private def ok1399_2089C : PLift (certOK3 1399 [2089, 2131, 11903, 67693, 1158, 96, 3366003795] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2089 : certOK3 1399 [2089, 2131, 11903, 67693, 1158, 96, 3366003795] = true := ok1399_2089C.down
private def ok1399_2099C : PLift (certOK3 1399 [2099, 2128, 11847, 66731, 1158, 96, 3382101345] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2099 : certOK3 1399 [2099, 2128, 11847, 66731, 1158, 96, 3382101345] = true := ok1399_2099C.down
private def ok1399_2111C : PLift (certOK3 1399 [2111, 2124, 11779, 65600, 1158, 96, 3401418405] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2111 : certOK3 1399 [2111, 2124, 11779, 65600, 1158, 96, 3401418405] = true := ok1399_2111C.down
private def ok1399_2113C : PLift (certOK3 1399 [2113, 2123, 11768, 65414, 1158, 96, 3404637915] = true) := ⟨by decide +kernel⟩
private lemma ok1399_2113 : certOK3 1399 [2113, 2123, 11768, 65414, 1158, 96, 3404637915] = true := ok1399_2113C.down

private def window1399C : PLift (windowOK4 1399 1401 2119 [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113] = true) := ⟨by decide +kernel⟩

private lemma chain1399 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1399,1,false)] (1399 + 2) 4 (10^21) := by
  refine linkG4 window1399C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1399_1409, boxG3 ok1399_1423, boxG3 ok1399_1427, boxG3 ok1399_1429, boxG3 ok1399_1433, boxG3 ok1399_1439, boxG3 ok1399_1447, boxG3 ok1399_1451, boxG3 ok1399_1453, boxG3 ok1399_1459, boxG3 ok1399_1471, boxG3 ok1399_1481, boxG3 ok1399_1483, boxG3 ok1399_1487, boxG3 ok1399_1489, boxG3 ok1399_1493, boxG3 ok1399_1499, boxG3 ok1399_1511, boxG3 ok1399_1523, boxG3 ok1399_1531, boxG3 ok1399_1543, boxG3 ok1399_1549, boxG3 ok1399_1553, boxG3 ok1399_1559, boxG3 ok1399_1567, boxG3 ok1399_1571, boxG3 ok1399_1579, boxG3 ok1399_1583, boxG3 ok1399_1597, boxG3 ok1399_1601, boxG3 ok1399_1607, boxG3 ok1399_1609, boxG3 ok1399_1613, boxG3 ok1399_1619, boxG3 ok1399_1621, boxG3 ok1399_1627, boxG3 ok1399_1637, boxG3 ok1399_1657, boxG3 ok1399_1663, boxG3 ok1399_1667, boxG3 ok1399_1669, boxG3 ok1399_1693, boxG3 ok1399_1697, boxG3 ok1399_1699, boxG3 ok1399_1709, boxG3 ok1399_1721, boxG3 ok1399_1723, boxG3 ok1399_1733, boxG3 ok1399_1741, boxG3 ok1399_1747, boxG3 ok1399_1753, boxG3 ok1399_1759, boxG3 ok1399_1777, boxG3 ok1399_1783, boxG3 ok1399_1787, boxG3 ok1399_1789, boxG3 ok1399_1801, boxG3 ok1399_1811, boxG3 ok1399_1823, boxG3 ok1399_1831, boxG3 ok1399_1847, boxG3 ok1399_1861, boxG3 ok1399_1867, boxG3 ok1399_1871, boxG3 ok1399_1873, boxG3 ok1399_1877, boxG3 ok1399_1879, boxG3 ok1399_1889, boxG3 ok1399_1901, boxG3 ok1399_1907, boxG3 ok1399_1913, boxG3 ok1399_1931, boxG3 ok1399_1933, boxG3 ok1399_1949, boxG3 ok1399_1951, boxG3 ok1399_1973, boxG3 ok1399_1979, boxG3 ok1399_1987, boxG3 ok1399_1993, boxG3 ok1399_1997, boxG3 ok1399_1999, boxG3 ok1399_2003, boxG3 ok1399_2011, boxG3 ok1399_2017, boxG3 ok1399_2027, boxG3 ok1399_2029, boxG3 ok1399_2039, boxG3 ok1399_2053, boxG3 ok1399_2063, boxG3 ok1399_2069, boxG3 ok1399_2081, boxG3 ok1399_2083, boxG3 ok1399_2087, boxG3 ok1399_2089, boxG3 ok1399_2099, boxG3 ok1399_2111, boxG3 ok1399_2113]


private def band_okC : PLift (bandOK 1381 1409 [1381, 1399] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1381, 1399], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [chain1381, chain1399]

end Erdos470Band1381

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := Erdos470Band1381.bandG5 Erdos470Band1381.band_okC.down Erdos470Band1381.chains
