import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1:
-- hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1549, 1607).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes and a congruence filter.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1549 ≤ A < 1607 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n that are 0 mod 9, or not divisible by a prime
q in {5, 7, 11} dividing σ(A)σ(B), cannot occur (q divides both σ(n) and n). Other small values
not covered directly are listed as exceptions and each is covered by adding the prime p2 (or p3)
to a subset. All box data is checked by kernel computation; the divisor lists are generated and
validated inside it.
-/

namespace Erdos470Band1549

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

private def checkPairG3 (A B LL K Smin cap2 cap3 : ℕ) (exs : List ℕ) (L : List ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A * B
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE A 1 * sigmaPE B 1) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOK ivs (B + 2) cap2 cap3 t) &&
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

private def boxOK3 (A B cap2 cap3 cap4 LL K Smin : ℕ) (exs L : List ℕ) : Bool :=
  @decide (boxNum3 A B cap2 cap3 cap4 LL K Smin) (boxNum3D A B cap2 cap3 cap4 LL K Smin) &&
  checkPairG3 A B LL K Smin cap2 cap3 exs L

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

private def ok1549_1553C : PLift (certOK3 1549 [1553, 2288, 15214, 148654, 4260, 355, 2771180265] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1553 : certOK3 1549 [1553, 2288, 15214, 148654, 4260, 355, 2771180265] = true := ok1549_1553C.down
private def ok1549_1559C : PLift (certOK3 1549 [1559, 2283, 15156, 146947, 4266, 355, 2781872895] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1559 : certOK3 1549 [1559, 2283, 15156, 146947, 4266, 355, 2781872895] = true := ok1549_1559C.down
private def ok1549_1567C : PLift (certOK3 1549 [1567, 2278, 15078, 144710, 4274, 356, 2796129735] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1567 : certOK3 1549 [1567, 2278, 15078, 144710, 4274, 356, 2796129735] = true := ok1549_1567C.down
private def ok1549_1571C : PLift (certOK3 1549 [1571, 2275, 15040, 143609, 4278, 356, 2803258155] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1571 : certOK3 1549 [1571, 2275, 15040, 143609, 4278, 356, 2803258155] = true := ok1549_1571C.down
private def ok1549_1579C : PLift (certOK3 1549 [1579, 2269, 14964, 141440, 4286, 357, 2817514995] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1579 : certOK3 1549 [1579, 2269, 14964, 141440, 4286, 357, 2817514995] = true := ok1549_1579C.down
private def ok1549_1583C : PLift (certOK3 1549 [1583, 2266, 14926, 140372, 4290, 357, 2824643415] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1583 : certOK3 1549 [1583, 2266, 14926, 140372, 4290, 357, 2824643415] = true := ok1549_1583C.down
private def ok1549_1597C : PLift (certOK3 1549 [1597, 2257, 14795, 136717, 4304, 359, 2849592885] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1597 : certOK3 1549 [1597, 2257, 14795, 136717, 4304, 359, 2849592885] = true := ok1549_1597C.down
private def ok1549_1601C : PLift (certOK3 1549 [1601, 2254, 14758, 135696, 4308, 359, 2856721305] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1601 : certOK3 1549 [1601, 2254, 14758, 135696, 4308, 359, 2856721305] = true := ok1549_1601C.down
private def ok1549_1607C : PLift (certOK3 1549 [1607, 2250, 14703, 134184, 4314, 359, 2867413935] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1607 : certOK3 1549 [1607, 2250, 14703, 134184, 4314, 359, 2867413935] = true := ok1549_1607C.down
private def ok1549_1609C : PLift (certOK3 1549 [1609, 2249, 14685, 133685, 4316, 360, 2870978145] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1609 : certOK3 1549 [1609, 2249, 14685, 133685, 4316, 360, 2870978145] = true := ok1549_1609C.down
private def ok1549_1613C : PLift (certOK3 1549 [1613, 2246, 14649, 132694, 4320, 360, 2878106565] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1613 : certOK3 1549 [1613, 2246, 14649, 132694, 4320, 360, 2878106565] = true := ok1549_1613C.down
private def ok1549_1619C : PLift (certOK3 1549 [1619, 2243, 14594, 131226, 4326, 360, 2888799195] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1619 : certOK3 1549 [1619, 2243, 14594, 131226, 4326, 360, 2888799195] = true := ok1549_1619C.down
private def ok1549_1621C : PLift (certOK3 1549 [1621, 2241, 14576, 130741, 4328, 361, 2892363405] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1621 : certOK3 1549 [1621, 2241, 14576, 130741, 4328, 361, 2892363405] = true := ok1549_1621C.down
private def ok1549_1627C : PLift (certOK3 1549 [1627, 2238, 14523, 129302, 4334, 361, 2903056035] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1627 : certOK3 1549 [1627, 2238, 14523, 129302, 4334, 361, 2903056035] = true := ok1549_1627C.down
private def ok1549_1637C : PLift (certOK3 1549 [1637, 2231, 14434, 126950, 4344, 362, 2920877085] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1637 : certOK3 1549 [1637, 2231, 14434, 126950, 4344, 362, 2920877085] = true := ok1549_1637C.down
private def ok1549_1657C : PLift (certOK3 1549 [1657, 2219, 14260, 122414, 4364, 364, 2956519185] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1657 : certOK3 1549 [1657, 2219, 14260, 122414, 4364, 364, 2956519185] = true := ok1549_1657C.down
private def ok1549_1663C : PLift (certOK3 1549 [1663, 2215, 14208, 121095, 4370, 364, 2967211815] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1663 : certOK3 1549 [1663, 2215, 14208, 121095, 4370, 364, 2967211815] = true := ok1549_1663C.down
private def ok1549_1667C : PLift (certOK3 1549 [1667, 2213, 14174, 120226, 4374, 364, 2974340235] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1667 : certOK3 1549 [1667, 2213, 14174, 120226, 4374, 364, 2974340235] = true := ok1549_1667C.down
private def ok1549_1669C : PLift (certOK3 1549 [1669, 2212, 14157, 119795, 4376, 365, 2977904445] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1669 : certOK3 1549 [1669, 2212, 14157, 119795, 4376, 365, 2977904445] = true := ok1549_1669C.down
private def ok1549_1693C : PLift (certOK3 1549 [1693, 2198, 13957, 114778, 4400, 367, 3020674965] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1693 : certOK3 1549 [1693, 2198, 13957, 114778, 4400, 367, 3020674965] = true := ok1549_1693C.down
private def ok1549_1697C : PLift (certOK3 1549 [1697, 2196, 13924, 113970, 4404, 367, 3027803385] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1697 : certOK3 1549 [1697, 2196, 13924, 113970, 4404, 367, 3027803385] = true := ok1549_1697C.down
private def ok1549_1699C : PLift (certOK3 1549 [1699, 2195, 13908, 113568, 4406, 367, 3031367595] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1699 : certOK3 1549 [1699, 2195, 13908, 113568, 4406, 367, 3031367595] = true := ok1549_1699C.down
private def ok1549_1709C : PLift (certOK3 1549 [1709, 2189, 13826, 111588, 4416, 368, 3049188645] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1709 : certOK3 1549 [1709, 2189, 13826, 111588, 4416, 368, 3049188645] = true := ok1549_1709C.down
private def ok1549_1721C : PLift (certOK3 1549 [1721, 2183, 13730, 109273, 4428, 369, 3070573905] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1721 : certOK3 1549 [1721, 2183, 13730, 109273, 4428, 369, 3070573905] = true := ok1549_1721C.down
private def ok1549_1723C : PLift (certOK3 1549 [1723, 2182, 13714, 108893, 4430, 369, 3074138115] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1723 : certOK3 1549 [1723, 2182, 13714, 108893, 4430, 369, 3074138115] = true := ok1549_1723C.down
private def ok1549_1733C : PLift (certOK3 1549 [1733, 2176, 13635, 107021, 4440, 370, 3091959165] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1733 : certOK3 1549 [1733, 2176, 13635, 107021, 4440, 370, 3091959165] = true := ok1549_1733C.down
private def ok1549_1741C : PLift (certOK3 1549 [1741, 2172, 13572, 105555, 4448, 371, 3106216005] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1741 : certOK3 1549 [1741, 2172, 13572, 105555, 4448, 371, 3106216005] = true := ok1549_1741C.down
private def ok1549_1747C : PLift (certOK3 1549 [1747, 2169, 13526, 104472, 4454, 371, 3116908635] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1747 : certOK3 1549 [1747, 2169, 13526, 104472, 4454, 371, 3116908635] = true := ok1549_1747C.down
private def ok1549_1753C : PLift (certOK3 1549 [1753, 2166, 13479, 103404, 4460, 372, 3127601265] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1753 : certOK3 1549 [1753, 2166, 13479, 103404, 4460, 372, 3127601265] = true := ok1549_1753C.down
private def ok1549_1759C : PLift (certOK3 1549 [1759, 2163, 13433, 102351, 4466, 372, 3138293895] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1759 : certOK3 1549 [1759, 2163, 13433, 102351, 4466, 372, 3138293895] = true := ok1549_1759C.down
private def ok1549_1777C : PLift (certOK3 1549 [1777, 2154, 13297, 99275, 4484, 374, 3170371785] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1777 : certOK3 1549 [1777, 2154, 13297, 99275, 4484, 374, 3170371785] = true := ok1549_1777C.down
private def ok1549_1783C : PLift (certOK3 1549 [1783, 2151, 13253, 98278, 4490, 374, 3181064415] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1783 : certOK3 1549 [1783, 2151, 13253, 98278, 4490, 374, 3181064415] = true := ok1549_1783C.down
private def ok1549_1787C : PLift (certOK3 1549 [1787, 2149, 13223, 97620, 4494, 374, 3188192835] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1787 : certOK3 1549 [1787, 2149, 13223, 97620, 4494, 374, 3188192835] = true := ok1549_1787C.down
private def ok1549_1789C : PLift (certOK3 1549 [1789, 2148, 13208, 97293, 4496, 375, 3191757045] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1789 : certOK3 1549 [1789, 2148, 13208, 97293, 4496, 375, 3191757045] = true := ok1549_1789C.down
private def ok1549_1801C : PLift (certOK3 1549 [1801, 2142, 13120, 95364, 4508, 376, 3213142305] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1801 : certOK3 1549 [1801, 2142, 13120, 95364, 4508, 376, 3213142305] = true := ok1549_1801C.down
private def ok1549_1811C : PLift (certOK3 1549 [1811, 2138, 13048, 93794, 4518, 376, 3230963355] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1811 : certOK3 1549 [1811, 2138, 13048, 93794, 4518, 376, 3230963355] = true := ok1549_1811C.down
private def ok1549_1823C : PLift (certOK3 1549 [1823, 2132, 12962, 91956, 4530, 377, 3252348615] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1823 : certOK3 1549 [1823, 2132, 12962, 91956, 4530, 377, 3252348615] = true := ok1549_1823C.down
private def ok1549_1831C : PLift (certOK3 1549 [1831, 2129, 12905, 90757, 4538, 378, 3266605455, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1831 : certOK3 1549 [1831, 2129, 12905, 90757, 4538, 378, 3266605455, 4530] = true := ok1549_1831C.down
private def ok1549_1847C : PLift (certOK3 1549 [1847, 2121, 12794, 88422, 4554, 379, 3295119135] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1847 : certOK3 1549 [1847, 2121, 12794, 88422, 4554, 379, 3295119135] = true := ok1549_1847C.down
private def ok1549_1861C : PLift (certOK3 1549 [1861, 2115, 12698, 86443, 4568, 381, 3320068605] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1861 : certOK3 1549 [1861, 2115, 12698, 86443, 4568, 381, 3320068605] = true := ok1549_1861C.down
private def ok1549_1867C : PLift (certOK3 1549 [1867, 2113, 12657, 85613, 4574, 381, 3330761235] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1867 : certOK3 1549 [1867, 2113, 12657, 85613, 4574, 381, 3330761235] = true := ok1549_1867C.down
private def ok1549_1871C : PLift (certOK3 1549 [1871, 2111, 12630, 85066, 4578, 381, 3337889655] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1871 : certOK3 1549 [1871, 2111, 12630, 85066, 4578, 381, 3337889655] = true := ok1549_1871C.down
private def ok1549_1873C : PLift (certOK3 1549 [1873, 2110, 12616, 84794, 4580, 382, 3341453865] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1873 : certOK3 1549 [1873, 2110, 12616, 84794, 4580, 382, 3341453865] = true := ok1549_1873C.down
private def ok1549_1877C : PLift (certOK3 1549 [1877, 2109, 12589, 84254, 4584, 382, 3348582285] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1877 : certOK3 1549 [1877, 2109, 12589, 84254, 4584, 382, 3348582285] = true := ok1549_1877C.down
private def ok1549_1879C : PLift (certOK3 1549 [1879, 2108, 12576, 83985, 4586, 382, 3352146495] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1879 : certOK3 1549 [1879, 2108, 12576, 83985, 4586, 382, 3352146495] = true := ok1549_1879C.down
private def ok1549_1889C : PLift (certOK3 1549 [1889, 2104, 12509, 82660, 4596, 383, 3369967545] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1889 : certOK3 1549 [1889, 2104, 12509, 82660, 4596, 383, 3369967545] = true := ok1549_1889C.down
private def ok1549_1901C : PLift (certOK3 1549 [1901, 2099, 12431, 81106, 4608, 384, 3391352805] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1901 : certOK3 1549 [1901, 2099, 12431, 81106, 4608, 384, 3391352805] = true := ok1549_1901C.down
private def ok1549_1907C : PLift (certOK3 1549 [1907, 2096, 12391, 80344, 4614, 384, 3402045435] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1907 : certOK3 1549 [1907, 2096, 12391, 80344, 4614, 384, 3402045435] = true := ok1549_1907C.down
private def ok1549_1913C : PLift (certOK3 1549 [1913, 2094, 12353, 79591, 4620, 385, 3412738065] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1913 : certOK3 1549 [1913, 2094, 12353, 79591, 4620, 385, 3412738065] = true := ok1549_1913C.down
private def ok1549_1931C : PLift (certOK3 1549 [1931, 2087, 12238, 77388, 4638, 386, 3444815955] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1931 : certOK3 1549 [1931, 2087, 12238, 77388, 4638, 386, 3444815955] = true := ok1549_1931C.down
private def ok1549_1933C : PLift (certOK3 1549 [1933, 2086, 12225, 77148, 5802, 483, 3448380165] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1933 : certOK3 1549 [1933, 2086, 12225, 77148, 5802, 483, 3448380165] = true := ok1549_1933C.down
private def ok1549_1949C : PLift (certOK3 1549 [1949, 2080, 12125, 75266, 5805, 484, 3476893845] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1949 : certOK3 1549 [1949, 2080, 12125, 75266, 5805, 484, 3476893845] = true := ok1549_1949C.down
private def ok1549_1951C : PLift (certOK3 1549 [1951, 2079, 12112, 75035, 1158, 96, 3480458055] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1951 : certOK3 1549 [1951, 2079, 12112, 75035, 1158, 96, 3480458055] = true := ok1549_1951C.down
private def ok1549_1973C : PLift (certOK3 1549 [1973, 2071, 11977, 72555, 1158, 96, 3519664365] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1973 : certOK3 1549 [1973, 2071, 11977, 72555, 1158, 96, 3519664365] = true := ok1549_1973C.down
private def ok1549_1979C : PLift (certOK3 1549 [1979, 2069, 11941, 71898, 1158, 96, 3530356995] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1979 : certOK3 1549 [1979, 2069, 11941, 71898, 1158, 96, 3530356995] = true := ok1549_1979C.down
private def ok1549_1987C : PLift (certOK3 1549 [1987, 2066, 11893, 71034, 1158, 96, 3544613835] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1987 : certOK3 1549 [1987, 2066, 11893, 71034, 1158, 96, 3544613835] = true := ok1549_1987C.down
private def ok1549_1993C : PLift (certOK3 1549 [1993, 2064, 11857, 70395, 1158, 96, 3555306465] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1993 : certOK3 1549 [1993, 2064, 11857, 70395, 1158, 96, 3555306465] = true := ok1549_1993C.down
private def ok1549_1997C : PLift (certOK3 1549 [1997, 2062, 11833, 69973, 1158, 96, 3562434885] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1997 : certOK3 1549 [1997, 2062, 11833, 69973, 1158, 96, 3562434885] = true := ok1549_1997C.down
private def ok1549_1999C : PLift (certOK3 1549 [1999, 2061, 11821, 69764, 1158, 96, 3565999095] = true) := ⟨by decide +kernel⟩
private lemma ok1549_1999 : certOK3 1549 [1999, 2061, 11821, 69764, 1158, 96, 3565999095] = true := ok1549_1999C.down
private def ok1549_2003C : PLift (certOK3 1549 [2003, 2060, 11798, 69347, 1158, 96, 3573127515] = true) := ⟨by decide +kernel⟩
private lemma ok1549_2003 : certOK3 1549 [2003, 2060, 11798, 69347, 1158, 96, 3573127515] = true := ok1549_2003C.down
private def ok1549_2011C : PLift (certOK3 1549 [2011, 2057, 11751, 68523, 1158, 96, 3587384355] = true) := ⟨by decide +kernel⟩
private lemma ok1549_2011 : certOK3 1549 [2011, 2057, 11751, 68523, 1158, 96, 3587384355] = true := ok1549_2011C.down
private def ok1549_2017C : PLift (certOK3 1549 [2017, 2055, 11716, 67914, 1158, 96, 3598076985] = true) := ⟨by decide +kernel⟩
private lemma ok1549_2017 : certOK3 1549 [2017, 2055, 11716, 67914, 1158, 96, 3598076985] = true := ok1549_2017C.down
private def ok1549_2027C : PLift (certOK3 1549 [2027, 2052, 11658, 66915, 1158, 96, 3615898035] = true) := ⟨by decide +kernel⟩
private lemma ok1549_2027 : certOK3 1549 [2027, 2052, 11658, 66915, 1158, 96, 3615898035] = true := ok1549_2027C.down
private def ok1549_2029C : PLift (certOK3 1549 [2029, 2051, 11647, 66718, 1158, 96, 3619462245] = true) := ⟨by decide +kernel⟩
private lemma ok1549_2029 : certOK3 1549 [2029, 2051, 11647, 66718, 1158, 96, 3619462245] = true := ok1549_2029C.down
private def ok1549_2039C : PLift (certOK3 1549 [2039, 2048, 11590, 65742, 1158, 96, 3637283295] = true) := ⟨by decide +kernel⟩
private lemma ok1549_2039 : certOK3 1549 [2039, 2048, 11590, 65742, 1158, 96, 3637283295] = true := ok1549_2039C.down

private def window1549C : PLift (windowOK4 1549 1551 2044 [1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] = true) := ⟨by decide +kernel⟩

private lemma chain1549 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1549,1,false)] (1549 + 2) 4 (10^21) := by
  refine linkG4 window1549C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1549_1553, boxG3 ok1549_1559, boxG3 ok1549_1567, boxG3 ok1549_1571, boxG3 ok1549_1579, boxG3 ok1549_1583, boxG3 ok1549_1597, boxG3 ok1549_1601, boxG3 ok1549_1607, boxG3 ok1549_1609, boxG3 ok1549_1613, boxG3 ok1549_1619, boxG3 ok1549_1621, boxG3 ok1549_1627, boxG3 ok1549_1637, boxG3 ok1549_1657, boxG3 ok1549_1663, boxG3 ok1549_1667, boxG3 ok1549_1669, boxG3 ok1549_1693, boxG3 ok1549_1697, boxG3 ok1549_1699, boxG3 ok1549_1709, boxG3 ok1549_1721, boxG3 ok1549_1723, boxG3 ok1549_1733, boxG3 ok1549_1741, boxG3 ok1549_1747, boxG3 ok1549_1753, boxG3 ok1549_1759, boxG3 ok1549_1777, boxG3 ok1549_1783, boxG3 ok1549_1787, boxG3 ok1549_1789, boxG3 ok1549_1801, boxG3 ok1549_1811, boxG3 ok1549_1823, boxG3 ok1549_1831, boxG3 ok1549_1847, boxG3 ok1549_1861, boxG3 ok1549_1867, boxG3 ok1549_1871, boxG3 ok1549_1873, boxG3 ok1549_1877, boxG3 ok1549_1879, boxG3 ok1549_1889, boxG3 ok1549_1901, boxG3 ok1549_1907, boxG3 ok1549_1913, boxG3 ok1549_1931, boxG3 ok1549_1933, boxG3 ok1549_1949, boxG3 ok1549_1951, boxG3 ok1549_1973, boxG3 ok1549_1979, boxG3 ok1549_1987, boxG3 ok1549_1993, boxG3 ok1549_1997, boxG3 ok1549_1999, boxG3 ok1549_2003, boxG3 ok1549_2011, boxG3 ok1549_2017, boxG3 ok1549_2027, boxG3 ok1549_2029, boxG3 ok1549_2039]

private def ok1553_1559C : PLift (certOK3 1553 [1559, 2280, 15136, 146568, 4270, 356, 2789047275] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1559 : certOK3 1553 [1559, 2280, 15136, 146568, 4270, 356, 2789047275] = true := ok1553_1559C.down
private def ok1553_1567C : PLift (certOK3 1553 [1567, 2275, 15059, 144338, 4278, 356, 2803340883] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1567 : certOK3 1553 [1567, 2275, 15059, 144338, 4278, 356, 2803340883] = true := ok1553_1567C.down
private def ok1553_1571C : PLift (certOK3 1553 [1571, 2272, 15021, 143239, 4282, 357, 2810487687] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1571 : certOK3 1553 [1571, 2272, 15021, 143239, 4282, 357, 2810487687] = true := ok1553_1571C.down
private def ok1553_1579C : PLift (certOK3 1553 [1579, 2266, 14944, 141076, 4290, 357, 2824781295] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1579 : certOK3 1553 [1579, 2266, 14944, 141076, 4290, 357, 2824781295] = true := ok1553_1579C.down
private def ok1553_1583C : PLift (certOK3 1553 [1583, 2264, 14907, 140011, 4294, 358, 2831928099] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1583 : certOK3 1553 [1583, 2264, 14907, 140011, 4294, 358, 2831928099] = true := ok1553_1583C.down
private def ok1553_1597C : PLift (certOK3 1553 [1597, 2254, 14776, 136365, 4308, 359, 2856941913] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1597 : certOK3 1553 [1597, 2254, 14776, 136365, 4308, 359, 2856941913] = true := ok1553_1597C.down
private def ok1553_1601C : PLift (certOK3 1553 [1601, 2251, 14739, 135347, 4312, 359, 2864088717] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1601 : certOK3 1553 [1601, 2251, 14739, 135347, 4312, 359, 2864088717] = true := ok1553_1601C.down
private def ok1553_1607C : PLift (certOK3 1553 [1607, 2248, 14684, 133838, 4318, 360, 2874808923] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1607 : certOK3 1553 [1607, 2248, 14684, 133838, 4318, 360, 2874808923] = true := ok1553_1607C.down
private def ok1553_1609C : PLift (certOK3 1553 [1609, 2246, 14666, 133341, 4320, 360, 2878382325] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1609 : certOK3 1553 [1609, 2246, 14666, 133341, 4320, 360, 2878382325] = true := ok1553_1609C.down
private def ok1553_1613C : PLift (certOK3 1553 [1613, 2244, 14630, 132352, 4324, 360, 2885529129] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1613 : certOK3 1553 [1613, 2244, 14630, 132352, 4324, 360, 2885529129] = true := ok1553_1613C.down
private def ok1553_1619C : PLift (certOK3 1553 [1619, 2240, 14575, 130888, 4330, 361, 2896249335] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1619 : certOK3 1553 [1619, 2240, 14575, 130888, 4330, 361, 2896249335] = true := ok1553_1619C.down
private def ok1553_1621C : PLift (certOK3 1553 [1621, 2239, 14558, 130405, 4332, 361, 2899822737, 4326] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1621 : certOK3 1553 [1621, 2239, 14558, 130405, 4332, 361, 2899822737, 4326] = true := ok1553_1621C.down
private def ok1553_1627C : PLift (certOK3 1553 [1627, 2235, 14504, 128969, 4338, 361, 2910542943] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1627 : certOK3 1553 [1627, 2235, 14504, 128969, 4338, 361, 2910542943] = true := ok1553_1627C.down
private def ok1553_1637C : PLift (certOK3 1553 [1637, 2228, 14415, 126623, 4348, 362, 2928409953] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1637 : certOK3 1553 [1637, 2228, 14415, 126623, 4348, 362, 2928409953] = true := ok1553_1637C.down
private def ok1553_1657C : PLift (certOK3 1553 [1657, 2216, 14241, 122098, 4368, 364, 2964143973] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1657 : certOK3 1553 [1657, 2216, 14241, 122098, 4368, 364, 2964143973] = true := ok1553_1657C.down
private def ok1553_1663C : PLift (certOK3 1553 [1663, 2213, 14190, 120783, 4374, 364, 2974864179] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1663 : certOK3 1553 [1663, 2213, 14190, 120783, 4374, 364, 2974864179] = true := ok1553_1663C.down
private def ok1553_1667C : PLift (certOK3 1553 [1667, 2210, 14156, 119917, 4378, 365, 2982010983] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1667 : certOK3 1553 [1667, 2210, 14156, 119917, 4378, 365, 2982010983] = true := ok1553_1667C.down
private def ok1553_1669C : PLift (certOK3 1553 [1669, 2209, 14139, 119487, 4380, 365, 2985584385] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1669 : certOK3 1553 [1669, 2209, 14139, 119487, 4380, 365, 2985584385] = true := ok1553_1669C.down
private def ok1553_1693C : PLift (certOK3 1553 [1693, 2195, 13939, 114483, 4404, 367, 3028465209] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1693 : certOK3 1553 [1693, 2195, 13939, 114483, 4404, 367, 3028465209] = true := ok1553_1693C.down
private def ok1553_1697C : PLift (certOK3 1553 [1697, 2193, 13906, 113676, 4408, 367, 3035612013] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1697 : certOK3 1553 [1697, 2193, 13906, 113676, 4408, 367, 3035612013] = true := ok1553_1697C.down
private def ok1553_1699C : PLift (certOK3 1553 [1699, 2192, 13890, 113276, 4410, 367, 3039185415] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1699 : certOK3 1553 [1699, 2192, 13890, 113276, 4410, 367, 3039185415] = true := ok1553_1699C.down
private def ok1553_1709C : PLift (certOK3 1553 [1709, 2187, 13808, 111301, 4420, 368, 3057052425] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1709 : certOK3 1553 [1709, 2187, 13808, 111301, 4420, 368, 3057052425] = true := ok1553_1709C.down
private def ok1553_1721C : PLift (certOK3 1553 [1721, 2180, 13712, 108992, 4432, 369, 3078492837] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1721 : certOK3 1553 [1721, 2180, 13712, 108992, 4432, 369, 3078492837] = true := ok1553_1721C.down
private def ok1553_1723C : PLift (certOK3 1553 [1723, 2179, 13696, 108613, 4434, 369, 3082066239] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1723 : certOK3 1553 [1723, 2179, 13696, 108613, 4434, 369, 3082066239] = true := ok1553_1723C.down
private def ok1553_1733C : PLift (certOK3 1553 [1733, 2174, 13617, 106746, 4444, 370, 3099933249] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1733 : certOK3 1553 [1733, 2174, 13617, 106746, 4444, 370, 3099933249] = true := ok1553_1733C.down
private def ok1553_1741C : PLift (certOK3 1553 [1741, 2170, 13555, 105283, 4452, 371, 3114226857] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1741 : certOK3 1553 [1741, 2170, 13555, 105283, 4452, 371, 3114226857] = true := ok1553_1741C.down
private def ok1553_1747C : PLift (certOK3 1553 [1747, 2166, 13508, 104203, 4458, 371, 3124947063] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1747 : certOK3 1553 [1747, 2166, 13508, 104203, 4458, 371, 3124947063] = true := ok1553_1747C.down
private def ok1553_1753C : PLift (certOK3 1553 [1753, 2163, 13462, 103138, 4464, 372, 3135667269] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1753 : certOK3 1553 [1753, 2163, 13462, 103138, 4464, 372, 3135667269] = true := ok1553_1753C.down
private def ok1553_1759C : PLift (certOK3 1553 [1759, 2160, 13416, 102087, 4470, 372, 3146387475] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1759 : certOK3 1553 [1759, 2160, 13416, 102087, 4470, 372, 3146387475] = true := ok1553_1759C.down
private def ok1553_1777C : PLift (certOK3 1553 [1777, 2151, 13280, 99020, 4488, 374, 3178548093] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1777 : certOK3 1553 [1777, 2151, 13280, 99020, 4488, 374, 3178548093] = true := ok1553_1777C.down
private def ok1553_1783C : PLift (certOK3 1553 [1783, 2149, 13236, 98025, 4494, 374, 3189268299] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1783 : certOK3 1553 [1783, 2149, 13236, 98025, 4494, 374, 3189268299] = true := ok1553_1783C.down
private def ok1553_1787C : PLift (certOK3 1553 [1787, 2147, 13206, 97368, 4498, 375, 3196415103, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1787 : certOK3 1553 [1787, 2147, 13206, 97368, 4498, 375, 3196415103, 4494] = true := ok1553_1787C.down
private def ok1553_1789C : PLift (certOK3 1553 [1789, 2146, 13191, 97043, 4500, 375, 3199988505] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1789 : certOK3 1553 [1789, 2146, 13191, 97043, 4500, 375, 3199988505] = true := ok1553_1789C.down
private def ok1553_1801C : PLift (certOK3 1553 [1801, 2140, 13103, 95118, 4512, 376, 3221428917] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1801 : certOK3 1553 [1801, 2140, 13103, 95118, 4512, 376, 3221428917] = true := ok1553_1801C.down
private def ok1553_1811C : PLift (certOK3 1553 [1811, 2135, 13031, 93553, 4522, 377, 3239295927] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1811 : certOK3 1553 [1811, 2135, 13031, 93553, 4522, 377, 3239295927] = true := ok1553_1811C.down
private def ok1553_1823C : PLift (certOK3 1553 [1823, 2130, 12945, 91719, 4534, 378, 3260736339] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1823 : certOK3 1553 [1823, 2130, 12945, 91719, 4534, 378, 3260736339] = true := ok1553_1823C.down
private def ok1553_1831C : PLift (certOK3 1553 [1831, 2126, 12889, 90524, 4542, 378, 3275029947] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1831 : certOK3 1553 [1831, 2126, 12889, 90524, 4542, 378, 3275029947] = true := ok1553_1831C.down
private def ok1553_1847C : PLift (certOK3 1553 [1847, 2119, 12777, 88194, 4558, 380, 3303617163] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1847 : certOK3 1553 [1847, 2119, 12777, 88194, 4558, 380, 3303617163] = true := ok1553_1847C.down
private def ok1553_1861C : PLift (certOK3 1553 [1861, 2113, 12681, 86221, 4572, 381, 3328630977] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1861 : certOK3 1553 [1861, 2113, 12681, 86221, 4572, 381, 3328630977] = true := ok1553_1861C.down
private def ok1553_1867C : PLift (certOK3 1553 [1867, 2110, 12640, 85393, 4578, 381, 3339351183] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1867 : certOK3 1553 [1867, 2110, 12640, 85393, 4578, 381, 3339351183] = true := ok1553_1867C.down
private def ok1553_1871C : PLift (certOK3 1553 [1871, 2109, 12613, 84847, 4582, 382, 3346497987, 4578] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1871 : certOK3 1553 [1871, 2109, 12613, 84847, 4582, 382, 3346497987, 4578] = true := ok1553_1871C.down
private def ok1553_1873C : PLift (certOK3 1553 [1873, 2108, 12600, 84576, 4584, 382, 3350071389, 4578] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1873 : certOK3 1553 [1873, 2108, 12600, 84576, 4584, 382, 3350071389, 4578] = true := ok1553_1873C.down
private def ok1553_1877C : PLift (certOK3 1553 [1877, 2106, 12573, 84037, 4588, 382, 3357218193] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1877 : certOK3 1553 [1877, 2106, 12573, 84037, 4588, 382, 3357218193] = true := ok1553_1877C.down
private def ok1553_1879C : PLift (certOK3 1553 [1879, 2105, 12560, 83769, 4590, 382, 3360791595] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1879 : certOK3 1553 [1879, 2105, 12560, 83769, 4590, 382, 3360791595] = true := ok1553_1879C.down
private def ok1553_1889C : PLift (certOK3 1553 [1889, 2101, 12493, 82447, 4600, 383, 3378658605] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1889 : certOK3 1553 [1889, 2101, 12493, 82447, 4600, 383, 3378658605] = true := ok1553_1889C.down
private def ok1553_1901C : PLift (certOK3 1553 [1901, 2096, 12415, 80897, 4612, 384, 3400099017] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1901 : certOK3 1553 [1901, 2096, 12415, 80897, 4612, 384, 3400099017] = true := ok1553_1901C.down
private def ok1553_1907C : PLift (certOK3 1553 [1907, 2094, 12375, 80137, 4618, 385, 3410819223] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1907 : certOK3 1553 [1907, 2094, 12375, 80137, 4618, 385, 3410819223] = true := ok1553_1907C.down
private def ok1553_1913C : PLift (certOK3 1553 [1913, 2091, 12337, 79386, 4624, 385, 3421539429] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1913 : certOK3 1553 [1913, 2091, 12337, 79386, 4624, 385, 3421539429] = true := ok1553_1913C.down
private def ok1553_1931C : PLift (certOK3 1553 [1931, 2084, 12222, 77189, 4642, 387, 3453700047] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1931 : certOK3 1553 [1931, 2084, 12222, 77189, 4642, 387, 3453700047] = true := ok1553_1931C.down
private def ok1553_1933C : PLift (certOK3 1553 [1933, 2084, 12209, 76950, 4644, 387, 3457273449] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1933 : certOK3 1553 [1933, 2084, 12209, 76950, 4644, 387, 3457273449] = true := ok1553_1933C.down
private def ok1553_1949C : PLift (certOK3 1553 [1949, 2077, 12109, 75072, 5817, 485, 3485860665] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1949 : certOK3 1553 [1949, 2077, 12109, 75072, 5817, 485, 3485860665] = true := ok1553_1949C.down
private def ok1553_1951C : PLift (certOK3 1553 [1951, 2077, 12097, 74842, 5817, 485, 3489434067] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1951 : certOK3 1553 [1951, 2077, 12097, 74842, 5817, 485, 3489434067] = true := ok1553_1951C.down
private def ok1553_1973C : PLift (certOK3 1553 [1973, 2068, 11962, 72368, 1158, 96, 3528741489] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1973 : certOK3 1553 [1973, 2068, 11962, 72368, 1158, 96, 3528741489] = true := ok1553_1973C.down
private def ok1553_1979C : PLift (certOK3 1553 [1979, 2066, 11925, 71713, 1158, 96, 3539461695] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1979 : certOK3 1553 [1979, 2066, 11925, 71713, 1158, 96, 3539461695] = true := ok1553_1979C.down
private def ok1553_1987C : PLift (certOK3 1553 [1987, 2063, 11878, 70851, 1158, 96, 3553755303] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1987 : certOK3 1553 [1987, 2063, 11878, 70851, 1158, 96, 3553755303] = true := ok1553_1987C.down
private def ok1553_1993C : PLift (certOK3 1553 [1993, 2061, 11842, 70214, 1158, 96, 3564475509] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1993 : certOK3 1553 [1993, 2061, 11842, 70214, 1158, 96, 3564475509] = true := ok1553_1993C.down
private def ok1553_1997C : PLift (certOK3 1553 [1997, 2060, 11818, 69793, 1158, 96, 3571622313] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1997 : certOK3 1553 [1997, 2060, 11818, 69793, 1158, 96, 3571622313] = true := ok1553_1997C.down
private def ok1553_1999C : PLift (certOK3 1553 [1999, 2059, 11806, 69584, 1158, 96, 3575195715] = true) := ⟨by decide +kernel⟩
private lemma ok1553_1999 : certOK3 1553 [1999, 2059, 11806, 69584, 1158, 96, 3575195715] = true := ok1553_1999C.down
private def ok1553_2003C : PLift (certOK3 1553 [2003, 2058, 11783, 69168, 1158, 96, 3582342519] = true) := ⟨by decide +kernel⟩
private lemma ok1553_2003 : certOK3 1553 [2003, 2058, 11783, 69168, 1158, 96, 3582342519] = true := ok1553_2003C.down
private def ok1553_2011C : PLift (certOK3 1553 [2011, 2055, 11736, 68347, 1158, 96, 3596636127] = true) := ⟨by decide +kernel⟩
private lemma ok1553_2011 : certOK3 1553 [2011, 2055, 11736, 68347, 1158, 96, 3596636127] = true := ok1553_2011C.down
private def ok1553_2017C : PLift (certOK3 1553 [2017, 2053, 11701, 67739, 1158, 96, 3607356333] = true) := ⟨by decide +kernel⟩
private lemma ok1553_2017 : certOK3 1553 [2017, 2053, 11701, 67739, 1158, 96, 3607356333] = true := ok1553_2017C.down
private def ok1553_2027C : PLift (certOK3 1553 [2027, 2049, 11643, 66743, 1158, 96, 3625223343] = true) := ⟨by decide +kernel⟩
private lemma ok1553_2027 : certOK3 1553 [2027, 2049, 11643, 66743, 1158, 96, 3625223343] = true := ok1553_2027C.down
private def ok1553_2029C : PLift (certOK3 1553 [2029, 2049, 11632, 66546, 1158, 96, 3628796745] = true) := ⟨by decide +kernel⟩
private lemma ok1553_2029 : certOK3 1553 [2029, 2049, 11632, 66546, 1158, 96, 3628796745] = true := ok1553_2029C.down
private def ok1553_2039C : PLift (certOK3 1553 [2039, 2045, 11575, 65572, 1158, 96, 3646663755] = true) := ⟨by decide +kernel⟩
private lemma ok1553_2039 : certOK3 1553 [2039, 2045, 11575, 65572, 1158, 96, 3646663755] = true := ok1553_2039C.down

private def window1553C : PLift (windowOK4 1553 1555 2042 [1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] = true) := ⟨by decide +kernel⟩

private lemma chain1553 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1553,1,false)] (1553 + 2) 4 (10^21) := by
  refine linkG4 window1553C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1553_1559, boxG3 ok1553_1567, boxG3 ok1553_1571, boxG3 ok1553_1579, boxG3 ok1553_1583, boxG3 ok1553_1597, boxG3 ok1553_1601, boxG3 ok1553_1607, boxG3 ok1553_1609, boxG3 ok1553_1613, boxG3 ok1553_1619, boxG3 ok1553_1621, boxG3 ok1553_1627, boxG3 ok1553_1637, boxG3 ok1553_1657, boxG3 ok1553_1663, boxG3 ok1553_1667, boxG3 ok1553_1669, boxG3 ok1553_1693, boxG3 ok1553_1697, boxG3 ok1553_1699, boxG3 ok1553_1709, boxG3 ok1553_1721, boxG3 ok1553_1723, boxG3 ok1553_1733, boxG3 ok1553_1741, boxG3 ok1553_1747, boxG3 ok1553_1753, boxG3 ok1553_1759, boxG3 ok1553_1777, boxG3 ok1553_1783, boxG3 ok1553_1787, boxG3 ok1553_1789, boxG3 ok1553_1801, boxG3 ok1553_1811, boxG3 ok1553_1823, boxG3 ok1553_1831, boxG3 ok1553_1847, boxG3 ok1553_1861, boxG3 ok1553_1867, boxG3 ok1553_1871, boxG3 ok1553_1873, boxG3 ok1553_1877, boxG3 ok1553_1879, boxG3 ok1553_1889, boxG3 ok1553_1901, boxG3 ok1553_1907, boxG3 ok1553_1913, boxG3 ok1553_1931, boxG3 ok1553_1933, boxG3 ok1553_1949, boxG3 ok1553_1951, boxG3 ok1553_1973, boxG3 ok1553_1979, boxG3 ok1553_1987, boxG3 ok1553_1993, boxG3 ok1553_1997, boxG3 ok1553_1999, boxG3 ok1553_2003, boxG3 ok1553_2011, boxG3 ok1553_2017, boxG3 ok1553_2027, boxG3 ok1553_2029, boxG3 ok1553_2039]

private def ok1559_1567C : PLift (certOK3 1559 [1567, 2270, 15030, 143782, 4284, 357, 2814157605] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1567 : certOK3 1559 [1567, 2270, 15030, 143782, 4284, 357, 2814157605] = true := ok1559_1567C.down
private def ok1559_1571C : PLift (certOK3 1559 [1571, 2268, 14992, 142688, 4288, 357, 2821331985] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1571 : certOK3 1559 [1571, 2268, 14992, 142688, 4288, 357, 2821331985] = true := ok1559_1571C.down
private def ok1559_1579C : PLift (certOK3 1559 [1579, 2262, 14916, 140533, 4296, 358, 2835680745, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1579 : certOK3 1559 [1579, 2262, 14916, 140533, 4296, 358, 2835680745, 4290] = true := ok1559_1579C.down
private def ok1559_1583C : PLift (certOK3 1559 [1583, 2259, 14878, 139472, 4300, 358, 2842855125] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1583 : certOK3 1559 [1583, 2259, 14878, 139472, 4300, 358, 2842855125] = true := ok1559_1583C.down
private def ok1559_1597C : PLift (certOK3 1559 [1597, 2250, 14748, 135840, 4314, 359, 2867965455] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1597 : certOK3 1559 [1597, 2250, 14748, 135840, 4314, 359, 2867965455] = true := ok1559_1597C.down
private def ok1559_1601C : PLift (certOK3 1559 [1601, 2247, 14711, 134826, 4318, 360, 2875139835] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1601 : certOK3 1559 [1601, 2247, 14711, 134826, 4318, 360, 2875139835] = true := ok1559_1601C.down
private def ok1559_1607C : PLift (certOK3 1559 [1607, 2243, 14656, 133323, 4324, 360, 2885901405] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1607 : certOK3 1559 [1607, 2243, 14656, 133323, 4324, 360, 2885901405] = true := ok1559_1607C.down
private def ok1559_1609C : PLift (certOK3 1559 [1609, 2242, 14638, 132827, 4326, 360, 2889488595] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1609 : certOK3 1559 [1609, 2242, 14638, 132827, 4326, 360, 2889488595] = true := ok1559_1609C.down
private def ok1559_1613C : PLift (certOK3 1559 [1613, 2240, 14601, 131843, 4330, 361, 2896662975] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1613 : certOK3 1559 [1613, 2240, 14601, 131843, 4330, 361, 2896662975] = true := ok1559_1613C.down
private def ok1559_1619C : PLift (certOK3 1559 [1619, 2236, 14547, 130384, 4336, 361, 2907424545] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1619 : certOK3 1559 [1619, 2236, 14547, 130384, 4336, 361, 2907424545] = true := ok1559_1619C.down
private def ok1559_1621C : PLift (certOK3 1559 [1621, 2234, 14529, 129903, 4338, 361, 2911011735] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1621 : certOK3 1559 [1621, 2234, 14529, 129903, 4338, 361, 2911011735] = true := ok1559_1621C.down
private def ok1559_1627C : PLift (certOK3 1559 [1627, 2231, 14476, 128473, 4344, 362, 2921773305] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1627 : certOK3 1559 [1627, 2231, 14476, 128473, 4344, 362, 2921773305] = true := ok1559_1627C.down
private def ok1559_1637C : PLift (certOK3 1559 [1637, 2224, 14388, 126136, 4354, 363, 2939709255] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1637 : certOK3 1559 [1637, 2224, 14388, 126136, 4354, 363, 2939709255] = true := ok1559_1637C.down
private def ok1559_1657C : PLift (certOK3 1559 [1657, 2212, 14214, 121628, 4374, 364, 2975581155] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1657 : certOK3 1559 [1657, 2212, 14214, 121628, 4374, 364, 2975581155] = true := ok1559_1657C.down
private def ok1559_1663C : PLift (certOK3 1559 [1663, 2209, 14163, 120318, 4380, 365, 2986342725] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1663 : certOK3 1559 [1663, 2209, 14163, 120318, 4380, 365, 2986342725] = true := ok1559_1663C.down
private def ok1559_1667C : PLift (certOK3 1559 [1667, 2206, 14129, 119455, 4384, 365, 2993517105] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1667 : certOK3 1559 [1667, 2206, 14129, 119455, 4384, 365, 2993517105] = true := ok1559_1667C.down
private def ok1559_1669C : PLift (certOK3 1559 [1669, 2205, 14112, 119027, 4386, 365, 2997104295] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1669 : certOK3 1559 [1669, 2205, 14112, 119027, 4386, 365, 2997104295] = true := ok1559_1669C.down
private def ok1559_1693C : PLift (certOK3 1559 [1693, 2192, 13912, 114042, 4410, 367, 3040150575] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1693 : certOK3 1559 [1693, 2192, 13912, 114042, 4410, 367, 3040150575] = true := ok1559_1693C.down
private def ok1559_1697C : PLift (certOK3 1559 [1697, 2189, 13879, 113239, 4414, 368, 3047324955] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1697 : certOK3 1559 [1697, 2189, 13879, 113239, 4414, 368, 3047324955] = true := ok1559_1697C.down
private def ok1559_1699C : PLift (certOK3 1559 [1699, 2188, 13863, 112840, 4416, 368, 3050912145] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1699 : certOK3 1559 [1699, 2188, 13863, 112840, 4416, 368, 3050912145] = true := ok1559_1699C.down
private def ok1559_1709C : PLift (certOK3 1559 [1709, 2183, 13782, 110873, 4426, 369, 3068848095] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1709 : certOK3 1559 [1709, 2183, 13782, 110873, 4426, 369, 3068848095] = true := ok1559_1709C.down
private def ok1559_1721C : PLift (certOK3 1559 [1721, 2176, 13686, 108572, 4438, 370, 3090371235] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1721 : certOK3 1559 [1721, 2176, 13686, 108572, 4438, 370, 3090371235] = true := ok1559_1721C.down
private def ok1559_1723C : PLift (certOK3 1559 [1723, 2175, 13670, 108195, 4440, 370, 3093958425] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1723 : certOK3 1559 [1723, 2175, 13670, 108195, 4440, 370, 3093958425] = true := ok1559_1723C.down
private def ok1559_1733C : PLift (certOK3 1559 [1733, 2170, 13591, 106335, 4450, 371, 3111894375] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1733 : certOK3 1559 [1733, 2170, 13591, 106335, 4450, 371, 3111894375] = true := ok1559_1733C.down
private def ok1559_1741C : PLift (certOK3 1559 [1741, 2166, 13529, 104878, 4458, 371, 3126243135] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1741 : certOK3 1559 [1741, 2166, 13529, 104878, 4458, 371, 3126243135] = true := ok1559_1741C.down
private def ok1559_1747C : PLift (certOK3 1559 [1747, 2163, 13482, 103802, 4464, 372, 3137004705] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1747 : certOK3 1559 [1747, 2163, 13482, 103802, 4464, 372, 3137004705] = true := ok1559_1747C.down
private def ok1559_1753C : PLift (certOK3 1559 [1753, 2160, 13436, 102741, 4470, 372, 3147766275] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1753 : certOK3 1559 [1753, 2160, 13436, 102741, 4470, 372, 3147766275] = true := ok1559_1753C.down
private def ok1559_1759C : PLift (certOK3 1559 [1759, 2157, 13390, 101694, 4476, 373, 3158527845] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1759 : certOK3 1559 [1759, 2157, 13390, 101694, 4476, 373, 3158527845] = true := ok1559_1759C.down
private def ok1559_1777C : PLift (certOK3 1559 [1777, 2148, 13255, 98639, 4494, 374, 3190812555] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1777 : certOK3 1559 [1777, 2148, 13255, 98639, 4494, 374, 3190812555] = true := ok1559_1777C.down
private def ok1559_1783C : PLift (certOK3 1559 [1783, 2145, 13210, 97647, 4500, 375, 3201574125] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1783 : certOK3 1559 [1783, 2145, 13210, 97647, 4500, 375, 3201574125] = true := ok1559_1783C.down
private def ok1559_1787C : PLift (certOK3 1559 [1787, 2143, 13181, 96994, 4504, 375, 3208748505] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1787 : certOK3 1559 [1787, 2143, 13181, 96994, 4504, 375, 3208748505] = true := ok1559_1787C.down
private def ok1559_1789C : PLift (certOK3 1559 [1789, 2142, 13166, 96669, 4506, 375, 3212335695] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1789 : certOK3 1559 [1789, 2142, 13166, 96669, 4506, 375, 3212335695] = true := ok1559_1789C.down
private def ok1559_1801C : PLift (certOK3 1559 [1801, 2136, 13078, 94752, 4518, 376, 3233858835] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1801 : certOK3 1559 [1801, 2136, 13078, 94752, 4518, 376, 3233858835] = true := ok1559_1801C.down
private def ok1559_1811C : PLift (certOK3 1559 [1811, 2131, 13006, 93193, 4528, 377, 3251794785] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1811 : certOK3 1559 [1811, 2131, 13006, 93193, 4528, 377, 3251794785] = true := ok1559_1811C.down
private def ok1559_1823C : PLift (certOK3 1559 [1823, 2126, 12920, 91366, 4540, 378, 3273317925] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1823 : certOK3 1559 [1823, 2126, 12920, 91366, 4540, 378, 3273317925] = true := ok1559_1823C.down
private def ok1559_1831C : PLift (certOK3 1559 [1831, 2122, 12864, 90175, 4548, 379, 3287666685] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1831 : certOK3 1559 [1831, 2122, 12864, 90175, 4548, 379, 3287666685] = true := ok1559_1831C.down
private def ok1559_1847C : PLift (certOK3 1559 [1847, 2115, 12753, 87855, 4564, 380, 3316364205] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1847 : certOK3 1559 [1847, 2115, 12753, 87855, 4564, 380, 3316364205] = true := ok1559_1847C.down
private def ok1559_1861C : PLift (certOK3 1559 [1861, 2109, 12657, 85889, 4578, 381, 3341474535] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1861 : certOK3 1559 [1861, 2109, 12657, 85889, 4578, 381, 3341474535] = true := ok1559_1861C.down
private def ok1559_1867C : PLift (certOK3 1559 [1867, 2107, 12616, 85064, 4584, 382, 3352236105] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1867 : certOK3 1559 [1867, 2107, 12616, 85064, 4584, 382, 3352236105] = true := ok1559_1867C.down
private def ok1559_1871C : PLift (certOK3 1559 [1871, 2105, 12589, 84520, 4588, 382, 3359410485] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1871 : certOK3 1559 [1871, 2105, 12589, 84520, 4588, 382, 3359410485] = true := ok1559_1871C.down
private def ok1559_1873C : PLift (certOK3 1559 [1873, 2104, 12576, 84250, 4590, 382, 3362997675] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1873 : certOK3 1559 [1873, 2104, 12576, 84250, 4590, 382, 3362997675] = true := ok1559_1873C.down
private def ok1559_1877C : PLift (certOK3 1559 [1877, 2102, 12549, 83713, 4594, 383, 3370172055] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1877 : certOK3 1559 [1877, 2102, 12549, 83713, 4594, 383, 3370172055] = true := ok1559_1877C.down
private def ok1559_1879C : PLift (certOK3 1559 [1879, 2102, 12536, 83447, 4596, 383, 3373759245] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1879 : certOK3 1559 [1879, 2102, 12536, 83447, 4596, 383, 3373759245] = true := ok1559_1879C.down
private def ok1559_1889C : PLift (certOK3 1559 [1889, 2097, 12469, 82130, 4606, 384, 3391695195] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1889 : certOK3 1559 [1889, 2097, 12469, 82130, 4606, 384, 3391695195] = true := ok1559_1889C.down
private def ok1559_1901C : PLift (certOK3 1559 [1901, 2093, 12391, 80586, 4618, 385, 3413218335] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1901 : certOK3 1559 [1901, 2093, 12391, 80586, 4618, 385, 3413218335] = true := ok1559_1901C.down
private def ok1559_1907C : PLift (certOK3 1559 [1907, 2090, 12352, 79828, 4624, 385, 3423979905] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1907 : certOK3 1559 [1907, 2090, 12352, 79828, 4624, 385, 3423979905] = true := ok1559_1907C.down
private def ok1559_1913C : PLift (certOK3 1559 [1913, 2088, 12313, 79080, 4630, 386, 3434741475] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1913 : certOK3 1559 [1913, 2088, 12313, 79080, 4630, 386, 3434741475] = true := ok1559_1913C.down
private def ok1559_1931C : PLift (certOK3 1559 [1931, 2081, 12198, 76892, 4648, 387, 3467026185] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1931 : certOK3 1559 [1931, 2081, 12198, 76892, 4648, 387, 3467026185] = true := ok1559_1931C.down
private def ok1559_1933C : PLift (certOK3 1559 [1933, 2080, 12186, 76654, 4650, 387, 3470613375] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1933 : certOK3 1559 [1933, 2080, 12186, 76654, 4650, 387, 3470613375] = true := ok1559_1933C.down
private def ok1559_1949C : PLift (certOK3 1559 [1949, 2074, 12086, 74783, 5835, 486, 3499310895] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1949 : certOK3 1559 [1949, 2074, 12086, 74783, 5835, 486, 3499310895] = true := ok1559_1949C.down
private def ok1559_1951C : PLift (certOK3 1559 [1951, 2073, 12073, 74554, 5835, 486, 3502898085] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1951 : certOK3 1559 [1951, 2073, 12073, 74554, 5835, 486, 3502898085] = true := ok1559_1951C.down
private def ok1559_1973C : PLift (certOK3 1559 [1973, 2065, 11939, 72090, 5835, 486, 3542357175] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1973 : certOK3 1559 [1973, 2065, 11939, 72090, 5835, 486, 3542357175] = true := ok1559_1973C.down
private def ok1559_1979C : PLift (certOK3 1559 [1979, 2063, 11903, 71437, 1158, 96, 3553118745] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1979 : certOK3 1559 [1979, 2063, 11903, 71437, 1158, 96, 3553118745] = true := ok1559_1979C.down
private def ok1559_1987C : PLift (certOK3 1559 [1987, 2060, 11855, 70578, 1158, 96, 3567467505] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1987 : certOK3 1559 [1987, 2060, 11855, 70578, 1158, 96, 3567467505] = true := ok1559_1987C.down
private def ok1559_1993C : PLift (certOK3 1559 [1993, 2058, 11819, 69943, 1158, 96, 3578229075] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1993 : certOK3 1559 [1993, 2058, 11819, 69943, 1158, 96, 3578229075] = true := ok1559_1993C.down
private def ok1559_1997C : PLift (certOK3 1559 [1997, 2056, 11795, 69524, 1158, 96, 3585403455] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1997 : certOK3 1559 [1997, 2056, 11795, 69524, 1158, 96, 3585403455] = true := ok1559_1997C.down
private def ok1559_1999C : PLift (certOK3 1559 [1999, 2056, 11784, 69316, 1158, 96, 3588990645] = true) := ⟨by decide +kernel⟩
private lemma ok1559_1999 : certOK3 1559 [1999, 2056, 11784, 69316, 1158, 96, 3588990645] = true := ok1559_1999C.down
private def ok1559_2003C : PLift (certOK3 1559 [2003, 2054, 11760, 68902, 1158, 96, 3596165025] = true) := ⟨by decide +kernel⟩
private lemma ok1559_2003 : certOK3 1559 [2003, 2054, 11760, 68902, 1158, 96, 3596165025] = true := ok1559_2003C.down
private def ok1559_2011C : PLift (certOK3 1559 [2011, 2051, 11713, 68084, 1158, 96, 3610513785] = true) := ⟨by decide +kernel⟩
private lemma ok1559_2011 : certOK3 1559 [2011, 2051, 11713, 68084, 1158, 96, 3610513785] = true := ok1559_2011C.down
private def ok1559_2017C : PLift (certOK3 1559 [2017, 2049, 11678, 67479, 1158, 96, 3621275355] = true) := ⟨by decide +kernel⟩
private lemma ok1559_2017 : certOK3 1559 [2017, 2049, 11678, 67479, 1158, 96, 3621275355] = true := ok1559_2017C.down
private def ok1559_2027C : PLift (certOK3 1559 [2027, 2046, 11621, 66486, 1158, 96, 3639211305] = true) := ⟨by decide +kernel⟩
private lemma ok1559_2027 : certOK3 1559 [2027, 2046, 11621, 66486, 1158, 96, 3639211305] = true := ok1559_2027C.down
private def ok1559_2029C : PLift (certOK3 1559 [2029, 2045, 11609, 66290, 1158, 96, 3642798495] = true) := ⟨by decide +kernel⟩
private lemma ok1559_2029 : certOK3 1559 [2029, 2045, 11609, 66290, 1158, 96, 3642798495] = true := ok1559_2029C.down
private def ok1559_2039C : PLift (certOK3 1559 [2039, 2042, 11552, 65320, 1158, 96, 3660734445] = true) := ⟨by decide +kernel⟩
private lemma ok1559_2039 : certOK3 1559 [2039, 2042, 11552, 65320, 1158, 96, 3660734445] = true := ok1559_2039C.down

private def window1559C : PLift (windowOK4 1559 1561 2040 [1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] = true) := ⟨by decide +kernel⟩

private lemma chain1559 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1559,1,false)] (1559 + 2) 4 (10^21) := by
  refine linkG4 window1559C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1559_1567, boxG3 ok1559_1571, boxG3 ok1559_1579, boxG3 ok1559_1583, boxG3 ok1559_1597, boxG3 ok1559_1601, boxG3 ok1559_1607, boxG3 ok1559_1609, boxG3 ok1559_1613, boxG3 ok1559_1619, boxG3 ok1559_1621, boxG3 ok1559_1627, boxG3 ok1559_1637, boxG3 ok1559_1657, boxG3 ok1559_1663, boxG3 ok1559_1667, boxG3 ok1559_1669, boxG3 ok1559_1693, boxG3 ok1559_1697, boxG3 ok1559_1699, boxG3 ok1559_1709, boxG3 ok1559_1721, boxG3 ok1559_1723, boxG3 ok1559_1733, boxG3 ok1559_1741, boxG3 ok1559_1747, boxG3 ok1559_1753, boxG3 ok1559_1759, boxG3 ok1559_1777, boxG3 ok1559_1783, boxG3 ok1559_1787, boxG3 ok1559_1789, boxG3 ok1559_1801, boxG3 ok1559_1811, boxG3 ok1559_1823, boxG3 ok1559_1831, boxG3 ok1559_1847, boxG3 ok1559_1861, boxG3 ok1559_1867, boxG3 ok1559_1871, boxG3 ok1559_1873, boxG3 ok1559_1877, boxG3 ok1559_1879, boxG3 ok1559_1889, boxG3 ok1559_1901, boxG3 ok1559_1907, boxG3 ok1559_1913, boxG3 ok1559_1931, boxG3 ok1559_1933, boxG3 ok1559_1949, boxG3 ok1559_1951, boxG3 ok1559_1973, boxG3 ok1559_1979, boxG3 ok1559_1987, boxG3 ok1559_1993, boxG3 ok1559_1997, boxG3 ok1559_1999, boxG3 ok1559_2003, boxG3 ok1559_2011, boxG3 ok1559_2017, boxG3 ok1559_2027, boxG3 ok1559_2029, boxG3 ok1559_2039]

private def ok1567_1571C : PLift (certOK3 1567 [1571, 2262, 14953, 141960, 4296, 358, 2835791049] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1571 : certOK3 1567 [1571, 2262, 14953, 141960, 4296, 358, 2835791049] = true := ok1567_1571C.down
private def ok1567_1579C : PLift (certOK3 1567 [1579, 2257, 14878, 139816, 4304, 359, 2850213345] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1579 : certOK3 1567 [1579, 2257, 14878, 139816, 4304, 359, 2850213345] = true := ok1567_1579C.down
private def ok1567_1583C : PLift (certOK3 1567 [1583, 2254, 14840, 138760, 4308, 359, 2857424493] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1583 : certOK3 1567 [1583, 2254, 14840, 138760, 4308, 359, 2857424493] = true := ok1567_1583C.down
private def ok1567_1597C : PLift (certOK3 1567 [1597, 2244, 14710, 135147, 4322, 360, 2882663511] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1597 : certOK3 1567 [1597, 2244, 14710, 135147, 4322, 360, 2882663511] = true := ok1567_1597C.down
private def ok1567_1601C : PLift (certOK3 1567 [1601, 2242, 14673, 134138, 4326, 360, 2889874659] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1601 : certOK3 1567 [1601, 2242, 14673, 134138, 4326, 360, 2889874659] = true := ok1567_1601C.down
private def ok1567_1607C : PLift (certOK3 1567 [1607, 2238, 14619, 132643, 4332, 361, 2900691381, 4326] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1607 : certOK3 1567 [1607, 2238, 14619, 132643, 4332, 361, 2900691381, 4326] = true := ok1567_1607C.down
private def ok1567_1609C : PLift (certOK3 1567 [1609, 2237, 14600, 132149, 4334, 361, 2904296955] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1609 : certOK3 1567 [1609, 2237, 14600, 132149, 4334, 361, 2904296955] = true := ok1567_1609C.down
private def ok1567_1613C : PLift (certOK3 1567 [1613, 2234, 14564, 131170, 4338, 361, 2911508103] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1613 : certOK3 1567 [1613, 2234, 14564, 131170, 4338, 361, 2911508103] = true := ok1567_1613C.down
private def ok1567_1619C : PLift (certOK3 1567 [1619, 2230, 14510, 129719, 4344, 362, 2922324825] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1619 : certOK3 1567 [1619, 2230, 14510, 129719, 4344, 362, 2922324825] = true := ok1567_1619C.down
private def ok1567_1621C : PLift (certOK3 1567 [1621, 2229, 14492, 129240, 4346, 362, 2925930399] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1621 : certOK3 1567 [1621, 2229, 14492, 129240, 4346, 362, 2925930399] = true := ok1567_1621C.down
private def ok1567_1627C : PLift (certOK3 1567 [1627, 2225, 14439, 127817, 4352, 363, 2936747121] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1627 : certOK3 1567 [1627, 2225, 14439, 127817, 4352, 363, 2936747121] = true := ok1567_1627C.down
private def ok1567_1637C : PLift (certOK3 1567 [1637, 2219, 14351, 125492, 4362, 363, 2954774991] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1637 : certOK3 1567 [1637, 2219, 14351, 125492, 4362, 363, 2954774991] = true := ok1567_1637C.down
private def ok1567_1657C : PLift (certOK3 1567 [1657, 2207, 14178, 121007, 4382, 365, 2990830731] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1657 : certOK3 1567 [1657, 2207, 14178, 121007, 4382, 365, 2990830731] = true := ok1567_1657C.down
private def ok1567_1663C : PLift (certOK3 1567 [1663, 2203, 14127, 119704, 4388, 366, 3001647453] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1663 : certOK3 1567 [1663, 2203, 14127, 119704, 4388, 366, 3001647453] = true := ok1567_1663C.down
private def ok1567_1667C : PLift (certOK3 1567 [1667, 2201, 14093, 118845, 4392, 366, 3008858601] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1667 : certOK3 1567 [1667, 2201, 14093, 118845, 4392, 366, 3008858601] = true := ok1567_1667C.down
private def ok1567_1669C : PLift (certOK3 1567 [1669, 2200, 14076, 118419, 4394, 366, 3012464175] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1669 : certOK3 1567 [1669, 2200, 14076, 118419, 4394, 366, 3012464175] = true := ok1567_1669C.down
private def ok1567_1693C : PLift (certOK3 1567 [1693, 2186, 13876, 113460, 4418, 368, 3055731063] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1693 : certOK3 1567 [1693, 2186, 13876, 113460, 4418, 368, 3055731063] = true := ok1567_1693C.down
private def ok1567_1697C : PLift (certOK3 1567 [1697, 2184, 13844, 112660, 4422, 368, 3062942211] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1697 : certOK3 1567 [1697, 2184, 13844, 112660, 4422, 368, 3062942211] = true := ok1567_1697C.down
private def ok1567_1699C : PLift (certOK3 1567 [1699, 2183, 13827, 112264, 4424, 369, 3066547785] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1699 : certOK3 1567 [1699, 2183, 13827, 112264, 4424, 369, 3066547785] = true := ok1567_1699C.down
private def ok1567_1709C : PLift (certOK3 1567 [1709, 2177, 13747, 110307, 4434, 369, 3084575655] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1709 : certOK3 1567 [1709, 2177, 13747, 110307, 4434, 369, 3084575655] = true := ok1567_1709C.down
private def ok1567_1721C : PLift (certOK3 1567 [1721, 2171, 13651, 108018, 4446, 370, 3106209099] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1721 : certOK3 1567 [1721, 2171, 13651, 108018, 4446, 370, 3106209099] = true := ok1567_1721C.down
private def ok1567_1723C : PLift (certOK3 1567 [1723, 2170, 13635, 107643, 4448, 371, 3109814673] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1723 : certOK3 1567 [1723, 2170, 13635, 107643, 4448, 371, 3109814673] = true := ok1567_1723C.down
private def ok1567_1733C : PLift (certOK3 1567 [1733, 2165, 13556, 105792, 4458, 371, 3127842543] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1733 : certOK3 1567 [1733, 2165, 13556, 105792, 4458, 371, 3127842543] = true := ok1567_1733C.down
private def ok1567_1741C : PLift (certOK3 1567 [1741, 2161, 13494, 104342, 4466, 372, 3142264839] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1741 : certOK3 1567 [1741, 2161, 13494, 104342, 4466, 372, 3142264839] = true := ok1567_1741C.down
private def ok1567_1747C : PLift (certOK3 1567 [1747, 2158, 13448, 103272, 4472, 373, 3153081561] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1747 : certOK3 1567 [1747, 2158, 13448, 103272, 4472, 373, 3153081561] = true := ok1567_1747C.down
private def ok1567_1753C : PLift (certOK3 1567 [1753, 2154, 13402, 102216, 4478, 373, 3163898283] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1753 : certOK3 1567 [1753, 2154, 13402, 102216, 4478, 373, 3163898283] = true := ok1567_1753C.down
private def ok1567_1759C : PLift (certOK3 1567 [1759, 2151, 13356, 101175, 4484, 374, 3174715005] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1759 : certOK3 1567 [1759, 2151, 13356, 101175, 4484, 374, 3174715005] = true := ok1567_1759C.down
private def ok1567_1777C : PLift (certOK3 1567 [1777, 2143, 13221, 98135, 4502, 375, 3207165171, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1777 : certOK3 1567 [1777, 2143, 13221, 98135, 4502, 375, 3207165171, 4494] = true := ok1567_1777C.down
private def ok1567_1783C : PLift (certOK3 1567 [1783, 2140, 13176, 97149, 4508, 376, 3217981893] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1783 : certOK3 1567 [1783, 2140, 13176, 97149, 4508, 376, 3217981893] = true := ok1567_1783C.down
private def ok1567_1787C : PLift (certOK3 1567 [1787, 2138, 13147, 96499, 4512, 376, 3225193041] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1787 : certOK3 1567 [1787, 2138, 13147, 96499, 4512, 376, 3225193041] = true := ok1567_1787C.down
private def ok1567_1789C : PLift (certOK3 1567 [1789, 2137, 13132, 96176, 4514, 376, 3228798615] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1789 : certOK3 1567 [1789, 2137, 13132, 96176, 4514, 376, 3228798615] = true := ok1567_1789C.down
private def ok1567_1801C : PLift (certOK3 1567 [1801, 2131, 13045, 94268, 4526, 377, 3250432059] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1801 : certOK3 1567 [1801, 2131, 13045, 94268, 4526, 377, 3250432059] = true := ok1567_1801C.down
private def ok1567_1811C : PLift (certOK3 1567 [1811, 2127, 12973, 92717, 4536, 378, 3268459929] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1811 : certOK3 1567 [1811, 2127, 12973, 92717, 4536, 378, 3268459929] = true := ok1567_1811C.down
private def ok1567_1823C : PLift (certOK3 1567 [1823, 2121, 12887, 90900, 4548, 379, 3290093373] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1823 : certOK3 1567 [1823, 2121, 12887, 90900, 4548, 379, 3290093373] = true := ok1567_1823C.down
private def ok1567_1831C : PLift (certOK3 1567 [1831, 2117, 12831, 89715, 4556, 380, 3304515669] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1831 : certOK3 1567 [1831, 2117, 12831, 89715, 4556, 380, 3304515669] = true := ok1567_1831C.down
private def ok1567_1847C : PLift (certOK3 1567 [1847, 2110, 12720, 87406, 4572, 381, 3333360261] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1847 : certOK3 1567 [1847, 2110, 12720, 87406, 4572, 381, 3333360261] = true := ok1567_1847C.down
private def ok1567_1861C : PLift (certOK3 1567 [1861, 2104, 12624, 85450, 4586, 382, 3358599279, 4578] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1861 : certOK3 1567 [1861, 2104, 12624, 85450, 4586, 382, 3358599279, 4578] = true := ok1567_1861C.down
private def ok1567_1867C : PLift (certOK3 1567 [1867, 2102, 12584, 84630, 4592, 383, 3369416001] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1867 : certOK3 1567 [1867, 2102, 12584, 84630, 4592, 383, 3369416001] = true := ok1567_1867C.down
private def ok1567_1871C : PLift (certOK3 1567 [1871, 2100, 12557, 84089, 4596, 383, 3376627149] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1871 : certOK3 1567 [1871, 2100, 12557, 84089, 4596, 383, 3376627149] = true := ok1567_1871C.down
private def ok1567_1873C : PLift (certOK3 1567 [1873, 2099, 12544, 83820, 4598, 383, 3380232723] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1873 : certOK3 1567 [1873, 2099, 12544, 83820, 4598, 383, 3380232723] = true := ok1567_1873C.down
private def ok1567_1877C : PLift (certOK3 1567 [1877, 2098, 12517, 83286, 4602, 383, 3387443871] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1877 : certOK3 1567 [1877, 2098, 12517, 83286, 4602, 383, 3387443871] = true := ok1567_1877C.down
private def ok1567_1879C : PLift (certOK3 1567 [1879, 2097, 12504, 83021, 4604, 384, 3391049445] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1879 : certOK3 1567 [1879, 2097, 12504, 83021, 4604, 384, 3391049445] = true := ok1567_1879C.down
private def ok1567_1889C : PLift (certOK3 1567 [1889, 2093, 12437, 81710, 4614, 384, 3409077315] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1889 : certOK3 1567 [1889, 2093, 12437, 81710, 4614, 384, 3409077315] = true := ok1567_1889C.down
private def ok1567_1901C : PLift (certOK3 1567 [1901, 2088, 12359, 80174, 4626, 385, 3430710759] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1901 : certOK3 1567 [1901, 2088, 12359, 80174, 4626, 385, 3430710759] = true := ok1567_1901C.down
private def ok1567_1907C : PLift (certOK3 1567 [1907, 2085, 12320, 79421, 4632, 386, 3441527481] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1907 : certOK3 1567 [1907, 2085, 12320, 79421, 4632, 386, 3441527481] = true := ok1567_1907C.down
private def ok1567_1913C : PLift (certOK3 1567 [1913, 2083, 12281, 78677, 4638, 386, 3452344203] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1913 : certOK3 1567 [1913, 2083, 12281, 78677, 4638, 386, 3452344203] = true := ok1567_1913C.down
private def ok1567_1931C : PLift (certOK3 1567 [1931, 2076, 12167, 76499, 4656, 388, 3484794369] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1931 : certOK3 1567 [1931, 2076, 12167, 76499, 4656, 388, 3484794369] = true := ok1567_1931C.down
private def ok1567_1933C : PLift (certOK3 1567 [1933, 2075, 12154, 76262, 4658, 388, 3488399943] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1933 : certOK3 1567 [1933, 2075, 12154, 76262, 4658, 388, 3488399943] = true := ok1567_1933C.down
private def ok1567_1949C : PLift (certOK3 1567 [1949, 2069, 12055, 74401, 4674, 389, 3517244535] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1949 : certOK3 1567 [1949, 2069, 12055, 74401, 4674, 389, 3517244535] = true := ok1567_1949C.down
private def ok1567_1951C : PLift (certOK3 1567 [1951, 2068, 12042, 74173, 5856, 488, 3520850109] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1951 : certOK3 1567 [1951, 2068, 12042, 74173, 5856, 488, 3520850109] = true := ok1567_1951C.down
private def ok1567_1973C : PLift (certOK3 1567 [1973, 2060, 11908, 71722, 5859, 488, 3560511423] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1973 : certOK3 1567 [1973, 2060, 11908, 71722, 5859, 488, 3560511423] = true := ok1567_1973C.down
private def ok1567_1979C : PLift (certOK3 1567 [1979, 2058, 11872, 71072, 5859, 488, 3571328145] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1979 : certOK3 1567 [1979, 2058, 11872, 71072, 5859, 488, 3571328145] = true := ok1567_1979C.down
private def ok1567_1987C : PLift (certOK3 1567 [1987, 2055, 11824, 70218, 1158, 96, 3585750441] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1987 : certOK3 1567 [1987, 2055, 11824, 70218, 1158, 96, 3585750441] = true := ok1567_1987C.down
private def ok1567_1993C : PLift (certOK3 1567 [1993, 2053, 11789, 69586, 1158, 96, 3596567163] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1993 : certOK3 1567 [1993, 2053, 11789, 69586, 1158, 96, 3596567163] = true := ok1567_1993C.down
private def ok1567_1997C : PLift (certOK3 1567 [1997, 2052, 11765, 69169, 1158, 96, 3603778311] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1997 : certOK3 1567 [1997, 2052, 11765, 69169, 1158, 96, 3603778311] = true := ok1567_1997C.down
private def ok1567_1999C : PLift (certOK3 1567 [1999, 2051, 11753, 68962, 1158, 96, 3607383885] = true) := ⟨by decide +kernel⟩
private lemma ok1567_1999 : certOK3 1567 [1999, 2051, 11753, 68962, 1158, 96, 3607383885] = true := ok1567_1999C.down
private def ok1567_2003C : PLift (certOK3 1567 [2003, 2050, 11730, 68550, 1158, 96, 3614595033] = true) := ⟨by decide +kernel⟩
private lemma ok1567_2003 : certOK3 1567 [2003, 2050, 11730, 68550, 1158, 96, 3614595033] = true := ok1567_2003C.down
private def ok1567_2011C : PLift (certOK3 1567 [2011, 2047, 11683, 67736, 1158, 96, 3629017329] = true) := ⟨by decide +kernel⟩
private lemma ok1567_2011 : certOK3 1567 [2011, 2047, 11683, 67736, 1158, 96, 3629017329] = true := ok1567_2011C.down
private def ok1567_2017C : PLift (certOK3 1567 [2017, 2045, 11649, 67134, 1158, 96, 3639834051] = true) := ⟨by decide +kernel⟩
private lemma ok1567_2017 : certOK3 1567 [2017, 2045, 11649, 67134, 1158, 96, 3639834051] = true := ok1567_2017C.down
private def ok1567_2027C : PLift (certOK3 1567 [2027, 2041, 11591, 66146, 1158, 96, 3657861921] = true) := ⟨by decide +kernel⟩
private lemma ok1567_2027 : certOK3 1567 [2027, 2041, 11591, 66146, 1158, 96, 3657861921] = true := ok1567_2027C.down
private def ok1567_2029C : PLift (certOK3 1567 [2029, 2041, 11580, 65951, 1158, 96, 3661467495] = true) := ⟨by decide +kernel⟩
private lemma ok1567_2029 : certOK3 1567 [2029, 2041, 11580, 65951, 1158, 96, 3661467495] = true := ok1567_2029C.down

private def window1567C : PLift (windowOK4 1567 1569 2036 [1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029] = true) := ⟨by decide +kernel⟩

private lemma chain1567 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1567,1,false)] (1567 + 2) 4 (10^21) := by
  refine linkG4 window1567C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1567_1571, boxG3 ok1567_1579, boxG3 ok1567_1583, boxG3 ok1567_1597, boxG3 ok1567_1601, boxG3 ok1567_1607, boxG3 ok1567_1609, boxG3 ok1567_1613, boxG3 ok1567_1619, boxG3 ok1567_1621, boxG3 ok1567_1627, boxG3 ok1567_1637, boxG3 ok1567_1657, boxG3 ok1567_1663, boxG3 ok1567_1667, boxG3 ok1567_1669, boxG3 ok1567_1693, boxG3 ok1567_1697, boxG3 ok1567_1699, boxG3 ok1567_1709, boxG3 ok1567_1721, boxG3 ok1567_1723, boxG3 ok1567_1733, boxG3 ok1567_1741, boxG3 ok1567_1747, boxG3 ok1567_1753, boxG3 ok1567_1759, boxG3 ok1567_1777, boxG3 ok1567_1783, boxG3 ok1567_1787, boxG3 ok1567_1789, boxG3 ok1567_1801, boxG3 ok1567_1811, boxG3 ok1567_1823, boxG3 ok1567_1831, boxG3 ok1567_1847, boxG3 ok1567_1861, boxG3 ok1567_1867, boxG3 ok1567_1871, boxG3 ok1567_1873, boxG3 ok1567_1877, boxG3 ok1567_1879, boxG3 ok1567_1889, boxG3 ok1567_1901, boxG3 ok1567_1907, boxG3 ok1567_1913, boxG3 ok1567_1931, boxG3 ok1567_1933, boxG3 ok1567_1949, boxG3 ok1567_1951, boxG3 ok1567_1973, boxG3 ok1567_1979, boxG3 ok1567_1987, boxG3 ok1567_1993, boxG3 ok1567_1997, boxG3 ok1567_1999, boxG3 ok1567_2003, boxG3 ok1567_2011, boxG3 ok1567_2017, boxG3 ok1567_2027, boxG3 ok1567_2029]

private def ok1571_1579C : PLift (certOK3 1571 [1579, 2254, 14859, 139460, 4308, 359, 2857479645] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1579 : certOK3 1571 [1579, 2254, 14859, 139460, 4308, 359, 2857479645] = true := ok1571_1579C.down
private def ok1571_1583C : PLift (certOK3 1571 [1583, 2251, 14821, 138406, 4312, 359, 2864709177] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1583 : certOK3 1571 [1583, 2251, 14821, 138406, 4312, 359, 2864709177] = true := ok1571_1583C.down
private def ok1571_1597C : PLift (certOK3 1571 [1597, 2242, 14691, 134803, 4326, 360, 2890012539] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1597 : certOK3 1571 [1597, 2242, 14691, 134803, 4326, 360, 2890012539] = true := ok1571_1597C.down
private def ok1571_1601C : PLift (certOK3 1571 [1601, 2239, 14655, 133796, 4330, 361, 2897242071, 4326] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1601 : certOK3 1571 [1601, 2239, 14655, 133796, 4330, 361, 2897242071, 4326] = true := ok1571_1601C.down
private def ok1571_1607C : PLift (certOK3 1571 [1607, 2235, 14600, 132305, 4336, 361, 2908086369] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1607 : certOK3 1571 [1607, 2235, 14600, 132305, 4336, 361, 2908086369] = true := ok1571_1607C.down
private def ok1571_1609C : PLift (certOK3 1571 [1609, 2234, 14582, 131813, 4338, 361, 2911701135] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1609 : certOK3 1571 [1609, 2234, 14582, 131813, 4338, 361, 2911701135] = true := ok1571_1609C.down
private def ok1571_1613C : PLift (certOK3 1571 [1613, 2231, 14546, 130836, 4342, 362, 2918930667] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1613 : certOK3 1571 [1613, 2231, 14546, 130836, 4342, 362, 2918930667] = true := ok1571_1613C.down
private def ok1571_1619C : PLift (certOK3 1571 [1619, 2228, 14492, 129388, 4348, 362, 2929774965] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1619 : certOK3 1571 [1619, 2228, 14492, 129388, 4348, 362, 2929774965] = true := ok1571_1619C.down
private def ok1571_1621C : PLift (certOK3 1571 [1621, 2226, 14474, 128911, 4350, 362, 2933389731] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1621 : certOK3 1571 [1621, 2226, 14474, 128911, 4350, 362, 2933389731] = true := ok1571_1621C.down
private def ok1571_1627C : PLift (certOK3 1571 [1627, 2223, 14421, 127491, 4356, 363, 2944234029] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1627 : certOK3 1571 [1627, 2223, 14421, 127491, 4356, 363, 2944234029] = true := ok1571_1627C.down
private def ok1571_1637C : PLift (certOK3 1571 [1637, 2216, 14333, 125172, 4366, 364, 2962307859] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1637 : certOK3 1571 [1637, 2216, 14333, 125172, 4366, 364, 2962307859] = true := ok1571_1637C.down
private def ok1571_1657C : PLift (certOK3 1571 [1657, 2204, 14160, 120699, 4386, 365, 2998455519] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1657 : certOK3 1571 [1657, 2204, 14160, 120699, 4386, 365, 2998455519] = true := ok1571_1657C.down
private def ok1571_1663C : PLift (certOK3 1571 [1663, 2201, 14109, 119399, 4392, 366, 3009299817, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1663 : certOK3 1571 [1663, 2201, 14109, 119399, 4392, 366, 3009299817, 4386] = true := ok1571_1663C.down
private def ok1571_1667C : PLift (certOK3 1571 [1667, 2198, 14075, 118543, 4396, 366, 3016529349] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1667 : certOK3 1571 [1667, 2198, 14075, 118543, 4396, 366, 3016529349] = true := ok1571_1667C.down
private def ok1571_1669C : PLift (certOK3 1571 [1669, 2197, 14058, 118118, 4398, 366, 3020144115] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1669 : certOK3 1571 [1669, 2197, 14058, 118118, 4398, 366, 3020144115] = true := ok1571_1669C.down
private def ok1571_1693C : PLift (certOK3 1571 [1693, 2184, 13859, 113171, 4422, 368, 3063521307] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1693 : certOK3 1571 [1693, 2184, 13859, 113171, 4422, 368, 3063521307] = true := ok1571_1693C.down
private def ok1571_1697C : PLift (certOK3 1571 [1697, 2181, 13826, 112374, 4426, 369, 3070750839, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1697 : certOK3 1571 [1697, 2181, 13826, 112374, 4426, 369, 3070750839, 4422] = true := ok1571_1697C.down
private def ok1571_1699C : PLift (certOK3 1571 [1699, 2180, 13810, 111978, 4428, 369, 3074365605] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1699 : certOK3 1571 [1699, 2180, 13810, 111978, 4428, 369, 3074365605] = true := ok1571_1699C.down
private def ok1571_1709C : PLift (certOK3 1571 [1709, 2175, 13729, 110026, 4438, 370, 3092439435] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1709 : certOK3 1571 [1709, 2175, 13729, 110026, 4438, 370, 3092439435] = true := ok1571_1709C.down
private def ok1571_1721C : PLift (certOK3 1571 [1721, 2168, 13633, 107743, 4450, 371, 3114128031] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1721 : certOK3 1571 [1721, 2168, 13633, 107743, 4450, 371, 3114128031] = true := ok1571_1721C.down
private def ok1571_1723C : PLift (certOK3 1571 [1723, 2167, 13618, 107369, 4452, 371, 3117742797] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1723 : certOK3 1571 [1723, 2167, 13618, 107369, 4452, 371, 3117742797] = true := ok1571_1723C.down
private def ok1571_1733C : PLift (certOK3 1571 [1733, 2162, 13539, 105523, 4462, 372, 3135816627, 4458] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1733 : certOK3 1571 [1733, 2162, 13539, 105523, 4462, 372, 3135816627, 4458] = true := ok1571_1733C.down
private def ok1571_1741C : PLift (certOK3 1571 [1741, 2158, 13477, 104076, 4470, 372, 3150275691] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1741 : certOK3 1571 [1741, 2158, 13477, 104076, 4470, 372, 3150275691] = true := ok1571_1741C.down
private def ok1571_1747C : PLift (certOK3 1571 [1747, 2155, 13431, 103009, 4476, 373, 3161119989, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1747 : certOK3 1571 [1747, 2155, 13431, 103009, 4476, 373, 3161119989, 4470] = true := ok1571_1747C.down
private def ok1571_1753C : PLift (certOK3 1571 [1753, 2152, 13385, 101956, 4482, 373, 3171964287] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1753 : certOK3 1571 [1753, 2152, 13385, 101956, 4482, 373, 3171964287] = true := ok1571_1753C.down
private def ok1571_1759C : PLift (certOK3 1571 [1759, 2149, 13339, 100917, 4488, 374, 3182808585] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1759 : certOK3 1571 [1759, 2149, 13339, 100917, 4488, 374, 3182808585] = true := ok1571_1759C.down
private def ok1571_1777C : PLift (certOK3 1571 [1777, 2140, 13204, 97885, 4506, 375, 3215341479] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1777 : certOK3 1571 [1777, 2140, 13204, 97885, 4506, 375, 3215341479] = true := ok1571_1777C.down
private def ok1571_1783C : PLift (certOK3 1571 [1783, 2137, 13160, 96901, 4512, 376, 3226185777, 4506] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1783 : certOK3 1571 [1783, 2137, 13160, 96901, 4512, 376, 3226185777, 4506] = true := ok1571_1783C.down
private def ok1571_1787C : PLift (certOK3 1571 [1787, 2135, 13130, 96253, 4516, 376, 3233415309] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1787 : certOK3 1571 [1787, 2135, 13130, 96253, 4516, 376, 3233415309] = true := ok1571_1787C.down
private def ok1571_1789C : PLift (certOK3 1571 [1789, 2134, 13115, 95931, 4518, 376, 3237030075] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1789 : certOK3 1571 [1789, 2134, 13115, 95931, 4518, 376, 3237030075] = true := ok1571_1789C.down
private def ok1571_1801C : PLift (certOK3 1571 [1801, 2129, 13028, 94028, 4530, 377, 3258718671] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1801 : certOK3 1571 [1801, 2129, 13028, 94028, 4530, 377, 3258718671] = true := ok1571_1801C.down
private def ok1571_1811C : PLift (certOK3 1571 [1811, 2124, 12956, 92481, 4540, 378, 3276792501] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1811 : certOK3 1571 [1811, 2124, 12956, 92481, 4540, 378, 3276792501] = true := ok1571_1811C.down
private def ok1571_1823C : PLift (certOK3 1571 [1823, 2119, 12871, 90668, 4552, 379, 3298481097] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1823 : certOK3 1571 [1823, 2119, 12871, 90668, 4552, 379, 3298481097] = true := ok1571_1823C.down
private def ok1571_1831C : PLift (certOK3 1571 [1831, 2115, 12815, 89486, 4560, 380, 3312940161] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1831 : certOK3 1571 [1831, 2115, 12815, 89486, 4560, 380, 3312940161] = true := ok1571_1831C.down
private def ok1571_1847C : PLift (certOK3 1571 [1847, 2108, 12704, 87183, 4576, 381, 3341858289] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1847 : certOK3 1571 [1847, 2108, 12704, 87183, 4576, 381, 3341858289] = true := ok1571_1847C.down
private def ok1571_1861C : PLift (certOK3 1571 [1861, 2102, 12608, 85233, 4590, 382, 3367161651] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1861 : certOK3 1571 [1861, 2102, 12608, 85233, 4590, 382, 3367161651] = true := ok1571_1861C.down
private def ok1571_1867C : PLift (certOK3 1571 [1867, 2099, 12568, 84414, 4596, 383, 3378005949] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1867 : certOK3 1571 [1867, 2099, 12568, 84414, 4596, 383, 3378005949] = true := ok1571_1867C.down
private def ok1571_1871C : PLift (certOK3 1571 [1871, 2098, 12541, 83875, 4600, 383, 3385235481] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1871 : certOK3 1571 [1871, 2098, 12541, 83875, 4600, 383, 3385235481] = true := ok1571_1871C.down
private def ok1571_1873C : PLift (certOK3 1571 [1873, 2097, 12528, 83607, 4602, 383, 3388850247] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1873 : certOK3 1571 [1873, 2097, 12528, 83607, 4602, 383, 3388850247] = true := ok1571_1873C.down
private def ok1571_1877C : PLift (certOK3 1571 [1877, 2095, 12501, 83074, 4606, 384, 3396079779, 4602] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1877 : certOK3 1571 [1877, 2095, 12501, 83074, 4606, 384, 3396079779, 4602] = true := ok1571_1877C.down
private def ok1571_1879C : PLift (certOK3 1571 [1879, 2094, 12488, 82809, 4608, 384, 3399694545] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1879 : certOK3 1571 [1879, 2094, 12488, 82809, 4608, 384, 3399694545] = true := ok1571_1879C.down
private def ok1571_1889C : PLift (certOK3 1571 [1889, 2090, 12422, 81502, 4618, 385, 3417768375] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1889 : certOK3 1571 [1889, 2090, 12422, 81502, 4618, 385, 3417768375] = true := ok1571_1889C.down
private def ok1571_1901C : PLift (certOK3 1571 [1901, 2085, 12343, 79970, 4630, 386, 3439456971] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1901 : certOK3 1571 [1901, 2085, 12343, 79970, 4630, 386, 3439456971] = true := ok1571_1901C.down
private def ok1571_1907C : PLift (certOK3 1571 [1907, 2083, 12304, 79219, 4636, 386, 3450301269] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1907 : certOK3 1571 [1907, 2083, 12304, 79219, 4636, 386, 3450301269] = true := ok1571_1907C.down
private def ok1571_1913C : PLift (certOK3 1571 [1913, 2081, 12266, 78476, 4642, 387, 3461145567] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1913 : certOK3 1571 [1913, 2081, 12266, 78476, 4642, 387, 3461145567] = true := ok1571_1913C.down
private def ok1571_1931C : PLift (certOK3 1571 [1931, 2074, 12152, 76304, 4660, 388, 3493678461] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1931 : certOK3 1571 [1931, 2074, 12152, 76304, 4660, 388, 3493678461] = true := ok1571_1931C.down
private def ok1571_1933C : PLift (certOK3 1571 [1933, 2073, 12139, 76068, 4662, 388, 3497293227] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1933 : certOK3 1571 [1933, 2073, 12139, 76068, 4662, 388, 3497293227] = true := ok1571_1933C.down
private def ok1571_1949C : PLift (certOK3 1571 [1949, 2067, 12039, 74212, 4678, 390, 3526211355] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1949 : certOK3 1571 [1949, 2067, 12039, 74212, 4678, 390, 3526211355] = true := ok1571_1949C.down
private def ok1571_1951C : PLift (certOK3 1571 [1951, 2066, 12027, 73984, 4680, 390, 3529826121, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1951 : certOK3 1571 [1951, 2066, 12027, 73984, 4680, 390, 3529826121, 4674] = true := ok1571_1951C.down
private def ok1571_1973C : PLift (certOK3 1571 [1973, 2058, 11893, 71539, 5871, 489, 3569588547] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1973 : certOK3 1571 [1973, 2058, 11893, 71539, 5871, 489, 3569588547] = true := ok1571_1973C.down
private def ok1571_1979C : PLift (certOK3 1571 [1979, 2056, 11857, 70891, 5871, 489, 3580432845] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1979 : certOK3 1571 [1979, 2056, 11857, 70891, 5871, 489, 3580432845] = true := ok1571_1979C.down
private def ok1571_1987C : PLift (certOK3 1571 [1987, 2053, 11809, 70039, 5871, 489, 3594891909] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1987 : certOK3 1571 [1987, 2053, 11809, 70039, 5871, 489, 3594891909] = true := ok1571_1987C.down
private def ok1571_1993C : PLift (certOK3 1571 [1993, 2051, 11774, 69409, 5871, 489, 3605736207] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1993 : certOK3 1571 [1993, 2051, 11774, 69409, 5871, 489, 3605736207] = true := ok1571_1993C.down
private def ok1571_1997C : PLift (certOK3 1571 [1997, 2049, 11750, 68993, 5871, 489, 3612965739] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1997 : certOK3 1571 [1997, 2049, 11750, 68993, 5871, 489, 3612965739] = true := ok1571_1997C.down
private def ok1571_1999C : PLift (certOK3 1571 [1999, 2049, 11738, 68787, 1158, 96, 3616580505] = true) := ⟨by decide +kernel⟩
private lemma ok1571_1999 : certOK3 1571 [1999, 2049, 11738, 68787, 1158, 96, 3616580505] = true := ok1571_1999C.down
private def ok1571_2003C : PLift (certOK3 1571 [2003, 2047, 11715, 68376, 1158, 96, 3623810037] = true) := ⟨by decide +kernel⟩
private lemma ok1571_2003 : certOK3 1571 [2003, 2047, 11715, 68376, 1158, 96, 3623810037] = true := ok1571_2003C.down
private def ok1571_2011C : PLift (certOK3 1571 [2011, 2044, 11668, 67564, 1158, 96, 3638269101] = true) := ⟨by decide +kernel⟩
private lemma ok1571_2011 : certOK3 1571 [2011, 2044, 11668, 67564, 1158, 96, 3638269101] = true := ok1571_2011C.down
private def ok1571_2017C : PLift (certOK3 1571 [2017, 2042, 11634, 66963, 1158, 96, 3649113399] = true) := ⟨by decide +kernel⟩
private lemma ok1571_2017 : certOK3 1571 [2017, 2042, 11634, 66963, 1158, 96, 3649113399] = true := ok1571_2017C.down
private def ok1571_2027C : PLift (certOK3 1571 [2027, 2039, 11576, 65978, 1158, 96, 3667187229] = true) := ⟨by decide +kernel⟩
private lemma ok1571_2027 : certOK3 1571 [2027, 2039, 11576, 65978, 1158, 96, 3667187229] = true := ok1571_2027C.down
private def ok1571_2029C : PLift (certOK3 1571 [2029, 2038, 11565, 65783, 1158, 96, 3670801995] = true) := ⟨by decide +kernel⟩
private lemma ok1571_2029 : certOK3 1571 [2029, 2038, 11565, 65783, 1158, 96, 3670801995] = true := ok1571_2029C.down

private def window1571C : PLift (windowOK4 1571 1573 2035 [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029] = true) := ⟨by decide +kernel⟩

private lemma chain1571 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1571,1,false)] (1571 + 2) 4 (10^21) := by
  refine linkG4 window1571C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1571_1579, boxG3 ok1571_1583, boxG3 ok1571_1597, boxG3 ok1571_1601, boxG3 ok1571_1607, boxG3 ok1571_1609, boxG3 ok1571_1613, boxG3 ok1571_1619, boxG3 ok1571_1621, boxG3 ok1571_1627, boxG3 ok1571_1637, boxG3 ok1571_1657, boxG3 ok1571_1663, boxG3 ok1571_1667, boxG3 ok1571_1669, boxG3 ok1571_1693, boxG3 ok1571_1697, boxG3 ok1571_1699, boxG3 ok1571_1709, boxG3 ok1571_1721, boxG3 ok1571_1723, boxG3 ok1571_1733, boxG3 ok1571_1741, boxG3 ok1571_1747, boxG3 ok1571_1753, boxG3 ok1571_1759, boxG3 ok1571_1777, boxG3 ok1571_1783, boxG3 ok1571_1787, boxG3 ok1571_1789, boxG3 ok1571_1801, boxG3 ok1571_1811, boxG3 ok1571_1823, boxG3 ok1571_1831, boxG3 ok1571_1847, boxG3 ok1571_1861, boxG3 ok1571_1867, boxG3 ok1571_1871, boxG3 ok1571_1873, boxG3 ok1571_1877, boxG3 ok1571_1879, boxG3 ok1571_1889, boxG3 ok1571_1901, boxG3 ok1571_1907, boxG3 ok1571_1913, boxG3 ok1571_1931, boxG3 ok1571_1933, boxG3 ok1571_1949, boxG3 ok1571_1951, boxG3 ok1571_1973, boxG3 ok1571_1979, boxG3 ok1571_1987, boxG3 ok1571_1993, boxG3 ok1571_1997, boxG3 ok1571_1999, boxG3 ok1571_2003, boxG3 ok1571_2011, boxG3 ok1571_2017, boxG3 ok1571_2027, boxG3 ok1571_2029]

private def ok1579_1583C : PLift (certOK3 1579 [1583, 2246, 14784, 137705, 4320, 360, 2879278545] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1583 : certOK3 1579 [1583, 2246, 14784, 137705, 4320, 360, 2879278545] = true := ok1579_1583C.down
private def ok1579_1597C : PLift (certOK3 1579 [1597, 2236, 14654, 134120, 4334, 361, 2904710595] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1597 : certOK3 1579 [1597, 2236, 14654, 134120, 4334, 361, 2904710595] = true := ok1579_1597C.down
private def ok1579_1601C : PLift (certOK3 1579 [1601, 2234, 14617, 133118, 4338, 361, 2911976895] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1601 : certOK3 1579 [1601, 2234, 14617, 133118, 4338, 361, 2911976895] = true := ok1579_1601C.down
private def ok1579_1607C : PLift (certOK3 1579 [1607, 2230, 14563, 131635, 4344, 362, 2922876345] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1607 : certOK3 1579 [1607, 2230, 14563, 131635, 4344, 362, 2922876345] = true := ok1579_1607C.down
private def ok1579_1609C : PLift (certOK3 1579 [1609, 2229, 14545, 131145, 4346, 362, 2926509495] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1609 : certOK3 1579 [1609, 2229, 14545, 131145, 4346, 362, 2926509495] = true := ok1579_1609C.down
private def ok1579_1613C : PLift (certOK3 1579 [1613, 2226, 14509, 130173, 4350, 362, 2933775795] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1613 : certOK3 1579 [1613, 2226, 14509, 130173, 4350, 362, 2933775795] = true := ok1579_1613C.down
private def ok1579_1619C : PLift (certOK3 1579 [1619, 2222, 14455, 128733, 4356, 363, 2944675245, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1619 : certOK3 1579 [1619, 2222, 14455, 128733, 4356, 363, 2944675245, 4350] = true := ok1579_1619C.down
private def ok1579_1621C : PLift (certOK3 1579 [1621, 2221, 14437, 128257, 4358, 363, 2948308395, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1621 : certOK3 1579 [1621, 2221, 14437, 128257, 4358, 363, 2948308395, 4350] = true := ok1579_1621C.down
private def ok1579_1627C : PLift (certOK3 1579 [1627, 2217, 14384, 126845, 4364, 364, 2959207845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1627 : certOK3 1579 [1627, 2217, 14384, 126845, 4364, 364, 2959207845] = true := ok1579_1627C.down
private def ok1579_1637C : PLift (certOK3 1579 [1637, 2211, 14296, 124538, 4374, 364, 2977373595] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1637 : certOK3 1579 [1637, 2211, 14296, 124538, 4374, 364, 2977373595] = true := ok1579_1637C.down
private def ok1579_1657C : PLift (certOK3 1579 [1657, 2199, 14124, 120088, 4394, 366, 3013705095] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1657 : certOK3 1579 [1657, 2199, 14124, 120088, 4394, 366, 3013705095] = true := ok1579_1657C.down
private def ok1579_1663C : PLift (certOK3 1579 [1663, 2196, 14073, 118794, 4400, 367, 3024604545] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1663 : certOK3 1579 [1663, 2196, 14073, 118794, 4400, 367, 3024604545] = true := ok1579_1663C.down
private def ok1579_1667C : PLift (certOK3 1579 [1667, 2193, 14039, 117942, 4404, 367, 3031870845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1667 : certOK3 1579 [1667, 2193, 14039, 117942, 4404, 367, 3031870845] = true := ok1579_1667C.down
private def ok1579_1669C : PLift (certOK3 1579 [1669, 2192, 14022, 117519, 4406, 367, 3035503995] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1669 : certOK3 1579 [1669, 2192, 14022, 117519, 4406, 367, 3035503995] = true := ok1579_1669C.down
private def ok1579_1693C : PLift (certOK3 1579 [1693, 2179, 13824, 112598, 4430, 369, 3079101795] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1693 : certOK3 1579 [1693, 2179, 13824, 112598, 4430, 369, 3079101795] = true := ok1579_1693C.down
private def ok1579_1697C : PLift (certOK3 1579 [1697, 2176, 13791, 111804, 4434, 369, 3086368095] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1697 : certOK3 1579 [1697, 2176, 13791, 111804, 4434, 369, 3086368095] = true := ok1579_1697C.down
private def ok1579_1699C : PLift (certOK3 1579 [1699, 2175, 13775, 111410, 4436, 370, 3090001245] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1699 : certOK3 1579 [1699, 2175, 13775, 111410, 4436, 370, 3090001245] = true := ok1579_1699C.down
private def ok1579_1709C : PLift (certOK3 1579 [1709, 2170, 13694, 109468, 4446, 370, 3108166995] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1709 : certOK3 1579 [1709, 2170, 13694, 109468, 4446, 370, 3108166995] = true := ok1579_1709C.down
private def ok1579_1721C : PLift (certOK3 1579 [1721, 2163, 13599, 107197, 4458, 371, 3129965895] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1721 : certOK3 1579 [1721, 2163, 13599, 107197, 4458, 371, 3129965895] = true := ok1579_1721C.down
private def ok1579_1723C : PLift (certOK3 1579 [1723, 2162, 13583, 106825, 4460, 372, 3133599045] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1723 : certOK3 1579 [1723, 2162, 13583, 106825, 4460, 372, 3133599045] = true := ok1579_1723C.down
private def ok1579_1733C : PLift (certOK3 1579 [1733, 2157, 13505, 104988, 4470, 372, 3151764795] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1733 : certOK3 1579 [1733, 2157, 13505, 104988, 4470, 372, 3151764795] = true := ok1579_1733C.down
private def ok1579_1741C : PLift (certOK3 1579 [1741, 2153, 13443, 103549, 4478, 373, 3166297395, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1741 : certOK3 1579 [1741, 2153, 13443, 103549, 4478, 373, 3166297395, 4470] = true := ok1579_1741C.down
private def ok1579_1747C : PLift (certOK3 1579 [1747, 2150, 13397, 102487, 4484, 374, 3177196845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1747 : certOK3 1579 [1747, 2150, 13397, 102487, 4484, 374, 3177196845] = true := ok1579_1747C.down
private def ok1579_1753C : PLift (certOK3 1579 [1753, 2147, 13351, 101440, 4490, 374, 3188096295] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1753 : certOK3 1579 [1753, 2147, 13351, 101440, 4490, 374, 3188096295] = true := ok1579_1753C.down
private def ok1579_1759C : PLift (certOK3 1579 [1759, 2144, 13305, 100406, 4496, 375, 3198995745] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1759 : certOK3 1579 [1759, 2144, 13305, 100406, 4496, 375, 3198995745] = true := ok1579_1759C.down
private def ok1579_1777C : PLift (certOK3 1579 [1777, 2135, 13171, 97389, 4514, 376, 3231694095] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1777 : certOK3 1579 [1777, 2135, 13171, 97389, 4514, 376, 3231694095] = true := ok1579_1777C.down
private def ok1579_1783C : PLift (certOK3 1579 [1783, 2132, 13126, 96410, 4520, 377, 3242593545] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1783 : certOK3 1579 [1783, 2132, 13126, 96410, 4520, 377, 3242593545] = true := ok1579_1783C.down
private def ok1579_1787C : PLift (certOK3 1579 [1787, 2130, 13097, 95765, 4524, 377, 3249859845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1787 : certOK3 1579 [1787, 2130, 13097, 95765, 4524, 377, 3249859845] = true := ok1579_1787C.down
private def ok1579_1789C : PLift (certOK3 1579 [1789, 2129, 13082, 95445, 4526, 377, 3253492995] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1789 : certOK3 1579 [1789, 2129, 13082, 95445, 4526, 377, 3253492995] = true := ok1579_1789C.down
private def ok1579_1801C : PLift (certOK3 1579 [1801, 2124, 12995, 93552, 4538, 378, 3275291895, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1801 : certOK3 1579 [1801, 2124, 12995, 93552, 4538, 378, 3275291895, 4530] = true := ok1579_1801C.down
private def ok1579_1811C : PLift (certOK3 1579 [1811, 2119, 12923, 92012, 4548, 379, 3293457645] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1811 : certOK3 1579 [1811, 2119, 12923, 92012, 4548, 379, 3293457645] = true := ok1579_1811C.down
private def ok1579_1823C : PLift (certOK3 1579 [1823, 2114, 12838, 90209, 4560, 380, 3315256545] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1823 : certOK3 1579 [1823, 2114, 12838, 90209, 4560, 380, 3315256545] = true := ok1579_1823C.down
private def ok1579_1831C : PLift (certOK3 1579 [1831, 2110, 12782, 89033, 4568, 381, 3329789145] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1831 : certOK3 1579 [1831, 2110, 12782, 89033, 4568, 381, 3329789145] = true := ok1579_1831C.down
private def ok1579_1847C : PLift (certOK3 1579 [1847, 2103, 12672, 86742, 4584, 382, 3358854345] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1847 : certOK3 1579 [1847, 2103, 12672, 86742, 4584, 382, 3358854345] = true := ok1579_1847C.down
private def ok1579_1861C : PLift (certOK3 1579 [1861, 2097, 12576, 84801, 4598, 383, 3384286395] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1861 : certOK3 1579 [1861, 2097, 12576, 84801, 4598, 383, 3384286395] = true := ok1579_1861C.down
private def ok1579_1867C : PLift (certOK3 1579 [1867, 2095, 12536, 83987, 4604, 384, 3395185845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1867 : certOK3 1579 [1867, 2095, 12536, 83987, 4604, 384, 3395185845] = true := ok1579_1867C.down
private def ok1579_1871C : PLift (certOK3 1579 [1871, 2093, 12509, 83450, 4608, 384, 3402452145] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1871 : certOK3 1579 [1871, 2093, 12509, 83450, 4608, 384, 3402452145] = true := ok1579_1871C.down
private def ok1579_1873C : PLift (certOK3 1579 [1873, 2092, 12496, 83183, 4610, 384, 3406085295] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1873 : certOK3 1579 [1873, 2092, 12496, 83183, 4610, 384, 3406085295] = true := ok1579_1873C.down
private def ok1579_1877C : PLift (certOK3 1579 [1877, 2091, 12469, 82653, 4614, 384, 3413351595] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1877 : certOK3 1579 [1877, 2091, 12469, 82653, 4614, 384, 3413351595] = true := ok1579_1877C.down
private def ok1579_1879C : PLift (certOK3 1579 [1879, 2090, 12456, 82390, 4616, 385, 3416984745] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1879 : certOK3 1579 [1879, 2090, 12456, 82390, 4616, 385, 3416984745] = true := ok1579_1879C.down
private def ok1579_1889C : PLift (certOK3 1579 [1889, 2086, 12390, 81089, 4626, 385, 3435150495] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1889 : certOK3 1579 [1889, 2086, 12390, 81089, 4626, 385, 3435150495] = true := ok1579_1889C.down
private def ok1579_1901C : PLift (certOK3 1579 [1901, 2081, 12312, 79565, 4638, 386, 3456949395] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1901 : certOK3 1579 [1901, 2081, 12312, 79565, 4638, 386, 3456949395] = true := ok1579_1901C.down
private def ok1579_1907C : PLift (certOK3 1579 [1907, 2078, 12273, 78817, 4644, 387, 3467848845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1907 : certOK3 1579 [1907, 2078, 12273, 78817, 4644, 387, 3467848845] = true := ok1579_1907C.down
private def ok1579_1913C : PLift (certOK3 1579 [1913, 2076, 12235, 78079, 4650, 387, 3478748295] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1913 : certOK3 1579 [1913, 2076, 12235, 78079, 4650, 387, 3478748295] = true := ok1579_1913C.down
private def ok1579_1931C : PLift (certOK3 1579 [1931, 2069, 12121, 75918, 4668, 389, 3511446645] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1931 : certOK3 1579 [1931, 2069, 12121, 75918, 4668, 389, 3511446645] = true := ok1579_1931C.down
private def ok1579_1933C : PLift (certOK3 1579 [1933, 2068, 12108, 75683, 4670, 389, 3515079795] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1933 : certOK3 1579 [1933, 2068, 12108, 75683, 4670, 389, 3515079795] = true := ok1579_1933C.down
private def ok1579_1949C : PLift (certOK3 1579 [1949, 2062, 12009, 73836, 4686, 390, 3544144995] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1949 : certOK3 1579 [1949, 2062, 12009, 73836, 4686, 390, 3544144995] = true := ok1579_1949C.down
private def ok1579_1951C : PLift (certOK3 1579 [1951, 2061, 11997, 73609, 4688, 391, 3547778145] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1951 : certOK3 1579 [1951, 2061, 11997, 73609, 4688, 391, 3547778145] = true := ok1579_1951C.down
private def ok1579_1973C : PLift (certOK3 1579 [1973, 2053, 11863, 71177, 5895, 491, 3587742795] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1973 : certOK3 1579 [1973, 2053, 11863, 71177, 5895, 491, 3587742795] = true := ok1579_1973C.down
private def ok1579_1979C : PLift (certOK3 1579 [1979, 2051, 11827, 70532, 5895, 491, 3598642245] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1979 : certOK3 1579 [1979, 2051, 11827, 70532, 5895, 491, 3598642245] = true := ok1579_1979C.down
private def ok1579_1987C : PLift (certOK3 1579 [1987, 2048, 11779, 69684, 5895, 491, 3613174845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1987 : certOK3 1579 [1987, 2048, 11779, 69684, 5895, 491, 3613174845] = true := ok1579_1987C.down
private def ok1579_1993C : PLift (certOK3 1579 [1993, 2046, 11744, 69057, 5895, 491, 3624074295] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1993 : certOK3 1579 [1993, 2046, 11744, 69057, 5895, 491, 3624074295] = true := ok1579_1993C.down
private def ok1579_1997C : PLift (certOK3 1579 [1997, 2045, 11720, 68644, 5895, 491, 3631340595] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1997 : certOK3 1579 [1997, 2045, 11720, 68644, 5895, 491, 3631340595] = true := ok1579_1997C.down
private def ok1579_1999C : PLift (certOK3 1579 [1999, 2044, 11709, 68438, 5895, 491, 3634973745] = true) := ⟨by decide +kernel⟩
private lemma ok1579_1999 : certOK3 1579 [1999, 2044, 11709, 68438, 5895, 491, 3634973745] = true := ok1579_1999C.down
private def ok1579_2003C : PLift (certOK3 1579 [2003, 2043, 11685, 68029, 5895, 491, 3642240045] = true) := ⟨by decide +kernel⟩
private lemma ok1579_2003 : certOK3 1579 [2003, 2043, 11685, 68029, 5895, 491, 3642240045] = true := ok1579_2003C.down
private def ok1579_2011C : PLift (certOK3 1579 [2011, 2040, 11639, 67222, 1158, 96, 3656772645] = true) := ⟨by decide +kernel⟩
private lemma ok1579_2011 : certOK3 1579 [2011, 2040, 11639, 67222, 1158, 96, 3656772645] = true := ok1579_2011C.down
private def ok1579_2017C : PLift (certOK3 1579 [2017, 2038, 11604, 66624, 1158, 96, 3667672095] = true) := ⟨by decide +kernel⟩
private lemma ok1579_2017 : certOK3 1579 [2017, 2038, 11604, 66624, 1158, 96, 3667672095] = true := ok1579_2017C.down
private def ok1579_2027C : PLift (certOK3 1579 [2027, 2035, 11547, 65644, 1158, 96, 3685837845] = true) := ⟨by decide +kernel⟩
private lemma ok1579_2027 : certOK3 1579 [2027, 2035, 11547, 65644, 1158, 96, 3685837845] = true := ok1579_2027C.down
private def ok1579_2029C : PLift (certOK3 1579 [2029, 2034, 11536, 65450, 1158, 96, 3689470995] = true) := ⟨by decide +kernel⟩
private lemma ok1579_2029 : certOK3 1579 [2029, 2034, 11536, 65450, 1158, 96, 3689470995] = true := ok1579_2029C.down

private def window1579C : PLift (windowOK4 1579 1581 2031 [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029] = true) := ⟨by decide +kernel⟩

private lemma chain1579 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1579,1,false)] (1579 + 2) 4 (10^21) := by
  refine linkG4 window1579C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1579_1583, boxG3 ok1579_1597, boxG3 ok1579_1601, boxG3 ok1579_1607, boxG3 ok1579_1609, boxG3 ok1579_1613, boxG3 ok1579_1619, boxG3 ok1579_1621, boxG3 ok1579_1627, boxG3 ok1579_1637, boxG3 ok1579_1657, boxG3 ok1579_1663, boxG3 ok1579_1667, boxG3 ok1579_1669, boxG3 ok1579_1693, boxG3 ok1579_1697, boxG3 ok1579_1699, boxG3 ok1579_1709, boxG3 ok1579_1721, boxG3 ok1579_1723, boxG3 ok1579_1733, boxG3 ok1579_1741, boxG3 ok1579_1747, boxG3 ok1579_1753, boxG3 ok1579_1759, boxG3 ok1579_1777, boxG3 ok1579_1783, boxG3 ok1579_1787, boxG3 ok1579_1789, boxG3 ok1579_1801, boxG3 ok1579_1811, boxG3 ok1579_1823, boxG3 ok1579_1831, boxG3 ok1579_1847, boxG3 ok1579_1861, boxG3 ok1579_1867, boxG3 ok1579_1871, boxG3 ok1579_1873, boxG3 ok1579_1877, boxG3 ok1579_1879, boxG3 ok1579_1889, boxG3 ok1579_1901, boxG3 ok1579_1907, boxG3 ok1579_1913, boxG3 ok1579_1931, boxG3 ok1579_1933, boxG3 ok1579_1949, boxG3 ok1579_1951, boxG3 ok1579_1973, boxG3 ok1579_1979, boxG3 ok1579_1987, boxG3 ok1579_1993, boxG3 ok1579_1997, boxG3 ok1579_1999, boxG3 ok1579_2003, boxG3 ok1579_2011, boxG3 ok1579_2017, boxG3 ok1579_2027, boxG3 ok1579_2029]

private def ok1583_1597C : PLift (certOK3 1583 [1597, 2234, 14635, 133781, 4338, 361, 2912059623] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1597 : certOK3 1583 [1597, 2234, 14635, 133781, 4338, 361, 2912059623] = true := ok1583_1597C.down
private def ok1583_1601C : PLift (certOK3 1583 [1601, 2231, 14599, 132782, 4342, 362, 2919344307] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1601 : certOK3 1583 [1601, 2231, 14599, 132782, 4342, 362, 2919344307] = true := ok1583_1601C.down
private def ok1583_1607C : PLift (certOK3 1583 [1607, 2227, 14544, 131302, 4348, 362, 2930271333] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1607 : certOK3 1583 [1607, 2227, 14544, 131302, 4348, 362, 2930271333] = true := ok1583_1607C.down
private def ok1583_1609C : PLift (certOK3 1583 [1609, 2226, 14526, 130814, 4350, 362, 2933913675] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1609 : certOK3 1583 [1609, 2226, 14526, 130814, 4350, 362, 2933913675] = true := ok1583_1609C.down
private def ok1583_1613C : PLift (certOK3 1583 [1613, 2223, 14490, 129844, 4354, 363, 2941198359] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1613 : certOK3 1583 [1613, 2223, 14490, 129844, 4354, 363, 2941198359] = true := ok1583_1613C.down
private def ok1583_1619C : PLift (certOK3 1583 [1619, 2220, 14437, 128408, 4360, 363, 2952125385] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1619 : certOK3 1583 [1619, 2220, 14437, 128408, 4360, 363, 2952125385] = true := ok1583_1619C.down
private def ok1583_1621C : PLift (certOK3 1583 [1621, 2218, 14419, 127933, 4362, 363, 2955767727] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1621 : certOK3 1583 [1621, 2218, 14419, 127933, 4362, 363, 2955767727] = true := ok1583_1621C.down
private def ok1583_1627C : PLift (certOK3 1583 [1627, 2215, 14366, 126525, 4368, 364, 2966694753] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1627 : certOK3 1583 [1627, 2215, 14366, 126525, 4368, 364, 2966694753] = true := ok1583_1627C.down
private def ok1583_1637C : PLift (certOK3 1583 [1637, 2208, 14278, 124223, 4378, 365, 2984906463] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1637 : certOK3 1583 [1637, 2208, 14278, 124223, 4378, 365, 2984906463] = true := ok1583_1637C.down
private def ok1583_1657C : PLift (certOK3 1583 [1657, 2197, 14106, 119784, 4398, 366, 3021329883] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1657 : certOK3 1583 [1657, 2197, 14106, 119784, 4398, 366, 3021329883] = true := ok1583_1657C.down
private def ok1583_1663C : PLift (certOK3 1583 [1663, 2193, 14055, 118494, 4404, 367, 3032256909] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1663 : certOK3 1583 [1663, 2193, 14055, 118494, 4404, 367, 3032256909] = true := ok1583_1663C.down
private def ok1583_1667C : PLift (certOK3 1583 [1667, 2191, 14021, 117644, 4408, 367, 3039541593] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1667 : certOK3 1583 [1667, 2191, 14021, 117644, 4408, 367, 3039541593] = true := ok1583_1667C.down
private def ok1583_1669C : PLift (certOK3 1583 [1669, 2190, 14005, 117222, 4410, 367, 3043183935] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1669 : certOK3 1583 [1669, 2190, 14005, 117222, 4410, 367, 3043183935] = true := ok1583_1669C.down
private def ok1583_1693C : PLift (certOK3 1583 [1693, 2176, 13806, 112313, 4434, 369, 3086892039] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1693 : certOK3 1583 [1693, 2176, 13806, 112313, 4434, 369, 3086892039] = true := ok1583_1693C.down
private def ok1583_1697C : PLift (certOK3 1583 [1697, 2174, 13774, 111522, 4438, 370, 3094176723] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1697 : certOK3 1583 [1697, 2174, 13774, 111522, 4438, 370, 3094176723] = true := ok1583_1697C.down
private def ok1583_1699C : PLift (certOK3 1583 [1699, 2173, 13757, 111129, 4440, 370, 3097819065] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1699 : certOK3 1583 [1699, 2173, 13757, 111129, 4440, 370, 3097819065] = true := ok1583_1699C.down
private def ok1583_1709C : PLift (certOK3 1583 [1709, 2167, 13677, 109192, 4450, 371, 3116030775] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1709 : certOK3 1583 [1709, 2167, 13677, 109192, 4450, 371, 3116030775] = true := ok1583_1709C.down
private def ok1583_1721C : PLift (certOK3 1583 [1721, 2161, 13582, 106926, 4462, 372, 3137884827] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1721 : certOK3 1583 [1721, 2161, 13582, 106926, 4462, 372, 3137884827] = true := ok1583_1721C.down
private def ok1583_1723C : PLift (certOK3 1583 [1723, 2160, 13566, 106555, 4464, 372, 3141527169] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1723 : certOK3 1583 [1723, 2160, 13566, 106555, 4464, 372, 3141527169] = true := ok1583_1723C.down
private def ok1583_1733C : PLift (certOK3 1583 [1733, 2155, 13488, 104723, 4474, 373, 3159738879] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1733 : certOK3 1583 [1733, 2155, 13488, 104723, 4474, 373, 3159738879] = true := ok1583_1733C.down
private def ok1583_1741C : PLift (certOK3 1583 [1741, 2151, 13426, 103287, 4482, 373, 3174308247] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1741 : certOK3 1583 [1741, 2151, 13426, 103287, 4482, 373, 3174308247] = true := ok1583_1741C.down
private def ok1583_1747C : PLift (certOK3 1583 [1747, 2148, 13380, 102228, 4488, 374, 3185235273] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1747 : certOK3 1583 [1747, 2148, 13380, 102228, 4488, 374, 3185235273] = true := ok1583_1747C.down
private def ok1583_1753C : PLift (certOK3 1583 [1753, 2145, 13334, 101183, 4494, 374, 3196162299] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1753 : certOK3 1583 [1753, 2145, 13334, 101183, 4494, 374, 3196162299] = true := ok1583_1753C.down
private def ok1583_1759C : PLift (certOK3 1583 [1759, 2142, 13288, 100152, 4500, 375, 3207089325] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1759 : certOK3 1583 [1759, 2142, 13288, 100152, 4500, 375, 3207089325] = true := ok1583_1759C.down
private def ok1583_1777C : PLift (certOK3 1583 [1777, 2133, 13154, 97143, 4518, 376, 3239870403] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1777 : certOK3 1583 [1777, 2133, 13154, 97143, 4518, 376, 3239870403] = true := ok1583_1777C.down
private def ok1583_1783C : PLift (certOK3 1583 [1783, 2130, 13110, 96167, 4524, 377, 3250797429] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1783 : certOK3 1583 [1783, 2130, 13110, 96167, 4524, 377, 3250797429] = true := ok1583_1783C.down
private def ok1583_1787C : PLift (certOK3 1583 [1787, 2128, 13080, 95523, 4528, 377, 3258082113] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1787 : certOK3 1583 [1787, 2128, 13080, 95523, 4528, 377, 3258082113] = true := ok1583_1787C.down
private def ok1583_1789C : PLift (certOK3 1583 [1789, 2127, 13066, 95204, 4530, 377, 3261724455] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1789 : certOK3 1583 [1789, 2127, 13066, 95204, 4530, 377, 3261724455] = true := ok1583_1789C.down
private def ok1583_1801C : PLift (certOK3 1583 [1801, 2121, 12979, 93315, 4542, 378, 3283578507] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1801 : certOK3 1583 [1801, 2121, 12979, 93315, 4542, 378, 3283578507] = true := ok1583_1801C.down
private def ok1583_1811C : PLift (certOK3 1583 [1811, 2117, 12907, 91780, 4552, 379, 3301790217] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1811 : certOK3 1583 [1811, 2117, 12907, 91780, 4552, 379, 3301790217] = true := ok1583_1811C.down
private def ok1583_1823C : PLift (certOK3 1583 [1823, 2111, 12822, 89981, 4564, 380, 3323644269] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1823 : certOK3 1583 [1823, 2111, 12822, 89981, 4564, 380, 3323644269] = true := ok1583_1823C.down
private def ok1583_1831C : PLift (certOK3 1583 [1831, 2108, 12766, 88808, 4572, 381, 3338213637] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1831 : certOK3 1583 [1831, 2108, 12766, 88808, 4572, 381, 3338213637] = true := ok1583_1831C.down
private def ok1583_1847C : PLift (certOK3 1583 [1847, 2101, 12656, 86523, 4588, 382, 3367352373] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1847 : certOK3 1583 [1847, 2101, 12656, 86523, 4588, 382, 3367352373] = true := ok1583_1847C.down
private def ok1583_1861C : PLift (certOK3 1583 [1861, 2095, 12560, 84587, 4602, 383, 3392848767] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1861 : certOK3 1583 [1861, 2095, 12560, 84587, 4602, 383, 3392848767] = true := ok1583_1861C.down
private def ok1583_1867C : PLift (certOK3 1583 [1867, 2092, 12520, 83775, 4608, 384, 3403775793] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1867 : certOK3 1583 [1867, 2092, 12520, 83775, 4608, 384, 3403775793] = true := ok1583_1867C.down
private def ok1583_1871C : PLift (certOK3 1583 [1871, 2091, 12493, 83239, 4612, 384, 3411060477] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1871 : certOK3 1583 [1871, 2091, 12493, 83239, 4612, 384, 3411060477] = true := ok1583_1871C.down
private def ok1583_1873C : PLift (certOK3 1583 [1873, 2090, 12480, 82973, 4614, 384, 3414702819] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1873 : certOK3 1583 [1873, 2090, 12480, 82973, 4614, 384, 3414702819] = true := ok1583_1873C.down
private def ok1583_1877C : PLift (certOK3 1583 [1877, 2088, 12453, 82444, 4618, 385, 3421987503] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1877 : certOK3 1583 [1877, 2088, 12453, 82444, 4618, 385, 3421987503] = true := ok1583_1877C.down
private def ok1583_1879C : PLift (certOK3 1583 [1879, 2087, 12440, 82181, 4620, 385, 3425629845] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1879 : certOK3 1583 [1879, 2087, 12440, 82181, 4620, 385, 3425629845] = true := ok1583_1879C.down
private def ok1583_1889C : PLift (certOK3 1583 [1889, 2083, 12374, 80885, 4630, 386, 3443841555] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1889 : certOK3 1583 [1889, 2083, 12374, 80885, 4630, 386, 3443841555] = true := ok1583_1889C.down
private def ok1583_1901C : PLift (certOK3 1583 [1901, 2078, 12296, 79364, 4642, 387, 3465695607] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1901 : certOK3 1583 [1901, 2078, 12296, 79364, 4642, 387, 3465695607] = true := ok1583_1901C.down
private def ok1583_1907C : PLift (certOK3 1583 [1907, 2076, 12258, 78618, 4648, 387, 3476622633] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1907 : certOK3 1583 [1907, 2076, 12258, 78618, 4648, 387, 3476622633] = true := ok1583_1907C.down
private def ok1583_1913C : PLift (certOK3 1583 [1913, 2074, 12219, 77881, 4654, 388, 3487549659] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1913 : certOK3 1583 [1913, 2074, 12219, 77881, 4654, 388, 3487549659] = true := ok1583_1913C.down
private def ok1583_1931C : PLift (certOK3 1583 [1931, 2067, 12105, 75726, 4672, 389, 3520330737] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1931 : certOK3 1583 [1931, 2067, 12105, 75726, 4672, 389, 3520330737] = true := ok1583_1931C.down
private def ok1583_1933C : PLift (certOK3 1583 [1933, 2066, 12093, 75491, 4674, 389, 3523973079] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1933 : certOK3 1583 [1933, 2066, 12093, 75491, 4674, 389, 3523973079] = true := ok1583_1933C.down
private def ok1583_1949C : PLift (certOK3 1583 [1949, 2060, 11994, 73649, 4690, 391, 3553111815] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1949 : certOK3 1583 [1949, 2060, 11994, 73649, 4690, 391, 3553111815] = true := ok1583_1949C.down
private def ok1583_1951C : PLift (certOK3 1583 [1951, 2059, 11981, 73423, 4692, 391, 3556754157, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1951 : certOK3 1583 [1951, 2059, 11981, 73423, 4692, 391, 3556754157, 4686] = true := ok1583_1951C.down
private def ok1583_1973C : PLift (certOK3 1583 [1973, 2051, 11848, 70997, 5907, 492, 3596819919] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1973 : certOK3 1583 [1973, 2051, 11848, 70997, 5907, 492, 3596819919] = true := ok1583_1973C.down
private def ok1583_1979C : PLift (certOK3 1583 [1979, 2049, 11812, 70354, 5907, 492, 3607746945] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1979 : certOK3 1583 [1979, 2049, 11812, 70354, 5907, 492, 3607746945] = true := ok1583_1979C.down
private def ok1583_1987C : PLift (certOK3 1583 [1987, 2046, 11764, 69508, 5907, 492, 3622316313] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1987 : certOK3 1583 [1987, 2046, 11764, 69508, 5907, 492, 3622316313] = true := ok1583_1987C.down
private def ok1583_1993C : PLift (certOK3 1583 [1993, 2044, 11729, 68883, 5907, 492, 3633243339] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1993 : certOK3 1583 [1993, 2044, 11729, 68883, 5907, 492, 3633243339] = true := ok1583_1993C.down
private def ok1583_1997C : PLift (certOK3 1583 [1997, 2043, 11706, 68470, 5907, 492, 3640528023] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1997 : certOK3 1583 [1997, 2043, 11706, 68470, 5907, 492, 3640528023] = true := ok1583_1997C.down
private def ok1583_1999C : PLift (certOK3 1583 [1999, 2042, 11694, 68265, 5907, 492, 3644170365] = true) := ⟨by decide +kernel⟩
private lemma ok1583_1999 : certOK3 1583 [1999, 2042, 11694, 68265, 5907, 492, 3644170365] = true := ok1583_1999C.down
private def ok1583_2003C : PLift (certOK3 1583 [2003, 2041, 11671, 67857, 5907, 492, 3651455049] = true) := ⟨by decide +kernel⟩
private lemma ok1583_2003 : certOK3 1583 [2003, 2041, 11671, 67857, 5907, 492, 3651455049] = true := ok1583_2003C.down
private def ok1583_2011C : PLift (certOK3 1583 [2011, 2038, 11624, 67052, 5907, 492, 3666024417] = true) := ⟨by decide +kernel⟩
private lemma ok1583_2011 : certOK3 1583 [2011, 2038, 11624, 67052, 5907, 492, 3666024417] = true := ok1583_2011C.down
private def ok1583_2017C : PLift (certOK3 1583 [2017, 2036, 11590, 66456, 5907, 492, 3676951443] = true) := ⟨by decide +kernel⟩
private lemma ok1583_2017 : certOK3 1583 [2017, 2036, 11590, 66456, 5907, 492, 3676951443] = true := ok1583_2017C.down
private def ok1583_2027C : PLift (certOK3 1583 [2027, 2032, 11532, 65478, 1158, 96, 3695163153] = true) := ⟨by decide +kernel⟩
private lemma ok1583_2027 : certOK3 1583 [2027, 2032, 11532, 65478, 1158, 96, 3695163153] = true := ok1583_2027C.down
private def ok1583_2029C : PLift (certOK3 1583 [2029, 2032, 11521, 65285, 1158, 96, 3698805495] = true) := ⟨by decide +kernel⟩
private lemma ok1583_2029 : certOK3 1583 [2029, 2032, 11521, 65285, 1158, 96, 3698805495] = true := ok1583_2029C.down

private def window1583C : PLift (windowOK4 1583 1585 2030 [1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029] = true) := ⟨by decide +kernel⟩

private lemma chain1583 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1583,1,false)] (1583 + 2) 4 (10^21) := by
  refine linkG4 window1583C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1583_1597, boxG3 ok1583_1601, boxG3 ok1583_1607, boxG3 ok1583_1609, boxG3 ok1583_1613, boxG3 ok1583_1619, boxG3 ok1583_1621, boxG3 ok1583_1627, boxG3 ok1583_1637, boxG3 ok1583_1657, boxG3 ok1583_1663, boxG3 ok1583_1667, boxG3 ok1583_1669, boxG3 ok1583_1693, boxG3 ok1583_1697, boxG3 ok1583_1699, boxG3 ok1583_1709, boxG3 ok1583_1721, boxG3 ok1583_1723, boxG3 ok1583_1733, boxG3 ok1583_1741, boxG3 ok1583_1747, boxG3 ok1583_1753, boxG3 ok1583_1759, boxG3 ok1583_1777, boxG3 ok1583_1783, boxG3 ok1583_1787, boxG3 ok1583_1789, boxG3 ok1583_1801, boxG3 ok1583_1811, boxG3 ok1583_1823, boxG3 ok1583_1831, boxG3 ok1583_1847, boxG3 ok1583_1861, boxG3 ok1583_1867, boxG3 ok1583_1871, boxG3 ok1583_1873, boxG3 ok1583_1877, boxG3 ok1583_1879, boxG3 ok1583_1889, boxG3 ok1583_1901, boxG3 ok1583_1907, boxG3 ok1583_1913, boxG3 ok1583_1931, boxG3 ok1583_1933, boxG3 ok1583_1949, boxG3 ok1583_1951, boxG3 ok1583_1973, boxG3 ok1583_1979, boxG3 ok1583_1987, boxG3 ok1583_1993, boxG3 ok1583_1997, boxG3 ok1583_1999, boxG3 ok1583_2003, boxG3 ok1583_2011, boxG3 ok1583_2017, boxG3 ok1583_2027, boxG3 ok1583_2029]

private def ok1597_1601C : PLift (certOK3 1597 [1601, 2222, 14535, 131618, 4356, 363, 2945130249, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1601 : certOK3 1597 [1601, 2222, 14535, 131618, 4356, 363, 2945130249, 4350] = true := ok1597_1601C.down
private def ok1597_1607C : PLift (certOK3 1597 [1607, 2218, 14481, 130151, 4362, 363, 2956153791] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1607 : certOK3 1597 [1607, 2218, 14481, 130151, 4362, 363, 2956153791] = true := ok1597_1607C.down
private def ok1597_1609C : PLift (certOK3 1597 [1609, 2217, 14463, 129667, 4364, 364, 2959828305] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1609 : certOK3 1597 [1609, 2217, 14463, 129667, 4364, 364, 2959828305] = true := ok1597_1609C.down
private def ok1597_1613C : PLift (certOK3 1597 [1613, 2214, 14427, 128706, 4368, 364, 2967177333, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1613 : certOK3 1597 [1613, 2214, 14427, 128706, 4368, 364, 2967177333, 4362] = true := ok1597_1613C.down
private def ok1597_1619C : PLift (certOK3 1597 [1619, 2210, 14373, 127282, 4374, 364, 2978200875] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1619 : certOK3 1597 [1619, 2210, 14373, 127282, 4374, 364, 2978200875] = true := ok1597_1619C.down
private def ok1597_1621C : PLift (certOK3 1597 [1621, 2209, 14356, 126812, 4376, 365, 2981875389] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1621 : certOK3 1597 [1621, 2209, 14356, 126812, 4376, 365, 2981875389] = true := ok1597_1621C.down
private def ok1597_1627C : PLift (certOK3 1597 [1627, 2206, 14303, 125416, 4382, 365, 2992898931] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1627 : certOK3 1597 [1627, 2206, 14303, 125416, 4382, 365, 2992898931] = true := ok1597_1627C.down
private def ok1597_1637C : PLift (certOK3 1597 [1637, 2199, 14215, 123134, 4392, 366, 3011271501] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1637 : certOK3 1597 [1637, 2199, 14215, 123134, 4392, 366, 3011271501] = true := ok1597_1637C.down
private def ok1597_1657C : PLift (certOK3 1597 [1657, 2188, 14044, 118734, 4412, 368, 3048016641] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1657 : certOK3 1597 [1657, 2188, 14044, 118734, 4412, 368, 3048016641] = true := ok1597_1657C.down
private def ok1597_1663C : PLift (certOK3 1597 [1663, 2184, 13993, 117455, 4418, 368, 3059040183] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1663 : certOK3 1597 [1663, 2184, 13993, 117455, 4418, 368, 3059040183] = true := ok1597_1663C.down
private def ok1597_1667C : PLift (certOK3 1597 [1667, 2182, 13960, 116613, 4422, 368, 3066389211] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1667 : certOK3 1597 [1667, 2182, 13960, 116613, 4422, 368, 3066389211] = true := ok1597_1667C.down
private def ok1597_1669C : PLift (certOK3 1597 [1669, 2181, 13943, 116195, 4424, 369, 3070063725] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1669 : certOK3 1597 [1669, 2181, 13943, 116195, 4424, 369, 3070063725] = true := ok1597_1669C.down
private def ok1597_1693C : PLift (certOK3 1597 [1693, 2167, 13745, 111329, 4448, 371, 3114157893] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1693 : certOK3 1597 [1693, 2167, 13745, 111329, 4448, 371, 3114157893] = true := ok1597_1693C.down
private def ok1597_1697C : PLift (certOK3 1597 [1697, 2165, 13713, 110544, 4452, 371, 3121506921] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1697 : certOK3 1597 [1697, 2165, 13713, 110544, 4452, 371, 3121506921] = true := ok1597_1697C.down
private def ok1597_1699C : PLift (certOK3 1597 [1699, 2164, 13697, 110155, 4454, 371, 3125181435] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1699 : certOK3 1597 [1699, 2164, 13697, 110155, 4454, 371, 3125181435] = true := ok1597_1699C.down
private def ok1597_1709C : PLift (certOK3 1597 [1709, 2159, 13617, 108234, 4464, 372, 3143554005] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1709 : certOK3 1597 [1709, 2159, 13617, 108234, 4464, 372, 3143554005] = true := ok1597_1709C.down
private def ok1597_1721C : PLift (certOK3 1597 [1721, 2152, 13522, 105989, 4476, 373, 3165601089] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1721 : certOK3 1597 [1721, 2152, 13522, 105989, 4476, 373, 3165601089] = true := ok1597_1721C.down
private def ok1597_1723C : PLift (certOK3 1597 [1723, 2151, 13506, 105621, 4478, 373, 3169275603, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1723 : certOK3 1597 [1723, 2151, 13506, 105621, 4478, 373, 3169275603, 4470] = true := ok1597_1723C.down
private def ok1597_1733C : PLift (certOK3 1597 [1733, 2146, 13428, 103805, 4488, 374, 3187648173] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1733 : certOK3 1597 [1733, 2146, 13428, 103805, 4488, 374, 3187648173] = true := ok1597_1733C.down
private def ok1597_1741C : PLift (certOK3 1597 [1741, 2142, 13367, 102382, 4496, 375, 3202346229] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1741 : certOK3 1597 [1741, 2142, 13367, 102382, 4496, 375, 3202346229] = true := ok1597_1741C.down
private def ok1597_1747C : PLift (certOK3 1597 [1747, 2139, 13321, 101332, 4502, 375, 3213369771, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1747 : certOK3 1597 [1747, 2139, 13321, 101332, 4502, 375, 3213369771, 4494] = true := ok1597_1747C.down
private def ok1597_1753C : PLift (certOK3 1597 [1753, 2136, 13275, 100296, 4508, 376, 3224393313] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1753 : certOK3 1597 [1753, 2136, 13275, 100296, 4508, 376, 3224393313] = true := ok1597_1753C.down
private def ok1597_1759C : PLift (certOK3 1597 [1759, 2133, 13230, 99275, 4514, 376, 3235416855] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1759 : certOK3 1597 [1759, 2133, 13230, 99275, 4514, 376, 3235416855] = true := ok1597_1759C.down
private def ok1597_1777C : PLift (certOK3 1597 [1777, 2124, 13096, 96292, 4532, 378, 3268487481] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1777 : certOK3 1597 [1777, 2124, 13096, 96292, 4532, 378, 3268487481] = true := ok1597_1777C.down
private def ok1597_1783C : PLift (certOK3 1597 [1783, 2122, 13052, 95324, 4538, 378, 3279511023, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1783 : certOK3 1597 [1783, 2122, 13052, 95324, 4538, 378, 3279511023, 4530] = true := ok1597_1783C.down
private def ok1597_1787C : PLift (certOK3 1597 [1787, 2120, 13023, 94686, 4542, 378, 3286860051] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1787 : certOK3 1597 [1787, 2120, 13023, 94686, 4542, 378, 3286860051] = true := ok1597_1787C.down
private def ok1597_1789C : PLift (certOK3 1597 [1789, 2119, 13008, 94369, 4544, 379, 3290534565] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1789 : certOK3 1597 [1789, 2119, 13008, 94369, 4544, 379, 3290534565] = true := ok1597_1789C.down
private def ok1597_1801C : PLift (certOK3 1597 [1801, 2113, 12922, 92497, 4556, 380, 3312581649] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1801 : certOK3 1597 [1801, 2113, 12922, 92497, 4556, 380, 3312581649] = true := ok1597_1801C.down
private def ok1597_1811C : PLift (certOK3 1597 [1811, 2109, 12850, 90975, 4566, 380, 3330954219] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1811 : certOK3 1597 [1811, 2109, 12850, 90975, 4566, 380, 3330954219] = true := ok1597_1811C.down
private def ok1597_1823C : PLift (certOK3 1597 [1823, 2103, 12766, 89192, 4578, 381, 3353001303] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1823 : certOK3 1597 [1823, 2103, 12766, 89192, 4578, 381, 3353001303] = true := ok1597_1823C.down
private def ok1597_1831C : PLift (certOK3 1597 [1831, 2100, 12710, 88030, 4586, 382, 3367699359, 4578] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1831 : certOK3 1597 [1831, 2100, 12710, 88030, 4586, 382, 3367699359, 4578] = true := ok1597_1831C.down
private def ok1597_1847C : PLift (certOK3 1597 [1847, 2093, 12600, 85764, 4602, 383, 3397095471] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1847 : certOK3 1597 [1847, 2093, 12600, 85764, 4602, 383, 3397095471] = true := ok1597_1847C.down
private def ok1597_1861C : PLift (certOK3 1597 [1861, 2087, 12505, 83845, 4616, 385, 3422817069] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1861 : certOK3 1597 [1861, 2087, 12505, 83845, 4616, 385, 3422817069] = true := ok1597_1861C.down
private def ok1597_1867C : PLift (certOK3 1597 [1867, 2084, 12465, 83040, 4622, 385, 3433840611, 4614] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1867 : certOK3 1597 [1867, 2084, 12465, 83040, 4622, 385, 3433840611, 4614] = true := ok1597_1867C.down
private def ok1597_1871C : PLift (certOK3 1597 [1871, 2083, 12439, 82509, 4626, 385, 3441189639] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1871 : certOK3 1597 [1871, 2083, 12439, 82509, 4626, 385, 3441189639] = true := ok1597_1871C.down
private def ok1597_1873C : PLift (certOK3 1597 [1873, 2082, 12425, 82246, 4628, 386, 3444864153] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1873 : certOK3 1597 [1873, 2082, 12425, 82246, 4628, 386, 3444864153] = true := ok1597_1873C.down
private def ok1597_1877C : PLift (certOK3 1597 [1877, 2080, 12399, 81721, 4632, 386, 3452213181] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1877 : certOK3 1597 [1877, 2080, 12399, 81721, 4632, 386, 3452213181] = true := ok1597_1877C.down
private def ok1597_1879C : PLift (certOK3 1597 [1879, 2079, 12386, 81461, 4634, 386, 3455887695] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1879 : certOK3 1597 [1879, 2079, 12386, 81461, 4634, 386, 3455887695] = true := ok1597_1879C.down
private def ok1597_1889C : PLift (certOK3 1597 [1889, 2075, 12320, 80176, 4644, 387, 3474260265] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1889 : certOK3 1597 [1889, 2075, 12320, 80176, 4644, 387, 3474260265] = true := ok1597_1889C.down
private def ok1597_1901C : PLift (certOK3 1597 [1901, 2070, 12242, 78668, 4656, 388, 3496307349, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1901 : certOK3 1597 [1901, 2070, 12242, 78668, 4656, 388, 3496307349, 4650] = true := ok1597_1901C.down
private def ok1597_1907C : PLift (certOK3 1597 [1907, 2068, 12204, 77929, 4662, 388, 3507330891] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1907 : certOK3 1597 [1907, 2068, 12204, 77929, 4662, 388, 3507330891] = true := ok1597_1907C.down
private def ok1597_1913C : PLift (certOK3 1597 [1913, 2066, 12166, 77199, 4668, 389, 3518354433] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1913 : certOK3 1597 [1913, 2066, 12166, 77199, 4668, 389, 3518354433] = true := ok1597_1913C.down
private def ok1597_1931C : PLift (certOK3 1597 [1931, 2059, 12052, 75062, 4686, 390, 3551425059] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1931 : certOK3 1597 [1931, 2059, 12052, 75062, 4686, 390, 3551425059] = true := ok1597_1931C.down
private def ok1597_1933C : PLift (certOK3 1597 [1933, 2058, 12040, 74830, 4688, 391, 3555099573] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1933 : certOK3 1597 [1933, 2058, 12040, 74830, 4688, 391, 3555099573] = true := ok1597_1933C.down
private def ok1597_1949C : PLift (certOK3 1597 [1949, 2052, 11941, 73004, 4704, 392, 3584495685] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1949 : certOK3 1597 [1949, 2052, 11941, 73004, 4704, 392, 3584495685] = true := ok1597_1949C.down
private def ok1597_1951C : PLift (certOK3 1597 [1951, 2051, 11929, 72780, 4706, 392, 3588170199] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1951 : certOK3 1597 [1951, 2051, 11929, 72780, 4706, 392, 3588170199] = true := ok1597_1951C.down
private def ok1597_1973C : PLift (certOK3 1597 [1973, 2043, 11796, 70375, 4728, 394, 3628589853] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1973 : certOK3 1597 [1973, 2043, 11796, 70375, 4728, 394, 3628589853] = true := ok1597_1973C.down
private def ok1597_1979C : PLift (certOK3 1597 [1979, 2041, 11760, 69737, 4734, 394, 3639613395] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1979 : certOK3 1597 [1979, 2041, 11760, 69737, 4734, 394, 3639613395] = true := ok1597_1979C.down
private def ok1597_1987C : PLift (certOK3 1597 [1987, 2038, 11713, 68899, 5949, 496, 3654311451] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1987 : certOK3 1597 [1987, 2038, 11713, 68899, 5949, 496, 3654311451] = true := ok1597_1987C.down
private def ok1597_1993C : PLift (certOK3 1597 [1993, 2036, 11678, 68279, 5949, 496, 3665334993] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1993 : certOK3 1597 [1993, 2036, 11678, 68279, 5949, 496, 3665334993] = true := ok1597_1993C.down
private def ok1597_1997C : PLift (certOK3 1597 [1997, 2035, 11654, 67870, 5949, 496, 3672684021, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1997 : certOK3 1597 [1997, 2035, 11654, 67870, 5949, 496, 3672684021, 4746] = true := ok1597_1997C.down
private def ok1597_1999C : PLift (certOK3 1597 [1999, 2034, 11642, 67667, 5949, 496, 3676358535] = true) := ⟨by decide +kernel⟩
private lemma ok1597_1999 : certOK3 1597 [1999, 2034, 11642, 67667, 5949, 496, 3676358535] = true := ok1597_1999C.down
private def ok1597_2003C : PLift (certOK3 1597 [2003, 2033, 11619, 67263, 5949, 496, 3683707563] = true) := ⟨by decide +kernel⟩
private lemma ok1597_2003 : certOK3 1597 [2003, 2033, 11619, 67263, 5949, 496, 3683707563] = true := ok1597_2003C.down
private def ok1597_2011C : PLift (certOK3 1597 [2011, 2030, 11573, 66464, 5949, 496, 3698405619, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1597_2011 : certOK3 1597 [2011, 2030, 11573, 66464, 5949, 496, 3698405619, 4758] = true := ok1597_2011C.down
private def ok1597_2017C : PLift (certOK3 1597 [2017, 2028, 11539, 65873, 5949, 496, 3709429161] = true) := ⟨by decide +kernel⟩
private lemma ok1597_2017 : certOK3 1597 [2017, 2028, 11539, 65873, 5949, 496, 3709429161] = true := ok1597_2017C.down

private def window1597C : PLift (windowOK4 1597 1599 2024 [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017] = true) := ⟨by decide +kernel⟩

private lemma chain1597 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1597,1,false)] (1597 + 2) 4 (10^21) := by
  refine linkG4 window1597C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1597_1601, boxG3 ok1597_1607, boxG3 ok1597_1609, boxG3 ok1597_1613, boxG3 ok1597_1619, boxG3 ok1597_1621, boxG3 ok1597_1627, boxG3 ok1597_1637, boxG3 ok1597_1657, boxG3 ok1597_1663, boxG3 ok1597_1667, boxG3 ok1597_1669, boxG3 ok1597_1693, boxG3 ok1597_1697, boxG3 ok1597_1699, boxG3 ok1597_1709, boxG3 ok1597_1721, boxG3 ok1597_1723, boxG3 ok1597_1733, boxG3 ok1597_1741, boxG3 ok1597_1747, boxG3 ok1597_1753, boxG3 ok1597_1759, boxG3 ok1597_1777, boxG3 ok1597_1783, boxG3 ok1597_1787, boxG3 ok1597_1789, boxG3 ok1597_1801, boxG3 ok1597_1811, boxG3 ok1597_1823, boxG3 ok1597_1831, boxG3 ok1597_1847, boxG3 ok1597_1861, boxG3 ok1597_1867, boxG3 ok1597_1871, boxG3 ok1597_1873, boxG3 ok1597_1877, boxG3 ok1597_1879, boxG3 ok1597_1889, boxG3 ok1597_1901, boxG3 ok1597_1907, boxG3 ok1597_1913, boxG3 ok1597_1931, boxG3 ok1597_1933, boxG3 ok1597_1949, boxG3 ok1597_1951, boxG3 ok1597_1973, boxG3 ok1597_1979, boxG3 ok1597_1987, boxG3 ok1597_1993, boxG3 ok1597_1997, boxG3 ok1597_1999, boxG3 ok1597_2003, boxG3 ok1597_2011, boxG3 ok1597_2017]

private def ok1601_1607C : PLift (certOK3 1601 [1607, 2215, 14462, 129826, 4366, 364, 2963548779, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1607 : certOK3 1601 [1607, 2215, 14462, 129826, 4366, 364, 2963548779, 4362] = true := ok1601_1607C.down
private def ok1601_1609C : PLift (certOK3 1601 [1609, 2214, 14445, 129343, 4368, 364, 2967232485] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1609 : certOK3 1601 [1609, 2214, 14445, 129343, 4368, 364, 2967232485] = true := ok1601_1609C.down
private def ok1601_1613C : PLift (certOK3 1601 [1613, 2212, 14409, 128384, 4372, 364, 2974599897] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1613 : certOK3 1601 [1613, 2212, 14409, 128384, 4372, 364, 2974599897] = true := ok1601_1613C.down
private def ok1601_1619C : PLift (certOK3 1601 [1619, 2208, 14355, 126964, 4378, 365, 2985651015] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1619 : certOK3 1601 [1619, 2208, 14355, 126964, 4378, 365, 2985651015] = true := ok1601_1619C.down
private def ok1601_1621C : PLift (certOK3 1601 [1621, 2207, 14338, 126495, 4380, 365, 2989334721] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1621 : certOK3 1601 [1621, 2207, 14338, 126495, 4380, 365, 2989334721] = true := ok1601_1621C.down
private def ok1601_1627C : PLift (certOK3 1601 [1627, 2203, 14285, 125102, 4386, 365, 3000385839] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1627 : certOK3 1601 [1627, 2203, 14285, 125102, 4386, 365, 3000385839] = true := ok1601_1627C.down
private def ok1601_1637C : PLift (certOK3 1601 [1637, 2197, 14198, 122827, 4396, 366, 3018804369] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1637 : certOK3 1601 [1637, 2197, 14198, 122827, 4396, 366, 3018804369] = true := ok1601_1637C.down
private def ok1601_1657C : PLift (certOK3 1601 [1657, 2185, 14026, 118438, 4416, 368, 3055641429] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1657 : certOK3 1601 [1657, 2185, 14026, 118438, 4416, 368, 3055641429] = true := ok1601_1657C.down
private def ok1601_1663C : PLift (certOK3 1601 [1663, 2182, 13976, 117162, 4422, 368, 3066692547] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1663 : certOK3 1601 [1663, 2182, 13976, 117162, 4422, 368, 3066692547] = true := ok1601_1663C.down
private def ok1601_1667C : PLift (certOK3 1601 [1667, 2179, 13942, 116322, 4426, 369, 3074059959, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1667 : certOK3 1601 [1667, 2179, 13942, 116322, 4426, 369, 3074059959, 4422] = true := ok1601_1667C.down
private def ok1601_1669C : PLift (certOK3 1601 [1669, 2178, 13926, 115904, 4428, 369, 3077743665] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1669 : certOK3 1601 [1669, 2178, 13926, 115904, 4428, 369, 3077743665] = true := ok1601_1669C.down
private def ok1601_1693C : PLift (certOK3 1601 [1693, 2165, 13728, 111050, 4452, 371, 3121948137] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1693 : certOK3 1601 [1693, 2165, 13728, 111050, 4452, 371, 3121948137] = true := ok1601_1693C.down
private def ok1601_1697C : PLift (certOK3 1601 [1697, 2163, 13696, 110268, 4456, 371, 3129315549] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1697 : certOK3 1601 [1697, 2163, 13696, 110268, 4456, 371, 3129315549] = true := ok1601_1697C.down
private def ok1601_1699C : PLift (certOK3 1601 [1699, 2162, 13680, 109879, 4458, 371, 3132999255] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1699 : certOK3 1601 [1699, 2162, 13680, 109879, 4458, 371, 3132999255] = true := ok1601_1699C.down
private def ok1601_1709C : PLift (certOK3 1601 [1709, 2156, 13600, 107964, 4468, 372, 3151417785] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1709 : certOK3 1601 [1709, 2156, 13600, 107964, 4468, 372, 3151417785] = true := ok1601_1709C.down
private def ok1601_1721C : PLift (certOK3 1601 [1721, 2150, 13505, 105724, 4480, 373, 3173520021] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1721 : certOK3 1601 [1721, 2150, 13505, 105724, 4480, 373, 3173520021] = true := ok1601_1721C.down
private def ok1601_1723C : PLift (certOK3 1601 [1723, 2149, 13489, 105357, 4482, 373, 3177203727] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1723 : certOK3 1601 [1723, 2149, 13489, 105357, 4482, 373, 3177203727] = true := ok1601_1723C.down
private def ok1601_1733C : PLift (certOK3 1601 [1733, 2144, 13412, 103545, 4492, 374, 3195622257] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1733 : certOK3 1601 [1733, 2144, 13412, 103545, 4492, 374, 3195622257] = true := ok1601_1733C.down
private def ok1601_1741C : PLift (certOK3 1601 [1741, 2140, 13350, 102126, 4500, 375, 3210357081, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1741 : certOK3 1601 [1741, 2140, 13350, 102126, 4500, 375, 3210357081, 4494] = true := ok1601_1741C.down
private def ok1601_1747C : PLift (certOK3 1601 [1747, 2137, 13304, 101079, 4506, 375, 3221408199] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1747 : certOK3 1601 [1747, 2137, 13304, 101079, 4506, 375, 3221408199] = true := ok1601_1747C.down
private def ok1601_1753C : PLift (certOK3 1601 [1753, 2134, 13259, 100046, 4512, 376, 3232459317, 4506] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1753 : certOK3 1601 [1753, 2134, 13259, 100046, 4512, 376, 3232459317, 4506] = true := ok1601_1753C.down
private def ok1601_1759C : PLift (certOK3 1601 [1759, 2131, 13213, 99026, 4518, 376, 3243510435] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1759 : certOK3 1601 [1759, 2131, 13213, 99026, 4518, 376, 3243510435] = true := ok1601_1759C.down
private def ok1601_1777C : PLift (certOK3 1601 [1777, 2122, 13080, 96051, 4536, 378, 3276663789] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1777 : certOK3 1601 [1777, 2122, 13080, 96051, 4536, 378, 3276663789] = true := ok1601_1777C.down
private def ok1601_1783C : PLift (certOK3 1601 [1783, 2119, 13036, 95086, 4542, 378, 3287714907] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1783 : certOK3 1601 [1783, 2119, 13036, 95086, 4542, 378, 3287714907] = true := ok1601_1783C.down
private def ok1601_1787C : PLift (certOK3 1601 [1787, 2117, 13007, 94449, 4546, 379, 3295082319, 4542] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1787 : certOK3 1601 [1787, 2117, 13007, 94449, 4546, 379, 3295082319, 4542] = true := ok1601_1787C.down
private def ok1601_1789C : PLift (certOK3 1601 [1789, 2116, 12992, 94133, 4548, 379, 3298766025] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1789 : certOK3 1601 [1789, 2116, 12992, 94133, 4548, 379, 3298766025] = true := ok1601_1789C.down
private def ok1601_1801C : PLift (certOK3 1601 [1801, 2111, 12906, 92266, 4560, 380, 3320868261] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1801 : certOK3 1601 [1801, 2111, 12906, 92266, 4560, 380, 3320868261] = true := ok1601_1801C.down
private def ok1601_1811C : PLift (certOK3 1601 [1811, 2106, 12834, 90748, 4570, 381, 3339286791, 4566] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1811 : certOK3 1601 [1811, 2106, 12834, 90748, 4570, 381, 3339286791, 4566] = true := ok1601_1811C.down
private def ok1601_1823C : PLift (certOK3 1601 [1823, 2101, 12750, 88969, 4582, 382, 3361389027, 4578] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1823 : certOK3 1601 [1823, 2101, 12750, 88969, 4582, 382, 3361389027, 4578] = true := ok1601_1823C.down
private def ok1601_1831C : PLift (certOK3 1601 [1831, 2097, 12694, 87810, 4590, 382, 3376123851] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1831 : certOK3 1601 [1831, 2097, 12694, 87810, 4590, 382, 3376123851] = true := ok1601_1831C.down
private def ok1601_1847C : PLift (certOK3 1601 [1847, 2090, 12584, 85550, 4606, 384, 3405593499] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1847 : certOK3 1601 [1847, 2090, 12584, 85550, 4606, 384, 3405593499] = true := ok1601_1847C.down
private def ok1601_1861C : PLift (certOK3 1601 [1861, 2085, 12490, 83636, 4620, 385, 3431379441] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1861 : certOK3 1601 [1861, 2085, 12490, 83636, 4620, 385, 3431379441] = true := ok1601_1861C.down
private def ok1601_1867C : PLift (certOK3 1601 [1867, 2082, 12450, 82833, 4626, 385, 3442430559] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1867 : certOK3 1601 [1867, 2082, 12450, 82833, 4626, 385, 3442430559] = true := ok1601_1867C.down
private def ok1601_1871C : PLift (certOK3 1601 [1871, 2080, 12423, 82303, 4630, 386, 3449797971] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1871 : certOK3 1601 [1871, 2080, 12423, 82303, 4630, 386, 3449797971] = true := ok1601_1871C.down
private def ok1601_1873C : PLift (certOK3 1601 [1873, 2080, 12410, 82040, 4632, 386, 3453481677] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1873 : certOK3 1601 [1873, 2080, 12410, 82040, 4632, 386, 3453481677] = true := ok1601_1873C.down
private def ok1601_1877C : PLift (certOK3 1601 [1877, 2078, 12383, 81517, 4636, 386, 3460849089] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1877 : certOK3 1601 [1877, 2078, 12383, 81517, 4636, 386, 3460849089] = true := ok1601_1877C.down
private def ok1601_1879C : PLift (certOK3 1601 [1879, 2077, 12370, 81258, 4638, 386, 3464532795] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1879 : certOK3 1601 [1879, 2077, 12370, 81258, 4638, 386, 3464532795] = true := ok1601_1879C.down
private def ok1601_1889C : PLift (certOK3 1601 [1889, 2073, 12305, 79975, 4648, 387, 3482951325] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1889 : certOK3 1601 [1889, 2073, 12305, 79975, 4648, 387, 3482951325] = true := ok1601_1889C.down
private def ok1601_1901C : PLift (certOK3 1601 [1901, 2068, 12227, 78472, 4660, 388, 3505053561] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1901 : certOK3 1601 [1901, 2068, 12227, 78472, 4660, 388, 3505053561] = true := ok1601_1901C.down
private def ok1601_1907C : PLift (certOK3 1601 [1907, 2066, 12189, 77734, 4666, 389, 3516104679] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1907 : certOK3 1601 [1907, 2066, 12189, 77734, 4666, 389, 3516104679] = true := ok1601_1907C.down
private def ok1601_1913C : PLift (certOK3 1601 [1913, 2064, 12150, 77006, 4672, 389, 3527155797] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1913 : certOK3 1601 [1913, 2064, 12150, 77006, 4672, 389, 3527155797] = true := ok1601_1913C.down
private def ok1601_1931C : PLift (certOK3 1601 [1931, 2057, 12037, 74875, 4690, 391, 3560309151] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1931 : certOK3 1601 [1931, 2057, 12037, 74875, 4690, 391, 3560309151] = true := ok1601_1931C.down
private def ok1601_1933C : PLift (certOK3 1601 [1933, 2056, 12025, 74643, 4692, 391, 3563992857, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1933 : certOK3 1601 [1933, 2056, 12025, 74643, 4692, 391, 3563992857, 4686] = true := ok1601_1933C.down
private def ok1601_1949C : PLift (certOK3 1601 [1949, 2050, 11926, 72821, 4708, 392, 3593462505] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1949 : certOK3 1601 [1949, 2050, 11926, 72821, 4708, 392, 3593462505] = true := ok1601_1949C.down
private def ok1601_1951C : PLift (certOK3 1601 [1951, 2049, 11914, 72598, 4710, 392, 3597146211] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1951 : certOK3 1601 [1951, 2049, 11914, 72598, 4710, 392, 3597146211] = true := ok1601_1951C.down
private def ok1601_1973C : PLift (certOK3 1601 [1973, 2041, 11781, 70199, 4732, 394, 3637666977] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1973 : certOK3 1601 [1973, 2041, 11781, 70199, 4732, 394, 3637666977] = true := ok1601_1973C.down
private def ok1601_1979C : PLift (certOK3 1601 [1979, 2039, 11745, 69563, 4738, 395, 3648718095] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1979 : certOK3 1601 [1979, 2039, 11745, 69563, 4738, 395, 3648718095] = true := ok1601_1979C.down
private def ok1601_1987C : PLift (certOK3 1601 [1987, 2036, 11698, 68727, 5961, 497, 3663452919] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1987 : certOK3 1601 [1987, 2036, 11698, 68727, 5961, 497, 3663452919] = true := ok1601_1987C.down
private def ok1601_1993C : PLift (certOK3 1601 [1993, 2034, 11663, 68109, 5961, 497, 3674504037, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1993 : certOK3 1601 [1993, 2034, 11663, 68109, 5961, 497, 3674504037, 4746] = true := ok1601_1993C.down
private def ok1601_1997C : PLift (certOK3 1601 [1997, 2033, 11640, 67701, 5961, 497, 3681871449] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1997 : certOK3 1601 [1997, 2033, 11640, 67701, 5961, 497, 3681871449] = true := ok1601_1997C.down
private def ok1601_1999C : PLift (certOK3 1601 [1999, 2032, 11628, 67498, 5961, 497, 3685555155] = true) := ⟨by decide +kernel⟩
private lemma ok1601_1999 : certOK3 1601 [1999, 2032, 11628, 67498, 5961, 497, 3685555155] = true := ok1601_1999C.down
private def ok1601_2003C : PLift (certOK3 1601 [2003, 2031, 11605, 67095, 5961, 497, 3692922567, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1601_2003 : certOK3 1601 [2003, 2031, 11605, 67095, 5961, 497, 3692922567, 4758] = true := ok1601_2003C.down
private def ok1601_2011C : PLift (certOK3 1601 [2011, 2028, 11559, 66298, 5961, 497, 3707657391] = true) := ⟨by decide +kernel⟩
private lemma ok1601_2011 : certOK3 1601 [2011, 2028, 11559, 66298, 5961, 497, 3707657391] = true := ok1601_2011C.down
private def ok1601_2017C : PLift (certOK3 1601 [2017, 2026, 11524, 65708, 5961, 497, 3718708509] = true) := ⟨by decide +kernel⟩
private lemma ok1601_2017 : certOK3 1601 [2017, 2026, 11524, 65708, 5961, 497, 3718708509] = true := ok1601_2017C.down

private def window1601C : PLift (windowOK4 1601 1603 2022 [1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017] = true) := ⟨by decide +kernel⟩

private lemma chain1601 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1601,1,false)] (1601 + 2) 4 (10^21) := by
  refine linkG4 window1601C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1601_1607, boxG3 ok1601_1609, boxG3 ok1601_1613, boxG3 ok1601_1619, boxG3 ok1601_1621, boxG3 ok1601_1627, boxG3 ok1601_1637, boxG3 ok1601_1657, boxG3 ok1601_1663, boxG3 ok1601_1667, boxG3 ok1601_1669, boxG3 ok1601_1693, boxG3 ok1601_1697, boxG3 ok1601_1699, boxG3 ok1601_1709, boxG3 ok1601_1721, boxG3 ok1601_1723, boxG3 ok1601_1733, boxG3 ok1601_1741, boxG3 ok1601_1747, boxG3 ok1601_1753, boxG3 ok1601_1759, boxG3 ok1601_1777, boxG3 ok1601_1783, boxG3 ok1601_1787, boxG3 ok1601_1789, boxG3 ok1601_1801, boxG3 ok1601_1811, boxG3 ok1601_1823, boxG3 ok1601_1831, boxG3 ok1601_1847, boxG3 ok1601_1861, boxG3 ok1601_1867, boxG3 ok1601_1871, boxG3 ok1601_1873, boxG3 ok1601_1877, boxG3 ok1601_1879, boxG3 ok1601_1889, boxG3 ok1601_1901, boxG3 ok1601_1907, boxG3 ok1601_1913, boxG3 ok1601_1931, boxG3 ok1601_1933, boxG3 ok1601_1949, boxG3 ok1601_1951, boxG3 ok1601_1973, boxG3 ok1601_1979, boxG3 ok1601_1987, boxG3 ok1601_1993, boxG3 ok1601_1997, boxG3 ok1601_1999, boxG3 ok1601_2003, boxG3 ok1601_2011, boxG3 ok1601_2017]


private def band_okC : PLift (bandOK 1549 1607 [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chain1549, chain1553, chain1559, chain1567, chain1571, chain1579, chain1583, chain1597, chain1601]

end Erdos470Band1549

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := Erdos470Band1549.bandG5 Erdos470Band1549.band_okC.down Erdos470Band1549.chains
