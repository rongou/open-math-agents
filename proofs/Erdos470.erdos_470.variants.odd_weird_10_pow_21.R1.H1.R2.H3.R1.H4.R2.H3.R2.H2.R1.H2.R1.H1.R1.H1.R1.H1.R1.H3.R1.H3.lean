import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3:
-- hypothesis H3 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1249, 1277).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes and a congruence filter.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1249 ≤ A < 1277 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n that are 0 mod 9, or not divisible by a prime
q in {5, 7, 11} dividing σ(A)σ(B), cannot occur (q divides both σ(n) and n). Other small values
not covered directly are listed as exceptions and each is covered by adding the prime p2 (or p3)
to a subset. All box data is checked by kernel computation; the divisor lists are generated and
validated inside it.
-/

namespace Erdos470Band1249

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

private def ok1249_1259C : PLift (certOK3 1249 [1259, 2983, 20896, 345710, 3666, 305, 1812572895] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1259 : certOK3 1249 [1259, 2983, 20896, 345710, 3666, 305, 1812572895] = true := ok1249_1259C.down
private def ok1249_1277C : PLift (certOK3 1249 [1277, 2951, 20602, 331318, 3684, 307, 1838446185] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1277 : certOK3 1249 [1277, 2951, 20602, 331318, 3684, 307, 1838446185] = true := ok1249_1277C.down
private def ok1249_1279C : PLift (certOK3 1249 [1279, 2947, 20570, 329769, 3686, 307, 1841320995] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1279 : certOK3 1249 [1279, 2947, 20570, 329769, 3686, 307, 1841320995] = true := ok1249_1279C.down
private def ok1249_1283C : PLift (certOK3 1249 [1283, 2940, 20506, 326699, 3690, 307, 1847070615] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1283 : certOK3 1249 [1283, 2940, 20506, 326699, 3690, 307, 1847070615] = true := ok1249_1283C.down
private def ok1249_1289C : PLift (certOK3 1249 [1289, 2929, 20410, 322165, 3696, 308, 1855695045] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1289 : certOK3 1249 [1289, 2929, 20410, 322165, 3696, 308, 1855695045] = true := ok1249_1289C.down
private def ok1249_1291C : PLift (certOK3 1249 [1291, 2926, 20379, 320673, 3698, 308, 1858569855] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1291 : certOK3 1249 [1291, 2926, 20379, 320673, 3698, 308, 1858569855] = true := ok1249_1291C.down
private def ok1249_1297C : PLift (certOK3 1249 [1297, 2916, 20284, 316249, 3704, 309, 1867194285] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1297 : certOK3 1249 [1297, 2916, 20284, 316249, 3704, 309, 1867194285] = true := ok1249_1297C.down
private def ok1249_1301C : PLift (certOK3 1249 [1301, 2909, 20222, 313346, 3708, 309, 1872943905] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1301 : certOK3 1249 [1301, 2909, 20222, 313346, 3708, 309, 1872943905] = true := ok1249_1301C.down
private def ok1249_1303C : PLift (certOK3 1249 [1303, 2906, 20191, 311907, 3710, 309, 1875818715] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1303 : certOK3 1249 [1303, 2906, 20191, 311907, 3710, 309, 1875818715] = true := ok1249_1303C.down
private def ok1249_1307C : PLift (certOK3 1249 [1307, 2899, 20129, 309057, 3714, 309, 1881568335] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1307 : certOK3 1249 [1307, 2899, 20129, 309057, 3714, 309, 1881568335] = true := ok1249_1307C.down
private def ok1249_1319C : PLift (certOK3 1249 [1319, 2880, 19946, 300711, 3726, 310, 1898817195] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1319 : certOK3 1249 [1319, 2880, 19946, 300711, 3726, 310, 1898817195] = true := ok1249_1319C.down
private def ok1249_1321C : PLift (certOK3 1249 [1321, 2877, 19916, 299349, 3728, 311, 1901692005] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1321 : certOK3 1249 [1321, 2877, 19916, 299349, 3728, 311, 1901692005] = true := ok1249_1321C.down
private def ok1249_1327C : PLift (certOK3 1249 [1327, 2867, 19826, 295313, 3734, 311, 1910316435] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1327 : certOK3 1249 [1327, 2867, 19826, 295313, 3734, 311, 1910316435] = true := ok1249_1327C.down
private def ok1249_1361C : PLift (certOK3 1249 [1361, 2816, 19331, 273760, 1158, 96, 1959188205] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1361 : certOK3 1249 [1361, 2816, 19331, 273760, 1158, 96, 1959188205] = true := ok1249_1361C.down
private def ok1249_1367C : PLift (certOK3 1249 [1367, 2808, 19247, 270176, 1158, 96, 1967812635] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1367 : certOK3 1249 [1367, 2808, 19247, 270176, 1158, 96, 1967812635] = true := ok1249_1367C.down
private def ok1249_1373C : PLift (certOK3 1249 [1373, 2800, 19163, 266655, 1158, 96, 1976437065] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1373 : certOK3 1249 [1373, 2800, 19163, 266655, 1158, 96, 1976437065] = true := ok1249_1373C.down
private def ok1249_1381C : PLift (certOK3 1249 [1381, 2789, 19052, 262054, 1158, 96, 1987936305] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1381 : certOK3 1249 [1381, 2789, 19052, 262054, 1158, 96, 1987936305] = true := ok1249_1381C.down
private def ok1249_1399C : PLift (certOK3 1249 [1399, 2765, 18807, 252083, 1158, 96, 2013809595] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1399 : certOK3 1249 [1399, 2765, 18807, 252083, 1158, 96, 2013809595] = true := ok1249_1399C.down
private def ok1249_1409C : PLift (certOK3 1249 [1409, 2752, 18673, 246761, 1158, 96, 2028183645] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1409 : certOK3 1249 [1409, 2752, 18673, 246761, 1158, 96, 2028183645] = true := ok1249_1409C.down
private def ok1249_1423C : PLift (certOK3 1249 [1423, 2734, 18490, 239559, 1158, 96, 2048307315] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1423 : certOK3 1249 [1423, 2734, 18490, 239559, 1158, 96, 2048307315] = true := ok1249_1423C.down
private def ok1249_1427C : PLift (certOK3 1249 [1427, 2729, 18438, 237553, 1158, 96, 2054056935] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1427 : certOK3 1249 [1427, 2729, 18438, 237553, 1158, 96, 2054056935] = true := ok1249_1427C.down
private def ok1249_1429C : PLift (certOK3 1249 [1429, 2727, 18412, 236558, 1158, 96, 2056931745] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1429 : certOK3 1249 [1429, 2727, 18412, 236558, 1158, 96, 2056931745] = true := ok1249_1429C.down
private def ok1249_1433C : PLift (certOK3 1249 [1433, 2722, 18361, 234586, 1158, 96, 2062681365] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1433 : certOK3 1249 [1433, 2722, 18361, 234586, 1158, 96, 2062681365] = true := ok1249_1433C.down
private def ok1249_1439C : PLift (certOK3 1249 [1439, 2715, 18284, 231668, 1158, 96, 2071305795] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1439 : certOK3 1249 [1439, 2715, 18284, 231668, 1158, 96, 2071305795] = true := ok1249_1439C.down
private def ok1249_1447C : PLift (certOK3 1249 [1447, 2705, 18183, 227852, 1158, 96, 2082805035] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1447 : certOK3 1249 [1447, 2705, 18183, 227852, 1158, 96, 2082805035] = true := ok1249_1447C.down
private def ok1249_1451C : PLift (certOK3 1249 [1451, 2701, 18133, 225975, 1158, 96, 2088554655] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1451 : certOK3 1249 [1451, 2701, 18133, 225975, 1158, 96, 2088554655] = true := ok1249_1451C.down
private def ok1249_1453C : PLift (certOK3 1249 [1453, 2698, 18108, 225044, 1158, 96, 2091429465] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1453 : certOK3 1249 [1453, 2698, 18108, 225044, 1158, 96, 2091429465] = true := ok1249_1453C.down
private def ok1249_1459C : PLift (certOK3 1249 [1459, 2692, 18034, 222283, 1158, 96, 2100053895] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1459 : certOK3 1249 [1459, 2692, 18034, 222283, 1158, 96, 2100053895] = true := ok1249_1459C.down
private def ok1249_1471C : PLift (certOK3 1249 [1471, 2678, 17887, 216895, 1158, 96, 2117302755] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1471 : certOK3 1249 [1471, 2678, 17887, 216895, 1158, 96, 2117302755] = true := ok1249_1471C.down
private def ok1249_1481C : PLift (certOK3 1249 [1481, 2667, 17766, 212537, 1158, 96, 2131676805] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1481 : certOK3 1249 [1481, 2667, 17766, 212537, 1158, 96, 2131676805] = true := ok1249_1481C.down
private def ok1249_1483C : PLift (certOK3 1249 [1483, 2665, 17742, 211679, 1158, 96, 2134551615] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1483 : certOK3 1249 [1483, 2665, 17742, 211679, 1158, 96, 2134551615] = true := ok1249_1483C.down
private def ok1249_1487C : PLift (certOK3 1249 [1487, 2661, 17694, 209978, 1158, 96, 2140301235] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1487 : certOK3 1249 [1487, 2661, 17694, 209978, 1158, 96, 2140301235] = true := ok1249_1487C.down
private def ok1249_1489C : PLift (certOK3 1249 [1489, 2659, 17671, 209134, 1158, 96, 2143176045] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1489 : certOK3 1249 [1489, 2659, 17671, 209134, 1158, 96, 2143176045] = true := ok1249_1489C.down
private def ok1249_1493C : PLift (certOK3 1249 [1493, 2654, 17623, 207460, 1158, 96, 2148925665] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1493 : certOK3 1249 [1493, 2654, 17623, 207460, 1158, 96, 2148925665] = true := ok1249_1493C.down
private def ok1249_1499C : PLift (certOK3 1249 [1499, 2648, 17553, 204982, 1158, 96, 2157550095] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1499 : certOK3 1249 [1499, 2648, 17553, 204982, 1158, 96, 2157550095] = true := ok1249_1499C.down
private def ok1249_1511C : PLift (certOK3 1249 [1511, 2636, 17414, 200143, 1158, 96, 2174798955] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1511 : certOK3 1249 [1511, 2636, 17414, 200143, 1158, 96, 2174798955] = true := ok1249_1511C.down
private def ok1249_1523C : PLift (certOK3 1249 [1523, 2624, 17276, 195456, 1158, 96, 2192047815] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1523 : certOK3 1249 [1523, 2624, 17276, 195456, 1158, 96, 2192047815] = true := ok1249_1523C.down
private def ok1249_1531C : PLift (certOK3 1249 [1531, 2616, 17186, 192411, 1158, 96, 2203547055] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1531 : certOK3 1249 [1531, 2616, 17186, 192411, 1158, 96, 2203547055] = true := ok1249_1531C.down
private def ok1249_1543C : PLift (certOK3 1249 [1543, 2604, 17053, 187963, 1158, 96, 2220795915] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1543 : certOK3 1249 [1543, 2604, 17053, 187963, 1158, 96, 2220795915] = true := ok1249_1543C.down
private def ok1249_1549C : PLift (certOK3 1249 [1549, 2599, 16987, 185790, 1158, 96, 2229420345] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1549 : certOK3 1249 [1549, 2599, 16987, 185790, 1158, 96, 2229420345] = true := ok1249_1549C.down
private def ok1249_1553C : PLift (certOK3 1249 [1553, 2595, 16943, 184360, 1158, 96, 2235169965] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1553 : certOK3 1249 [1553, 2595, 16943, 184360, 1158, 96, 2235169965] = true := ok1249_1553C.down
private def ok1249_1559C : PLift (certOK3 1249 [1559, 2589, 16878, 182242, 1158, 96, 2243794395] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1559 : certOK3 1249 [1559, 2589, 16878, 182242, 1158, 96, 2243794395] = true := ok1249_1559C.down
private def ok1249_1567C : PLift (certOK3 1249 [1567, 2582, 16792, 179469, 1158, 96, 2255293635] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1567 : certOK3 1249 [1567, 2582, 16792, 179469, 1158, 96, 2255293635] = true := ok1249_1567C.down
private def ok1249_1571C : PLift (certOK3 1249 [1571, 2578, 16749, 178103, 1158, 96, 2261043255] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1571 : certOK3 1249 [1571, 2578, 16749, 178103, 1158, 96, 2261043255] = true := ok1249_1571C.down
private def ok1249_1579C : PLift (certOK3 1249 [1579, 2571, 16664, 175413, 1158, 96, 2272542495] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1579 : certOK3 1249 [1579, 2571, 16664, 175413, 1158, 96, 2272542495] = true := ok1249_1579C.down
private def ok1249_1583C : PLift (certOK3 1249 [1583, 2568, 16622, 174088, 1158, 96, 2278292115] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1583 : certOK3 1249 [1583, 2568, 16622, 174088, 1158, 96, 2278292115] = true := ok1249_1583C.down
private def ok1249_1597C : PLift (certOK3 1249 [1597, 2556, 16476, 169556, 1158, 96, 2298415785] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1597 : certOK3 1249 [1597, 2556, 16476, 169556, 1158, 96, 2298415785] = true := ok1249_1597C.down
private def ok1249_1601C : PLift (certOK3 1249 [1601, 2552, 16435, 168289, 1158, 96, 2304165405] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1601 : certOK3 1249 [1601, 2552, 16435, 168289, 1158, 96, 2304165405] = true := ok1249_1601C.down
private def ok1249_1607C : PLift (certOK3 1249 [1607, 2547, 16374, 166414, 1158, 96, 2312789835] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1607 : certOK3 1249 [1607, 2547, 16374, 166414, 1158, 96, 2312789835] = true := ok1249_1607C.down
private def ok1249_1609C : PLift (certOK3 1249 [1609, 2545, 16354, 165795, 1158, 96, 2315664645] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1609 : certOK3 1249 [1609, 2545, 16354, 165795, 1158, 96, 2315664645] = true := ok1249_1609C.down
private def ok1249_1613C : PLift (certOK3 1249 [1613, 2542, 16313, 164566, 1158, 96, 2321414265] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1613 : certOK3 1249 [1613, 2542, 16313, 164566, 1158, 96, 2321414265] = true := ok1249_1613C.down
private def ok1249_1619C : PLift (certOK3 1249 [1619, 2537, 16253, 162745, 1158, 96, 2330038695] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1619 : certOK3 1249 [1619, 2537, 16253, 162745, 1158, 96, 2330038695] = true := ok1249_1619C.down
private def ok1249_1621C : PLift (certOK3 1249 [1621, 2536, 16233, 162144, 1158, 96, 2332913505] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1621 : certOK3 1249 [1621, 2536, 16233, 162144, 1158, 96, 2332913505] = true := ok1249_1621C.down
private def ok1249_1627C : PLift (certOK3 1249 [1627, 2531, 16173, 160359, 1158, 96, 2341537935] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1627 : certOK3 1249 [1627, 2531, 16173, 160359, 1158, 96, 2341537935] = true := ok1249_1627C.down
private def ok1249_1637C : PLift (certOK3 1249 [1637, 2523, 16074, 157442, 1158, 96, 2355911985] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1637 : certOK3 1249 [1637, 2523, 16074, 157442, 1158, 96, 2355911985] = true := ok1249_1637C.down
private def ok1249_1657C : PLift (certOK3 1249 [1657, 2507, 15880, 151816, 1158, 96, 2384660085] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1657 : certOK3 1249 [1657, 2507, 15880, 151816, 1158, 96, 2384660085] = true := ok1249_1657C.down
private def ok1249_1663C : PLift (certOK3 1249 [1663, 2503, 15823, 150181, 1158, 96, 2393284515] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1663 : certOK3 1249 [1663, 2503, 15823, 150181, 1158, 96, 2393284515] = true := ok1249_1663C.down
private def ok1249_1667C : PLift (certOK3 1249 [1667, 2500, 15785, 149104, 1158, 96, 2399034135] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1667 : certOK3 1249 [1667, 2500, 15785, 149104, 1158, 96, 2399034135] = true := ok1249_1667C.down
private def ok1249_1669C : PLift (certOK3 1249 [1669, 2498, 15766, 148569, 1158, 96, 2401908945] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1669 : certOK3 1249 [1669, 2498, 15766, 148569, 1158, 96, 2401908945] = true := ok1249_1669C.down
private def ok1249_1693C : PLift (certOK3 1249 [1693, 2480, 15543, 142347, 1158, 96, 2436406665] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1693 : certOK3 1249 [1693, 2480, 15543, 142347, 1158, 96, 2436406665] = true := ok1249_1693C.down
private def ok1249_1697C : PLift (certOK3 1249 [1697, 2478, 15506, 141344, 1158, 96, 2442156285] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1697 : certOK3 1249 [1697, 2478, 15506, 141344, 1158, 96, 2442156285] = true := ok1249_1697C.down
private def ok1249_1699C : PLift (certOK3 1249 [1699, 2476, 15488, 140846, 1158, 96, 2445031095] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1699 : certOK3 1249 [1699, 2476, 15488, 140846, 1158, 96, 2445031095] = true := ok1249_1699C.down
private def ok1249_1709C : PLift (certOK3 1249 [1709, 2469, 15397, 138391, 1158, 96, 2459405145] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1709 : certOK3 1249 [1709, 2469, 15397, 138391, 1158, 96, 2459405145] = true := ok1249_1709C.down
private def ok1249_1721C : PLift (certOK3 1249 [1721, 2461, 15290, 135520, 1158, 96, 2476654005] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1721 : certOK3 1249 [1721, 2461, 15290, 135520, 1158, 96, 2476654005] = true := ok1249_1721C.down
private def ok1249_1723C : PLift (certOK3 1249 [1723, 2459, 15272, 135049, 1158, 96, 2479528815] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1723 : certOK3 1249 [1723, 2459, 15272, 135049, 1158, 96, 2479528815] = true := ok1249_1723C.down
private def ok1249_1733C : PLift (certOK3 1249 [1733, 2453, 15184, 132727, 1158, 96, 2493902865] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1733 : certOK3 1249 [1733, 2453, 15184, 132727, 1158, 96, 2493902865] = true := ok1249_1733C.down
private def ok1249_1741C : PLift (certOK3 1249 [1741, 2447, 15115, 130908, 1158, 96, 2505402105] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1741 : certOK3 1249 [1741, 2447, 15115, 130908, 1158, 96, 2505402105] = true := ok1249_1741C.down
private def ok1249_1747C : PLift (certOK3 1249 [1747, 2443, 15063, 129565, 1158, 96, 2514026535] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1747 : certOK3 1249 [1747, 2443, 15063, 129565, 1158, 96, 2514026535] = true := ok1249_1747C.down
private def ok1249_1753C : PLift (certOK3 1249 [1753, 2440, 15011, 128241, 1158, 96, 2522650965] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1753 : certOK3 1249 [1753, 2440, 15011, 128241, 1158, 96, 2522650965] = true := ok1249_1753C.down
private def ok1249_1759C : PLift (certOK3 1249 [1759, 2436, 14960, 126935, 1158, 96, 2531275395] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1759 : certOK3 1249 [1759, 2436, 14960, 126935, 1158, 96, 2531275395] = true := ok1249_1759C.down
private def ok1249_1777C : PLift (certOK3 1249 [1777, 2424, 14808, 123120, 1158, 96, 2557148685] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1777 : certOK3 1249 [1777, 2424, 14808, 123120, 1158, 96, 2557148685] = true := ok1249_1777C.down
private def ok1249_1783C : PLift (certOK3 1249 [1783, 2421, 14759, 121883, 1158, 96, 2565773115] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1783 : certOK3 1249 [1783, 2421, 14759, 121883, 1158, 96, 2565773115] = true := ok1249_1783C.down
private def ok1249_1787C : PLift (certOK3 1249 [1787, 2418, 14726, 121067, 1158, 96, 2571522735] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1787 : certOK3 1249 [1787, 2418, 14726, 121067, 1158, 96, 2571522735] = true := ok1249_1787C.down
private def ok1249_1789C : PLift (certOK3 1249 [1789, 2417, 14709, 120662, 1158, 96, 2574397545] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1789 : certOK3 1249 [1789, 2417, 14709, 120662, 1158, 96, 2574397545] = true := ok1249_1789C.down
private def ok1249_1801C : PLift (certOK3 1249 [1801, 2410, 14611, 118269, 1158, 96, 2591646405] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1801 : certOK3 1249 [1801, 2410, 14611, 118269, 1158, 96, 2591646405] = true := ok1249_1801C.down
private def ok1249_1811C : PLift (certOK3 1249 [1811, 2404, 14531, 116323, 1158, 96, 2606020455] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1811 : certOK3 1249 [1811, 2404, 14531, 116323, 1158, 96, 2606020455] = true := ok1249_1811C.down
private def ok1249_1823C : PLift (certOK3 1249 [1823, 2397, 14435, 114043, 1158, 96, 2623269315] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1823 : certOK3 1249 [1823, 2397, 14435, 114043, 1158, 96, 2623269315] = true := ok1249_1823C.down
private def ok1249_1831C : PLift (certOK3 1249 [1831, 2392, 14372, 112557, 1158, 96, 2634768555] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1831 : certOK3 1249 [1831, 2392, 14372, 112557, 1158, 96, 2634768555] = true := ok1249_1831C.down
private def ok1249_1847C : PLift (certOK3 1249 [1847, 2383, 14248, 109660, 1158, 96, 2657767035] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1847 : certOK3 1249 [1847, 2383, 14248, 109660, 1158, 96, 2657767035] = true := ok1249_1847C.down
private def ok1249_1861C : PLift (certOK3 1249 [1861, 2376, 14140, 107206, 1158, 96, 2677890705] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1861 : certOK3 1249 [1861, 2376, 14140, 107206, 1158, 96, 2677890705] = true := ok1249_1861C.down
private def ok1249_1867C : PLift (certOK3 1249 [1867, 2372, 14095, 106177, 1158, 96, 2686515135] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1867 : certOK3 1249 [1867, 2372, 14095, 106177, 1158, 96, 2686515135] = true := ok1249_1867C.down
private def ok1249_1871C : PLift (certOK3 1249 [1871, 2370, 14065, 105498, 1158, 96, 2692264755] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1871 : certOK3 1249 [1871, 2370, 14065, 105498, 1158, 96, 2692264755] = true := ok1249_1871C.down
private def ok1249_1873C : PLift (certOK3 1249 [1873, 2369, 14050, 105161, 1158, 96, 2695139565] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1873 : certOK3 1249 [1873, 2369, 14050, 105161, 1158, 96, 2695139565] = true := ok1249_1873C.down
private def ok1249_1877C : PLift (certOK3 1249 [1877, 2367, 14020, 104491, 1158, 96, 2700889185] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1877 : certOK3 1249 [1877, 2367, 14020, 104491, 1158, 96, 2700889185] = true := ok1249_1877C.down
private def ok1249_1879C : PLift (certOK3 1249 [1879, 2366, 14005, 104158, 1158, 96, 2703763995] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1879 : certOK3 1249 [1879, 2366, 14005, 104158, 1158, 96, 2703763995] = true := ok1249_1879C.down
private def ok1249_1889C : PLift (certOK3 1249 [1889, 2361, 13931, 102514, 1158, 96, 2718138045] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1889 : certOK3 1249 [1889, 2361, 13931, 102514, 1158, 96, 2718138045] = true := ok1249_1889C.down
private def ok1249_1901C : PLift (certOK3 1249 [1901, 2354, 13843, 100587, 1158, 96, 2735386905] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1901 : certOK3 1249 [1901, 2354, 13843, 100587, 1158, 96, 2735386905] = true := ok1249_1901C.down
private def ok1249_1907C : PLift (certOK3 1249 [1907, 2351, 13800, 99642, 1158, 96, 2744011335] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1907 : certOK3 1249 [1907, 2351, 13800, 99642, 1158, 96, 2744011335] = true := ok1249_1907C.down
private def ok1249_1913C : PLift (certOK3 1249 [1913, 2348, 13756, 98708, 1158, 96, 2752635765] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1913 : certOK3 1249 [1913, 2348, 13756, 98708, 1158, 96, 2752635765] = true := ok1249_1913C.down
private def ok1249_1931C : PLift (certOK3 1249 [1931, 2339, 13628, 95976, 1158, 96, 2778509055] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1931 : certOK3 1249 [1931, 2339, 13628, 95976, 1158, 96, 2778509055] = true := ok1249_1931C.down
private def ok1249_1933C : PLift (certOK3 1249 [1933, 2338, 13614, 95679, 1158, 96, 2781383865] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1933 : certOK3 1249 [1933, 2338, 13614, 95679, 1158, 96, 2781383865] = true := ok1249_1933C.down
private def ok1249_1949C : PLift (certOK3 1249 [1949, 2331, 13502, 93344, 1158, 96, 2804382345] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1949 : certOK3 1249 [1949, 2331, 13502, 93344, 1158, 96, 2804382345] = true := ok1249_1949C.down
private def ok1249_1951C : PLift (certOK3 1249 [1951, 2330, 13489, 93058, 1158, 96, 2807257155] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1951 : certOK3 1249 [1951, 2330, 13489, 93058, 1158, 96, 2807257155] = true := ok1249_1951C.down
private def ok1249_1973C : PLift (certOK3 1249 [1973, 2319, 13338, 89982, 1158, 96, 2838880065] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1973 : certOK3 1249 [1973, 2319, 13338, 89982, 1158, 96, 2838880065] = true := ok1249_1973C.down
private def ok1249_1979C : PLift (certOK3 1249 [1979, 2317, 13298, 89167, 1158, 96, 2847504495] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1979 : certOK3 1249 [1979, 2317, 13298, 89167, 1158, 96, 2847504495] = true := ok1249_1979C.down
private def ok1249_1987C : PLift (certOK3 1249 [1987, 2313, 13244, 88096, 1158, 96, 2859003735] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1987 : certOK3 1249 [1987, 2313, 13244, 88096, 1158, 96, 2859003735] = true := ok1249_1987C.down
private def ok1249_1993C : PLift (certOK3 1249 [1993, 2310, 13204, 87303, 1158, 96, 2867628165] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1993 : certOK3 1249 [1993, 2310, 13204, 87303, 1158, 96, 2867628165] = true := ok1249_1993C.down
private def ok1249_1997C : PLift (certOK3 1249 [1997, 2309, 13178, 86780, 1158, 96, 2873377785] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1997 : certOK3 1249 [1997, 2309, 13178, 86780, 1158, 96, 2873377785] = true := ok1249_1997C.down
private def ok1249_1999C : PLift (certOK3 1249 [1999, 2308, 13165, 86520, 1158, 96, 2876252595] = true) := ⟨by decide +kernel⟩
private lemma ok1249_1999 : certOK3 1249 [1999, 2308, 13165, 86520, 1158, 96, 2876252595] = true := ok1249_1999C.down
private def ok1249_2003C : PLift (certOK3 1249 [2003, 2306, 13139, 86003, 1158, 96, 2882002215] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2003 : certOK3 1249 [2003, 2306, 13139, 86003, 1158, 96, 2882002215] = true := ok1249_2003C.down
private def ok1249_2011C : PLift (certOK3 1249 [2011, 2302, 13086, 84982, 1158, 96, 2893501455] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2011 : certOK3 1249 [2011, 2302, 13086, 84982, 1158, 96, 2893501455] = true := ok1249_2011C.down
private def ok1249_2017C : PLift (certOK3 1249 [2017, 2300, 13047, 84227, 1158, 96, 2902125885] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2017 : certOK3 1249 [2017, 2300, 13047, 84227, 1158, 96, 2902125885] = true := ok1249_2017C.down
private def ok1249_2027C : PLift (certOK3 1249 [2027, 2295, 12983, 82987, 1158, 96, 2916499935] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2027 : certOK3 1249 [2027, 2295, 12983, 82987, 1158, 96, 2916499935] = true := ok1249_2027C.down
private def ok1249_2029C : PLift (certOK3 1249 [2029, 2295, 12970, 82743, 1158, 96, 2919374745] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2029 : certOK3 1249 [2029, 2295, 12970, 82743, 1158, 96, 2919374745] = true := ok1249_2029C.down
private def ok1249_2039C : PLift (certOK3 1249 [2039, 2290, 12907, 81532, 1158, 96, 2933748795] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2039 : certOK3 1249 [2039, 2290, 12907, 81532, 1158, 96, 2933748795] = true := ok1249_2039C.down
private def ok1249_2053C : PLift (certOK3 1249 [2053, 2285, 12819, 79877, 1158, 96, 2953872465] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2053 : certOK3 1249 [2053, 2285, 12819, 79877, 1158, 96, 2953872465] = true := ok1249_2053C.down
private def ok1249_2063C : PLift (certOK3 1249 [2063, 2280, 12757, 78722, 1158, 96, 2968246515] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2063 : certOK3 1249 [2063, 2280, 12757, 78722, 1158, 96, 2968246515] = true := ok1249_2063C.down
private def ok1249_2069C : PLift (certOK3 1249 [2069, 2278, 12720, 78040, 1158, 96, 2976870945] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2069 : certOK3 1249 [2069, 2278, 12720, 78040, 1158, 96, 2976870945] = true := ok1249_2069C.down
private def ok1249_2081C : PLift (certOK3 1249 [2081, 2273, 12646, 76699, 1158, 96, 2994119805] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2081 : certOK3 1249 [2081, 2273, 12646, 76699, 1158, 96, 2994119805] = true := ok1249_2081C.down
private def ok1249_2083C : PLift (certOK3 1249 [2083, 2272, 12634, 76479, 1158, 96, 2996994615] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2083 : certOK3 1249 [2083, 2272, 12634, 76479, 1158, 96, 2996994615] = true := ok1249_2083C.down
private def ok1249_2087C : PLift (certOK3 1249 [2087, 2271, 12610, 76040, 1158, 96, 3002744235] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2087 : certOK3 1249 [2087, 2271, 12610, 76040, 1158, 96, 3002744235] = true := ok1249_2087C.down
private def ok1249_2089C : PLift (certOK3 1249 [2089, 2270, 12598, 75822, 1158, 96, 3005619045] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2089 : certOK3 1249 [2089, 2270, 12598, 75822, 1158, 96, 3005619045] = true := ok1249_2089C.down
private def ok1249_2099C : PLift (certOK3 1249 [2099, 2266, 12538, 74745, 1158, 96, 3019993095] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2099 : certOK3 1249 [2099, 2266, 12538, 74745, 1158, 96, 3019993095] = true := ok1249_2099C.down
private def ok1249_2111C : PLift (certOK3 1249 [2111, 2261, 12467, 73479, 1158, 96, 3037241955] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2111 : certOK3 1249 [2111, 2261, 12467, 73479, 1158, 96, 3037241955] = true := ok1249_2111C.down
private def ok1249_2113C : PLift (certOK3 1249 [2113, 2261, 12455, 73270, 1158, 96, 3040116765] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2113 : certOK3 1249 [2113, 2261, 12455, 73270, 1158, 96, 3040116765] = true := ok1249_2113C.down
private def ok1249_2129C : PLift (certOK3 1249 [2129, 2255, 12361, 71632, 1158, 96, 3063115245] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2129 : certOK3 1249 [2129, 2255, 12361, 71632, 1158, 96, 3063115245] = true := ok1249_2129C.down
private def ok1249_2131C : PLift (certOK3 1249 [2131, 2254, 12350, 71431, 1158, 96, 3065990055] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2131 : certOK3 1249 [2131, 2254, 12350, 71431, 1158, 96, 3065990055] = true := ok1249_2131C.down
private def ok1249_2137C : PLift (certOK3 1249 [2137, 2252, 12315, 70832, 1158, 96, 3074614485] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2137 : certOK3 1249 [2137, 2252, 12315, 70832, 1158, 96, 3074614485] = true := ok1249_2137C.down
private def ok1249_2141C : PLift (certOK3 1249 [2141, 2250, 12292, 70436, 1158, 96, 3080364105] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2141 : certOK3 1249 [2141, 2250, 12292, 70436, 1158, 96, 3080364105] = true := ok1249_2141C.down
private def ok1249_2143C : PLift (certOK3 1249 [2143, 2249, 12281, 70239, 1158, 96, 3083238915] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2143 : certOK3 1249 [2143, 2249, 12281, 70239, 1158, 96, 3083238915] = true := ok1249_2143C.down
private def ok1249_2153C : PLift (certOK3 1249 [2153, 2246, 12224, 69266, 1158, 96, 3097612965] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2153 : certOK3 1249 [2153, 2246, 12224, 69266, 1158, 96, 3097612965] = true := ok1249_2153C.down
private def ok1249_2161C : PLift (certOK3 1249 [2161, 2243, 12178, 68500, 1158, 96, 3109112205] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2161 : certOK3 1249 [2161, 2243, 12178, 68500, 1158, 96, 3109112205] = true := ok1249_2161C.down
private def ok1249_2179C : PLift (certOK3 1249 [2179, 2236, 12078, 66818, 1158, 96, 3134985495] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2179 : certOK3 1249 [2179, 2236, 12078, 66818, 1158, 96, 3134985495] = true := ok1249_2179C.down
private def ok1249_2203C : PLift (certOK3 1249 [2203, 2228, 11946, 64660, 1158, 96, 3169483215] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2203 : certOK3 1249 [2203, 2228, 11946, 64660, 1158, 96, 3169483215] = true := ok1249_2203C.down
private def ok1249_2207C : PLift (certOK3 1249 [2207, 2227, 11925, 64309, 1158, 96, 3175232835] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2207 : certOK3 1249 [2207, 2227, 11925, 64309, 1158, 96, 3175232835] = true := ok1249_2207C.down
private def ok1249_2213C : PLift (certOK3 1249 [2213, 2225, 11892, 63788, 1158, 96, 3183857265] = true) := ⟨by decide +kernel⟩
private lemma ok1249_2213 : certOK3 1249 [2213, 2225, 11892, 63788, 1158, 96, 3183857265] = true := ok1249_2213C.down

private def window1249C : PLift (windowOK4 1249 1251 2220 [1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213] = true) := ⟨by decide +kernel⟩

private lemma chain1249 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1249,1,false)] (1249 + 2) 4 (10^21) := by
  refine linkG4 window1249C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1249_1259, boxG3 ok1249_1277, boxG3 ok1249_1279, boxG3 ok1249_1283, boxG3 ok1249_1289, boxG3 ok1249_1291, boxG3 ok1249_1297, boxG3 ok1249_1301, boxG3 ok1249_1303, boxG3 ok1249_1307, boxG3 ok1249_1319, boxG3 ok1249_1321, boxG3 ok1249_1327, boxG3 ok1249_1361, boxG3 ok1249_1367, boxG3 ok1249_1373, boxG3 ok1249_1381, boxG3 ok1249_1399, boxG3 ok1249_1409, boxG3 ok1249_1423, boxG3 ok1249_1427, boxG3 ok1249_1429, boxG3 ok1249_1433, boxG3 ok1249_1439, boxG3 ok1249_1447, boxG3 ok1249_1451, boxG3 ok1249_1453, boxG3 ok1249_1459, boxG3 ok1249_1471, boxG3 ok1249_1481, boxG3 ok1249_1483, boxG3 ok1249_1487, boxG3 ok1249_1489, boxG3 ok1249_1493, boxG3 ok1249_1499, boxG3 ok1249_1511, boxG3 ok1249_1523, boxG3 ok1249_1531, boxG3 ok1249_1543, boxG3 ok1249_1549, boxG3 ok1249_1553, boxG3 ok1249_1559, boxG3 ok1249_1567, boxG3 ok1249_1571, boxG3 ok1249_1579, boxG3 ok1249_1583, boxG3 ok1249_1597, boxG3 ok1249_1601, boxG3 ok1249_1607, boxG3 ok1249_1609, boxG3 ok1249_1613, boxG3 ok1249_1619, boxG3 ok1249_1621, boxG3 ok1249_1627, boxG3 ok1249_1637, boxG3 ok1249_1657, boxG3 ok1249_1663, boxG3 ok1249_1667, boxG3 ok1249_1669, boxG3 ok1249_1693, boxG3 ok1249_1697, boxG3 ok1249_1699, boxG3 ok1249_1709, boxG3 ok1249_1721, boxG3 ok1249_1723, boxG3 ok1249_1733, boxG3 ok1249_1741, boxG3 ok1249_1747, boxG3 ok1249_1753, boxG3 ok1249_1759, boxG3 ok1249_1777, boxG3 ok1249_1783, boxG3 ok1249_1787, boxG3 ok1249_1789, boxG3 ok1249_1801, boxG3 ok1249_1811, boxG3 ok1249_1823, boxG3 ok1249_1831, boxG3 ok1249_1847, boxG3 ok1249_1861, boxG3 ok1249_1867, boxG3 ok1249_1871, boxG3 ok1249_1873, boxG3 ok1249_1877, boxG3 ok1249_1879, boxG3 ok1249_1889, boxG3 ok1249_1901, boxG3 ok1249_1907, boxG3 ok1249_1913, boxG3 ok1249_1931, boxG3 ok1249_1933, boxG3 ok1249_1949, boxG3 ok1249_1951, boxG3 ok1249_1973, boxG3 ok1249_1979, boxG3 ok1249_1987, boxG3 ok1249_1993, boxG3 ok1249_1997, boxG3 ok1249_1999, boxG3 ok1249_2003, boxG3 ok1249_2011, boxG3 ok1249_2017, boxG3 ok1249_2027, boxG3 ok1249_2029, boxG3 ok1249_2039, boxG3 ok1249_2053, boxG3 ok1249_2063, boxG3 ok1249_2069, boxG3 ok1249_2081, boxG3 ok1249_2083, boxG3 ok1249_2087, boxG3 ok1249_2089, boxG3 ok1249_2099, boxG3 ok1249_2111, boxG3 ok1249_2113, boxG3 ok1249_2129, boxG3 ok1249_2131, boxG3 ok1249_2137, boxG3 ok1249_2141, boxG3 ok1249_2143, boxG3 ok1249_2153, boxG3 ok1249_2161, boxG3 ok1249_2179, boxG3 ok1249_2203, boxG3 ok1249_2207, boxG3 ok1249_2213]

private def ok1259_1277C : PLift (certOK3 1259 [1277, 2932, 20520, 328687, 3694, 308, 1853141955] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1277 : certOK3 1259 [1277, 2932, 20520, 328687, 3694, 308, 1853141955] = true := ok1259_1277C.down
private def ok1259_1279C : PLift (certOK3 1259 [1279, 2929, 20488, 327150, 3696, 308, 1856039745] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1279 : certOK3 1259 [1279, 2929, 20488, 327150, 3696, 308, 1856039745] = true := ok1259_1279C.down
private def ok1259_1283C : PLift (certOK3 1259 [1283, 2922, 20424, 324104, 3700, 308, 1861835325] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1283 : certOK3 1259 [1283, 2922, 20424, 324104, 3700, 308, 1861835325] = true := ok1259_1283C.down
private def ok1259_1289C : PLift (certOK3 1259 [1289, 2911, 20329, 319606, 3706, 309, 1870528695] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1289 : certOK3 1259 [1289, 2911, 20329, 319606, 3706, 309, 1870528695] = true := ok1259_1289C.down
private def ok1259_1291C : PLift (certOK3 1259 [1291, 2908, 20298, 318125, 3708, 309, 1873426485] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1291 : certOK3 1259 [1291, 2908, 20298, 318125, 3708, 309, 1873426485] = true := ok1259_1291C.down
private def ok1259_1297C : PLift (certOK3 1259 [1297, 2898, 20204, 313738, 3714, 309, 1882119855] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1297 : certOK3 1259 [1297, 2898, 20204, 313738, 3714, 309, 1882119855] = true := ok1259_1297C.down
private def ok1259_1301C : PLift (certOK3 1259 [1301, 2891, 20142, 310857, 3718, 310, 1887915435] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1301 : certOK3 1259 [1301, 2891, 20142, 310857, 3718, 310, 1887915435] = true := ok1259_1301C.down
private def ok1259_1303C : PLift (certOK3 1259 [1303, 2888, 20111, 309430, 3720, 310, 1890813225] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1303 : certOK3 1259 [1303, 2888, 20111, 309430, 3720, 310, 1890813225] = true := ok1259_1303C.down
private def ok1259_1307C : PLift (certOK3 1259 [1307, 2881, 20049, 306602, 3724, 310, 1896608805] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1307 : certOK3 1259 [1307, 2881, 20049, 306602, 3724, 310, 1896608805] = true := ok1259_1307C.down
private def ok1259_1319C : PLift (certOK3 1259 [1319, 2862, 19867, 298322, 3736, 311, 1913995545] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1319 : certOK3 1259 [1319, 2862, 19867, 298322, 3736, 311, 1913995545] = true := ok1259_1319C.down
private def ok1259_1321C : PLift (certOK3 1259 [1321, 2859, 19837, 296971, 3738, 311, 1916893335] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1321 : certOK3 1259 [1321, 2859, 19837, 296971, 3738, 311, 1916893335] = true := ok1259_1321C.down
private def ok1259_1327C : PLift (certOK3 1259 [1327, 2850, 19747, 292967, 3744, 312, 1925586705] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1327 : certOK3 1259 [1327, 2850, 19747, 292967, 3744, 312, 1925586705] = true := ok1259_1327C.down
private def ok1259_1361C : PLift (certOK3 1259 [1361, 2800, 19254, 271585, 3775, 315, 1974849135] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1361 : certOK3 1259 [1361, 2800, 19254, 271585, 3775, 315, 1974849135] = true := ok1259_1361C.down
private def ok1259_1367C : PLift (certOK3 1259 [1367, 2791, 19170, 268030, 3780, 315, 1983542505] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1367 : certOK3 1259 [1367, 2791, 19170, 268030, 3780, 315, 1983542505] = true := ok1259_1367C.down
private def ok1259_1373C : PLift (certOK3 1259 [1373, 2783, 19086, 264537, 3780, 315, 1992235875] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1373 : certOK3 1259 [1373, 2783, 19086, 264537, 3780, 315, 1992235875] = true := ok1259_1373C.down
private def ok1259_1381C : PLift (certOK3 1259 [1381, 2772, 18976, 259973, 1158, 96, 2003827035] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1381 : certOK3 1259 [1381, 2772, 18976, 259973, 1158, 96, 2003827035] = true := ok1259_1381C.down
private def ok1259_1399C : PLift (certOK3 1259 [1399, 2748, 18732, 250080, 1158, 96, 2029907145] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1399 : certOK3 1259 [1399, 2748, 18732, 250080, 1158, 96, 2029907145] = true := ok1259_1399C.down
private def ok1259_1409C : PLift (certOK3 1259 [1409, 2736, 18599, 244801, 1158, 96, 2044396095] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1409 : certOK3 1259 [1409, 2736, 18599, 244801, 1158, 96, 2044396095] = true := ok1259_1409C.down
private def ok1259_1423C : PLift (certOK3 1259 [1423, 2718, 18416, 237656, 1158, 96, 2064680625] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1423 : certOK3 1259 [1423, 2718, 18416, 237656, 1158, 96, 2064680625] = true := ok1259_1423C.down
private def ok1259_1427C : PLift (certOK3 1259 [1427, 2714, 18365, 235666, 1158, 96, 2070476205] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1427 : certOK3 1259 [1427, 2714, 18365, 235666, 1158, 96, 2070476205] = true := ok1259_1427C.down
private def ok1259_1429C : PLift (certOK3 1259 [1429, 2711, 18339, 234680, 1158, 96, 2073373995] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1429 : certOK3 1259 [1429, 2711, 18339, 234680, 1158, 96, 2073373995] = true := ok1259_1429C.down
private def ok1259_1433C : PLift (certOK3 1259 [1433, 2706, 18288, 232722, 1158, 96, 2079169575] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1433 : certOK3 1259 [1433, 2706, 18288, 232722, 1158, 96, 2079169575] = true := ok1259_1433C.down
private def ok1259_1439C : PLift (certOK3 1259 [1439, 2699, 18211, 229828, 1158, 96, 2087862945] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1439 : certOK3 1259 [1439, 2699, 18211, 229828, 1158, 96, 2087862945] = true := ok1259_1439C.down
private def ok1259_1447C : PLift (certOK3 1259 [1447, 2690, 18111, 226042, 1158, 96, 2099454105] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1447 : certOK3 1259 [1447, 2690, 18111, 226042, 1158, 96, 2099454105] = true := ok1259_1447C.down
private def ok1259_1451C : PLift (certOK3 1259 [1451, 2685, 18061, 224180, 1158, 96, 2105249685] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1451 : certOK3 1259 [1451, 2685, 18061, 224180, 1158, 96, 2105249685] = true := ok1259_1451C.down
private def ok1259_1453C : PLift (certOK3 1259 [1453, 2683, 18036, 223257, 1158, 96, 2108147475] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1453 : certOK3 1259 [1453, 2683, 18036, 223257, 1158, 96, 2108147475] = true := ok1259_1453C.down
private def ok1259_1459C : PLift (certOK3 1259 [1459, 2676, 17962, 220518, 1158, 96, 2116840845] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1459 : certOK3 1259 [1459, 2676, 17962, 220518, 1158, 96, 2116840845] = true := ok1259_1459C.down
private def ok1259_1471C : PLift (certOK3 1259 [1471, 2663, 17816, 215172, 1158, 96, 2134227585] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1471 : certOK3 1259 [1471, 2663, 17816, 215172, 1158, 96, 2134227585] = true := ok1259_1471C.down
private def ok1259_1481C : PLift (certOK3 1259 [1481, 2652, 17695, 210849, 1158, 96, 2148716535] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1481 : certOK3 1259 [1481, 2652, 17695, 210849, 1158, 96, 2148716535] = true := ok1259_1481C.down
private def ok1259_1483C : PLift (certOK3 1259 [1483, 2650, 17672, 209998, 1158, 96, 2151614325] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1483 : certOK3 1259 [1483, 2650, 17672, 209998, 1158, 96, 2151614325] = true := ok1259_1483C.down
private def ok1259_1487C : PLift (certOK3 1259 [1487, 2646, 17624, 208310, 1158, 96, 2157409905] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1487 : certOK3 1259 [1487, 2646, 17624, 208310, 1158, 96, 2157409905] = true := ok1259_1487C.down
private def ok1259_1489C : PLift (certOK3 1259 [1489, 2644, 17600, 207473, 1158, 96, 2160307695] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1489 : certOK3 1259 [1489, 2644, 17600, 207473, 1158, 96, 2160307695] = true := ok1259_1489C.down
private def ok1259_1493C : PLift (certOK3 1259 [1493, 2639, 17553, 205812, 1158, 96, 2166103275] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1493 : certOK3 1259 [1493, 2639, 17553, 205812, 1158, 96, 2166103275] = true := ok1259_1493C.down
private def ok1259_1499C : PLift (certOK3 1259 [1499, 2633, 17483, 203354, 1158, 96, 2174796645] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1499 : certOK3 1259 [1499, 2633, 17483, 203354, 1158, 96, 2174796645] = true := ok1259_1499C.down
private def ok1259_1511C : PLift (certOK3 1259 [1511, 2621, 17344, 198553, 1158, 96, 2192183385] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1511 : certOK3 1259 [1511, 2621, 17344, 198553, 1158, 96, 2192183385] = true := ok1259_1511C.down
private def ok1259_1523C : PLift (certOK3 1259 [1523, 2609, 17208, 193903, 1158, 96, 2209570125] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1523 : certOK3 1259 [1523, 2609, 17208, 193903, 1158, 96, 2209570125] = true := ok1259_1523C.down
private def ok1259_1531C : PLift (certOK3 1259 [1531, 2601, 17118, 190883, 1158, 96, 2221161285] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1531 : certOK3 1259 [1531, 2601, 17118, 190883, 1158, 96, 2221161285] = true := ok1259_1531C.down
private def ok1259_1543C : PLift (certOK3 1259 [1543, 2590, 16985, 186470, 1158, 96, 2238548025] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1543 : certOK3 1259 [1543, 2590, 16985, 186470, 1158, 96, 2238548025] = true := ok1259_1543C.down
private def ok1259_1549C : PLift (certOK3 1259 [1549, 2584, 16919, 184314, 1158, 96, 2247241395] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1549 : certOK3 1259 [1549, 2584, 16919, 184314, 1158, 96, 2247241395] = true := ok1259_1549C.down
private def ok1259_1553C : PLift (certOK3 1259 [1553, 2581, 16876, 182895, 1158, 96, 2253036975] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1553 : certOK3 1259 [1553, 2581, 16876, 182895, 1158, 96, 2253036975] = true := ok1259_1553C.down
private def ok1259_1559C : PLift (certOK3 1259 [1559, 2575, 16811, 180795, 1158, 96, 2261730345] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1559 : certOK3 1259 [1559, 2575, 16811, 180795, 1158, 96, 2261730345] = true := ok1259_1559C.down
private def ok1259_1567C : PLift (certOK3 1259 [1567, 2568, 16725, 178043, 1158, 96, 2273321505] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1567 : certOK3 1259 [1567, 2568, 16725, 178043, 1158, 96, 2273321505] = true := ok1259_1567C.down
private def ok1259_1571C : PLift (certOK3 1259 [1571, 2564, 16682, 176688, 1158, 96, 2279117085] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1571 : certOK3 1259 [1571, 2564, 16682, 176688, 1158, 96, 2279117085] = true := ok1259_1571C.down
private def ok1259_1579C : PLift (certOK3 1259 [1579, 2557, 16598, 174020, 1158, 96, 2290708245] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1579 : certOK3 1259 [1579, 2557, 16598, 174020, 1158, 96, 2290708245] = true := ok1259_1579C.down
private def ok1259_1583C : PLift (certOK3 1259 [1583, 2554, 16556, 172706, 1158, 96, 2296503825] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1583 : certOK3 1259 [1583, 2554, 16556, 172706, 1158, 96, 2296503825] = true := ok1259_1583C.down
private def ok1259_1597C : PLift (certOK3 1259 [1597, 2542, 16411, 168209, 1158, 96, 2316788355] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1597 : certOK3 1259 [1597, 2542, 16411, 168209, 1158, 96, 2316788355] = true := ok1259_1597C.down
private def ok1259_1601C : PLift (certOK3 1259 [1601, 2538, 16370, 166953, 1158, 96, 2322583935] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1601 : certOK3 1259 [1601, 2538, 16370, 166953, 1158, 96, 2322583935] = true := ok1259_1601C.down
private def ok1259_1607C : PLift (certOK3 1259 [1607, 2533, 16309, 165092, 1158, 96, 2331277305] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1607 : certOK3 1259 [1607, 2533, 16309, 165092, 1158, 96, 2331277305] = true := ok1259_1607C.down
private def ok1259_1609C : PLift (certOK3 1259 [1609, 2532, 16289, 164478, 1158, 96, 2334175095] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1609 : certOK3 1259 [1609, 2532, 16289, 164478, 1158, 96, 2334175095] = true := ok1259_1609C.down
private def ok1259_1613C : PLift (certOK3 1259 [1613, 2528, 16248, 163259, 1158, 96, 2339970675] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1613 : certOK3 1259 [1613, 2528, 16248, 163259, 1158, 96, 2339970675] = true := ok1259_1613C.down
private def ok1259_1619C : PLift (certOK3 1259 [1619, 2524, 16188, 161453, 1158, 96, 2348664045] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1619 : certOK3 1259 [1619, 2524, 16188, 161453, 1158, 96, 2348664045] = true := ok1259_1619C.down
private def ok1259_1621C : PLift (certOK3 1259 [1621, 2522, 16168, 160857, 1158, 96, 2351561835] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1621 : certOK3 1259 [1621, 2522, 16168, 160857, 1158, 96, 2351561835] = true := ok1259_1621C.down
private def ok1259_1627C : PLift (certOK3 1259 [1627, 2517, 16109, 159086, 1158, 96, 2360255205] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1627 : certOK3 1259 [1627, 2517, 16109, 159086, 1158, 96, 2360255205] = true := ok1259_1627C.down
private def ok1259_1637C : PLift (certOK3 1259 [1637, 2509, 16010, 156192, 1158, 96, 2374744155] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1637 : certOK3 1259 [1637, 2509, 16010, 156192, 1158, 96, 2374744155] = true := ok1259_1637C.down
private def ok1259_1657C : PLift (certOK3 1259 [1657, 2494, 15817, 150610, 1158, 96, 2403722055] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1657 : certOK3 1259 [1657, 2494, 15817, 150610, 1158, 96, 2403722055] = true := ok1259_1657C.down
private def ok1259_1663C : PLift (certOK3 1259 [1663, 2489, 15760, 148988, 1158, 96, 2412415425] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1663 : certOK3 1259 [1663, 2489, 15760, 148988, 1158, 96, 2412415425] = true := ok1259_1663C.down
private def ok1259_1667C : PLift (certOK3 1259 [1667, 2486, 15722, 147919, 1158, 96, 2418211005] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1667 : certOK3 1259 [1667, 2486, 15722, 147919, 1158, 96, 2418211005] = true := ok1259_1667C.down
private def ok1259_1669C : PLift (certOK3 1259 [1669, 2485, 15703, 147389, 1158, 96, 2421108795] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1669 : certOK3 1259 [1669, 2485, 15703, 147389, 1158, 96, 2421108795] = true := ok1259_1669C.down
private def ok1259_1693C : PLift (certOK3 1259 [1693, 2467, 15481, 141216, 1158, 96, 2455882275] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1693 : certOK3 1259 [1693, 2467, 15481, 141216, 1158, 96, 2455882275] = true := ok1259_1693C.down
private def ok1259_1697C : PLift (certOK3 1259 [1697, 2465, 15444, 140221, 1158, 96, 2461677855] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1697 : certOK3 1259 [1697, 2465, 15444, 140221, 1158, 96, 2461677855] = true := ok1259_1697C.down
private def ok1259_1699C : PLift (certOK3 1259 [1699, 2463, 15426, 139727, 1158, 96, 2464575645] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1699 : certOK3 1259 [1699, 2463, 15426, 139727, 1158, 96, 2464575645] = true := ok1259_1699C.down
private def ok1259_1709C : PLift (certOK3 1259 [1709, 2456, 15336, 137292, 1158, 96, 2479064595] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1709 : certOK3 1259 [1709, 2456, 15336, 137292, 1158, 96, 2479064595] = true := ok1259_1709C.down
private def ok1259_1721C : PLift (certOK3 1259 [1721, 2448, 15229, 134443, 1158, 96, 2496451335] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1721 : certOK3 1259 [1721, 2448, 15229, 134443, 1158, 96, 2496451335] = true := ok1259_1721C.down
private def ok1259_1723C : PLift (certOK3 1259 [1723, 2447, 15212, 133976, 1158, 96, 2499349125] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1723 : certOK3 1259 [1723, 2447, 15212, 133976, 1158, 96, 2499349125] = true := ok1259_1723C.down
private def ok1259_1733C : PLift (certOK3 1259 [1733, 2440, 15124, 131673, 1158, 96, 2513838075] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1733 : certOK3 1259 [1733, 2440, 15124, 131673, 1158, 96, 2513838075] = true := ok1259_1733C.down
private def ok1259_1741C : PLift (certOK3 1259 [1741, 2435, 15054, 129868, 1158, 96, 2525429235] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1741 : certOK3 1259 [1741, 2435, 15054, 129868, 1158, 96, 2525429235] = true := ok1259_1741C.down
private def ok1259_1747C : PLift (certOK3 1259 [1747, 2431, 15003, 128536, 1158, 96, 2534122605] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1747 : certOK3 1259 [1747, 2431, 15003, 128536, 1158, 96, 2534122605] = true := ok1259_1747C.down
private def ok1259_1753C : PLift (certOK3 1259 [1753, 2427, 14951, 127222, 1158, 96, 2542815975] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1753 : certOK3 1259 [1753, 2427, 14951, 127222, 1158, 96, 2542815975] = true := ok1259_1753C.down
private def ok1259_1759C : PLift (certOK3 1259 [1759, 2423, 14900, 125926, 1158, 96, 2551509345] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1759 : certOK3 1259 [1759, 2423, 14900, 125926, 1158, 96, 2551509345] = true := ok1259_1759C.down
private def ok1259_1777C : PLift (certOK3 1259 [1777, 2412, 14750, 122142, 1158, 96, 2577589455] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1777 : certOK3 1259 [1777, 2412, 14750, 122142, 1158, 96, 2577589455] = true := ok1259_1777C.down
private def ok1259_1783C : PLift (certOK3 1259 [1783, 2408, 14700, 120915, 1158, 96, 2586282825] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1783 : certOK3 1259 [1783, 2408, 14700, 120915, 1158, 96, 2586282825] = true := ok1259_1783C.down
private def ok1259_1787C : PLift (certOK3 1259 [1787, 2406, 14667, 120106, 1158, 96, 2592078405] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1787 : certOK3 1259 [1787, 2406, 14667, 120106, 1158, 96, 2592078405] = true := ok1259_1787C.down
private def ok1259_1789C : PLift (certOK3 1259 [1789, 2405, 14651, 119704, 1158, 96, 2594976195] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1789 : certOK3 1259 [1789, 2405, 14651, 119704, 1158, 96, 2594976195] = true := ok1259_1789C.down
private def ok1259_1801C : PLift (certOK3 1259 [1801, 2397, 14553, 117330, 1158, 96, 2612362935] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1801 : certOK3 1259 [1801, 2397, 14553, 117330, 1158, 96, 2612362935] = true := ok1259_1801C.down
private def ok1259_1811C : PLift (certOK3 1259 [1811, 2392, 14473, 115399, 1158, 96, 2626851885] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1811 : certOK3 1259 [1811, 2392, 14473, 115399, 1158, 96, 2626851885] = true := ok1259_1811C.down
private def ok1259_1823C : PLift (certOK3 1259 [1823, 2385, 14378, 113137, 1158, 96, 2644238625] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1823 : certOK3 1259 [1823, 2385, 14378, 113137, 1158, 96, 2644238625] = true := ok1259_1823C.down
private def ok1259_1831C : PLift (certOK3 1259 [1831, 2380, 14315, 111663, 1158, 96, 2655829785] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1831 : certOK3 1259 [1831, 2380, 14315, 111663, 1158, 96, 2655829785] = true := ok1259_1831C.down
private def ok1259_1847C : PLift (certOK3 1259 [1847, 2371, 14191, 108789, 1158, 96, 2679012105] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1847 : certOK3 1259 [1847, 2371, 14191, 108789, 1158, 96, 2679012105] = true := ok1259_1847C.down
private def ok1259_1861C : PLift (certOK3 1259 [1861, 2364, 14084, 106355, 1158, 96, 2699296635] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1861 : certOK3 1259 [1861, 2364, 14084, 106355, 1158, 96, 2699296635] = true := ok1259_1861C.down
private def ok1259_1867C : PLift (certOK3 1259 [1867, 2360, 14039, 105334, 1158, 96, 2707990005] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1867 : certOK3 1259 [1867, 2360, 14039, 105334, 1158, 96, 2707990005] = true := ok1259_1867C.down
private def ok1259_1871C : PLift (certOK3 1259 [1871, 2358, 14009, 104660, 1158, 96, 2713785585] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1871 : certOK3 1259 [1871, 2358, 14009, 104660, 1158, 96, 2713785585] = true := ok1259_1871C.down
private def ok1259_1873C : PLift (certOK3 1259 [1873, 2357, 13994, 104326, 1158, 96, 2716683375] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1873 : certOK3 1259 [1873, 2357, 13994, 104326, 1158, 96, 2716683375] = true := ok1259_1873C.down
private def ok1259_1877C : PLift (certOK3 1259 [1877, 2355, 13964, 103661, 1158, 96, 2722478955] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1877 : certOK3 1259 [1877, 2355, 13964, 103661, 1158, 96, 2722478955] = true := ok1259_1877C.down
private def ok1259_1879C : PLift (certOK3 1259 [1879, 2354, 13949, 103330, 1158, 96, 2725376745] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1879 : certOK3 1259 [1879, 2354, 13949, 103330, 1158, 96, 2725376745] = true := ok1259_1879C.down
private def ok1259_1889C : PLift (certOK3 1259 [1889, 2349, 13876, 101700, 1158, 96, 2739865695] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1889 : certOK3 1259 [1889, 2349, 13876, 101700, 1158, 96, 2739865695] = true := ok1259_1889C.down
private def ok1259_1901C : PLift (certOK3 1259 [1901, 2343, 13788, 99788, 1158, 96, 2757252435] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1901 : certOK3 1259 [1901, 2343, 13788, 99788, 1158, 96, 2757252435] = true := ok1259_1901C.down
private def ok1259_1907C : PLift (certOK3 1259 [1907, 2340, 13745, 98850, 1158, 96, 2765945805] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1907 : certOK3 1259 [1907, 2340, 13745, 98850, 1158, 96, 2765945805] = true := ok1259_1907C.down
private def ok1259_1913C : PLift (certOK3 1259 [1913, 2337, 13702, 97924, 1158, 96, 2774639175] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1913 : certOK3 1259 [1913, 2337, 13702, 97924, 1158, 96, 2774639175] = true := ok1259_1913C.down
private def ok1259_1931C : PLift (certOK3 1259 [1931, 2328, 13574, 95214, 1158, 96, 2800719285] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1931 : certOK3 1259 [1931, 2328, 13574, 95214, 1158, 96, 2800719285] = true := ok1259_1931C.down
private def ok1259_1933C : PLift (certOK3 1259 [1933, 2327, 13560, 94919, 1158, 96, 2803617075] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1933 : certOK3 1259 [1933, 2327, 13560, 94919, 1158, 96, 2803617075] = true := ok1259_1933C.down
private def ok1259_1949C : PLift (certOK3 1259 [1949, 2319, 13449, 92603, 1158, 96, 2826799395] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1949 : certOK3 1259 [1949, 2319, 13449, 92603, 1158, 96, 2826799395] = true := ok1259_1949C.down
private def ok1259_1951C : PLift (certOK3 1259 [1951, 2318, 13435, 92318, 1158, 96, 2829697185] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1951 : certOK3 1259 [1951, 2318, 13435, 92318, 1158, 96, 2829697185] = true := ok1259_1951C.down
private def ok1259_1973C : PLift (certOK3 1259 [1973, 2308, 13285, 89268, 1158, 96, 2861572875] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1973 : certOK3 1259 [1973, 2308, 13285, 89268, 1158, 96, 2861572875] = true := ok1259_1973C.down
private def ok1259_1979C : PLift (certOK3 1259 [1979, 2305, 13245, 88459, 1158, 96, 2870266245] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1979 : certOK3 1259 [1979, 2305, 13245, 88459, 1158, 96, 2870266245] = true := ok1259_1979C.down
private def ok1259_1987C : PLift (certOK3 1259 [1987, 2302, 13192, 87396, 1158, 96, 2881857405] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1987 : certOK3 1259 [1987, 2302, 13192, 87396, 1158, 96, 2881857405] = true := ok1259_1987C.down
private def ok1259_1993C : PLift (certOK3 1259 [1993, 2299, 13152, 86610, 1158, 96, 2890550775] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1993 : certOK3 1259 [1993, 2299, 13152, 86610, 1158, 96, 2890550775] = true := ok1259_1993C.down
private def ok1259_1997C : PLift (certOK3 1259 [1997, 2297, 13126, 86091, 1158, 96, 2896346355] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1997 : certOK3 1259 [1997, 2297, 13126, 86091, 1158, 96, 2896346355] = true := ok1259_1997C.down
private def ok1259_1999C : PLift (certOK3 1259 [1999, 2296, 13112, 85833, 1158, 96, 2899244145] = true) := ⟨by decide +kernel⟩
private lemma ok1259_1999 : certOK3 1259 [1999, 2296, 13112, 85833, 1158, 96, 2899244145] = true := ok1259_1999C.down
private def ok1259_2003C : PLift (certOK3 1259 [2003, 2295, 13086, 85320, 1158, 96, 2905039725] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2003 : certOK3 1259 [2003, 2295, 13086, 85320, 1158, 96, 2905039725] = true := ok1259_2003C.down
private def ok1259_2011C : PLift (certOK3 1259 [2011, 2291, 13034, 84307, 1158, 96, 2916630885] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2011 : certOK3 1259 [2011, 2291, 13034, 84307, 1158, 96, 2916630885] = true := ok1259_2011C.down
private def ok1259_2017C : PLift (certOK3 1259 [2017, 2289, 12995, 83558, 1158, 96, 2925324255] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2017 : certOK3 1259 [2017, 2289, 12995, 83558, 1158, 96, 2925324255] = true := ok1259_2017C.down
private def ok1259_2027C : PLift (certOK3 1259 [2027, 2284, 12931, 82328, 1158, 96, 2939813205] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2027 : certOK3 1259 [2027, 2284, 12931, 82328, 1158, 96, 2939813205] = true := ok1259_2027C.down
private def ok1259_2029C : PLift (certOK3 1259 [2029, 2283, 12919, 82085, 1158, 96, 2942710995] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2029 : certOK3 1259 [2029, 2283, 12919, 82085, 1158, 96, 2942710995] = true := ok1259_2029C.down
private def ok1259_2039C : PLift (certOK3 1259 [2039, 2279, 12855, 80885, 1158, 96, 2957199945] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2039 : certOK3 1259 [2039, 2279, 12855, 80885, 1158, 96, 2957199945] = true := ok1259_2039C.down
private def ok1259_2053C : PLift (certOK3 1259 [2053, 2273, 12768, 79243, 1158, 96, 2977484475] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2053 : certOK3 1259 [2053, 2273, 12768, 79243, 1158, 96, 2977484475] = true := ok1259_2053C.down
private def ok1259_2063C : PLift (certOK3 1259 [2063, 2269, 12706, 78097, 1158, 96, 2991973425] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2063 : certOK3 1259 [2063, 2269, 12706, 78097, 1158, 96, 2991973425] = true := ok1259_2063C.down
private def ok1259_2069C : PLift (certOK3 1259 [2069, 2267, 12669, 77420, 1158, 96, 3000666795] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2069 : certOK3 1259 [2069, 2267, 12669, 77420, 1158, 96, 3000666795] = true := ok1259_2069C.down
private def ok1259_2081C : PLift (certOK3 1259 [2081, 2262, 12596, 76090, 1158, 96, 3018053535] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2081 : certOK3 1259 [2081, 2262, 12596, 76090, 1158, 96, 3018053535] = true := ok1259_2081C.down
private def ok1259_2083C : PLift (certOK3 1259 [2083, 2261, 12584, 75871, 1158, 96, 3020951325] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2083 : certOK3 1259 [2083, 2261, 12584, 75871, 1158, 96, 3020951325] = true := ok1259_2083C.down
private def ok1259_2087C : PLift (certOK3 1259 [2087, 2260, 12560, 75436, 1158, 96, 3026746905] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2087 : certOK3 1259 [2087, 2260, 12560, 75436, 1158, 96, 3026746905] = true := ok1259_2087C.down
private def ok1259_2089C : PLift (certOK3 1259 [2089, 2259, 12548, 75220, 1158, 96, 3029644695] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2089 : certOK3 1259 [2089, 2259, 12548, 75220, 1158, 96, 3029644695] = true := ok1259_2089C.down
private def ok1259_2099C : PLift (certOK3 1259 [2099, 2255, 12488, 74151, 1158, 96, 3044133645] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2099 : certOK3 1259 [2099, 2255, 12488, 74151, 1158, 96, 3044133645] = true := ok1259_2099C.down
private def ok1259_2111C : PLift (certOK3 1259 [2111, 2251, 12417, 72895, 1158, 96, 3061520385] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2111 : certOK3 1259 [2111, 2251, 12417, 72895, 1158, 96, 3061520385] = true := ok1259_2111C.down
private def ok1259_2113C : PLift (certOK3 1259 [2113, 2250, 12405, 72688, 1158, 96, 3064418175] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2113 : certOK3 1259 [2113, 2250, 12405, 72688, 1158, 96, 3064418175] = true := ok1259_2113C.down
private def ok1259_2129C : PLift (certOK3 1259 [2129, 2244, 12312, 71063, 1158, 96, 3087600495] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2129 : certOK3 1259 [2129, 2244, 12312, 71063, 1158, 96, 3087600495] = true := ok1259_2129C.down
private def ok1259_2131C : PLift (certOK3 1259 [2131, 2243, 12301, 70864, 1158, 96, 3090498285] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2131 : certOK3 1259 [2131, 2243, 12301, 70864, 1158, 96, 3090498285] = true := ok1259_2131C.down
private def ok1259_2137C : PLift (certOK3 1259 [2137, 2241, 12266, 70269, 1158, 96, 3099191655] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2137 : certOK3 1259 [2137, 2241, 12266, 70269, 1158, 96, 3099191655] = true := ok1259_2137C.down
private def ok1259_2141C : PLift (certOK3 1259 [2141, 2239, 12243, 69876, 1158, 96, 3104987235] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2141 : certOK3 1259 [2141, 2239, 12243, 69876, 1158, 96, 3104987235] = true := ok1259_2141C.down
private def ok1259_2143C : PLift (certOK3 1259 [2143, 2239, 12232, 69681, 1158, 96, 3107885025] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2143 : certOK3 1259 [2143, 2239, 12232, 69681, 1158, 96, 3107885025] = true := ok1259_2143C.down
private def ok1259_2153C : PLift (certOK3 1259 [2153, 2235, 12175, 68715, 1158, 96, 3122373975] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2153 : certOK3 1259 [2153, 2235, 12175, 68715, 1158, 96, 3122373975] = true := ok1259_2153C.down
private def ok1259_2161C : PLift (certOK3 1259 [2161, 2232, 12130, 67956, 1158, 96, 3133965135] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2161 : certOK3 1259 [2161, 2232, 12130, 67956, 1158, 96, 3133965135] = true := ok1259_2161C.down
private def ok1259_2179C : PLift (certOK3 1259 [2179, 2226, 12030, 66287, 1158, 96, 3160045245] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2179 : certOK3 1259 [2179, 2226, 12030, 66287, 1158, 96, 3160045245] = true := ok1259_2179C.down
private def ok1259_2203C : PLift (certOK3 1259 [2203, 2218, 11899, 64146, 1158, 96, 3194818725] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2203 : certOK3 1259 [2203, 2218, 11899, 64146, 1158, 96, 3194818725] = true := ok1259_2203C.down
private def ok1259_2207C : PLift (certOK3 1259 [2207, 2216, 11877, 63798, 1158, 96, 3200614305] = true) := ⟨by decide +kernel⟩
private lemma ok1259_2207 : certOK3 1259 [2207, 2216, 11877, 63798, 1158, 96, 3200614305] = true := ok1259_2207C.down

private def window1259C : PLift (windowOK4 1259 1261 2213 [1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207] = true) := ⟨by decide +kernel⟩

private lemma chain1259 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] (1259 + 2) 4 (10^21) := by
  refine linkG4 window1259C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1259_1277, boxG3 ok1259_1279, boxG3 ok1259_1283, boxG3 ok1259_1289, boxG3 ok1259_1291, boxG3 ok1259_1297, boxG3 ok1259_1301, boxG3 ok1259_1303, boxG3 ok1259_1307, boxG3 ok1259_1319, boxG3 ok1259_1321, boxG3 ok1259_1327, boxG3 ok1259_1361, boxG3 ok1259_1367, boxG3 ok1259_1373, boxG3 ok1259_1381, boxG3 ok1259_1399, boxG3 ok1259_1409, boxG3 ok1259_1423, boxG3 ok1259_1427, boxG3 ok1259_1429, boxG3 ok1259_1433, boxG3 ok1259_1439, boxG3 ok1259_1447, boxG3 ok1259_1451, boxG3 ok1259_1453, boxG3 ok1259_1459, boxG3 ok1259_1471, boxG3 ok1259_1481, boxG3 ok1259_1483, boxG3 ok1259_1487, boxG3 ok1259_1489, boxG3 ok1259_1493, boxG3 ok1259_1499, boxG3 ok1259_1511, boxG3 ok1259_1523, boxG3 ok1259_1531, boxG3 ok1259_1543, boxG3 ok1259_1549, boxG3 ok1259_1553, boxG3 ok1259_1559, boxG3 ok1259_1567, boxG3 ok1259_1571, boxG3 ok1259_1579, boxG3 ok1259_1583, boxG3 ok1259_1597, boxG3 ok1259_1601, boxG3 ok1259_1607, boxG3 ok1259_1609, boxG3 ok1259_1613, boxG3 ok1259_1619, boxG3 ok1259_1621, boxG3 ok1259_1627, boxG3 ok1259_1637, boxG3 ok1259_1657, boxG3 ok1259_1663, boxG3 ok1259_1667, boxG3 ok1259_1669, boxG3 ok1259_1693, boxG3 ok1259_1697, boxG3 ok1259_1699, boxG3 ok1259_1709, boxG3 ok1259_1721, boxG3 ok1259_1723, boxG3 ok1259_1733, boxG3 ok1259_1741, boxG3 ok1259_1747, boxG3 ok1259_1753, boxG3 ok1259_1759, boxG3 ok1259_1777, boxG3 ok1259_1783, boxG3 ok1259_1787, boxG3 ok1259_1789, boxG3 ok1259_1801, boxG3 ok1259_1811, boxG3 ok1259_1823, boxG3 ok1259_1831, boxG3 ok1259_1847, boxG3 ok1259_1861, boxG3 ok1259_1867, boxG3 ok1259_1871, boxG3 ok1259_1873, boxG3 ok1259_1877, boxG3 ok1259_1879, boxG3 ok1259_1889, boxG3 ok1259_1901, boxG3 ok1259_1907, boxG3 ok1259_1913, boxG3 ok1259_1931, boxG3 ok1259_1933, boxG3 ok1259_1949, boxG3 ok1259_1951, boxG3 ok1259_1973, boxG3 ok1259_1979, boxG3 ok1259_1987, boxG3 ok1259_1993, boxG3 ok1259_1997, boxG3 ok1259_1999, boxG3 ok1259_2003, boxG3 ok1259_2011, boxG3 ok1259_2017, boxG3 ok1259_2027, boxG3 ok1259_2029, boxG3 ok1259_2039, boxG3 ok1259_2053, boxG3 ok1259_2063, boxG3 ok1259_2069, boxG3 ok1259_2081, boxG3 ok1259_2083, boxG3 ok1259_2087, boxG3 ok1259_2089, boxG3 ok1259_2099, boxG3 ok1259_2111, boxG3 ok1259_2113, boxG3 ok1259_2129, boxG3 ok1259_2131, boxG3 ok1259_2137, boxG3 ok1259_2141, boxG3 ok1259_2143, boxG3 ok1259_2153, boxG3 ok1259_2161, boxG3 ok1259_2179, boxG3 ok1259_2203, boxG3 ok1259_2207]


private def band_okC : PLift (bandOK 1249 1277 [1249, 1259] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1249, 1259], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [chain1249, chain1259]

end Erdos470Band1249

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := Erdos470Band1249.bandG5 Erdos470Band1249.band_okC.down Erdos470Band1249.chains
