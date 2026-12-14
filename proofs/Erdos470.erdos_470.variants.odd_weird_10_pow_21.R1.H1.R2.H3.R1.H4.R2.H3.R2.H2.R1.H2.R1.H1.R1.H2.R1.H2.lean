import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1493, 1531).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1493 ≤ A < 1531 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n not covered directly are listed as exceptions
and each is covered by adding the prime p2 (or p3) to a subset. All box data is checked by kernel
computation; the divisor lists are generated and validated inside it.
-/

namespace Erdos470Band1493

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

private def ok1493_1499C : PLift (certOK3 1493 [1499, 2373, 16055, 171482, 4150, 346, 2578365915, 2646, 4146] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1499 : certOK3 1493 [1499, 2373, 16055, 171482, 4150, 346, 2578365915, 2646, 4146] = true := ok1493_1499C.down
private def ok1493_1511C : PLift (certOK3 1493 [1511, 2364, 15927, 167434, 4162, 347, 2598979047, 4158] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1511 : certOK3 1493 [1511, 2364, 15927, 167434, 4162, 347, 2598979047, 4158] = true := ok1493_1511C.down
private def ok1493_1523C : PLift (certOK3 1493 [1523, 2354, 15802, 163512, 4174, 348, 2619592179, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1523 : certOK3 1493 [1523, 2354, 15802, 163512, 4174, 348, 2619592179, 4170] = true := ok1493_1523C.down
private def ok1493_1531C : PLift (certOK3 1493 [1531, 2348, 15719, 160966, 4182, 348, 2633334267] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1531 : certOK3 1493 [1531, 2348, 15719, 160966, 4182, 348, 2633334267] = true := ok1493_1531C.down
private def ok1493_1543C : PLift (certOK3 1493 [1543, 2338, 15597, 157244, 4194, 349, 2653947399] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1543 : certOK3 1493 [1543, 2338, 15597, 157244, 4194, 349, 2653947399] = true := ok1493_1543C.down
private def ok1493_1549C : PLift (certOK3 1493 [1549, 2334, 15537, 155426, 4200, 350, 2664253965, 4194] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1549 : certOK3 1493 [1549, 2334, 15537, 155426, 4200, 350, 2664253965, 4194] = true := ok1493_1549C.down
private def ok1493_1553C : PLift (certOK3 1493 [1553, 2331, 15497, 154230, 4204, 350, 2671125009] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1553 : certOK3 1493 [1553, 2331, 15497, 154230, 4204, 350, 2671125009] = true := ok1493_1553C.down
private def ok1493_1559C : PLift (certOK3 1493 [1559, 2326, 15437, 152458, 4210, 351, 2681431575, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1559 : certOK3 1493 [1559, 2326, 15437, 152458, 4210, 351, 2681431575, 4206] = true := ok1493_1559C.down
private def ok1493_1567C : PLift (certOK3 1493 [1567, 2320, 15358, 150138, 4218, 351, 2695173663] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1567 : certOK3 1493 [1567, 2320, 15358, 150138, 4218, 351, 2695173663] = true := ok1493_1567C.down
private def ok1493_1571C : PLift (certOK3 1493 [1571, 2317, 15319, 148996, 4222, 352, 2702044707, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1571 : certOK3 1493 [1571, 2317, 15319, 148996, 4222, 352, 2702044707, 4218] = true := ok1493_1571C.down
private def ok1493_1579C : PLift (certOK3 1493 [1579, 2312, 15242, 146745, 4230, 352, 2715786795] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1579 : certOK3 1493 [1579, 2312, 15242, 146745, 4230, 352, 2715786795] = true := ok1493_1579C.down
private def ok1493_1583C : PLift (certOK3 1493 [1583, 2309, 15203, 145637, 4234, 353, 2722657839, 4230] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1583 : certOK3 1493 [1583, 2309, 15203, 145637, 4234, 353, 2722657839, 4230] = true := ok1493_1583C.down
private def ok1493_1597C : PLift (certOK3 1493 [1597, 2299, 15070, 141845, 4248, 354, 2746706493, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1597 : certOK3 1493 [1597, 2299, 15070, 141845, 4248, 354, 2746706493, 4242] = true := ok1493_1597C.down
private def ok1493_1601C : PLift (certOK3 1493 [1601, 2296, 15032, 140786, 4252, 354, 2753577537] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1601 : certOK3 1493 [1601, 2296, 15032, 140786, 4252, 354, 2753577537] = true := ok1493_1601C.down
private def ok1493_1607C : PLift (certOK3 1493 [1607, 2292, 14976, 139217, 4258, 355, 2763884103, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1607 : certOK3 1493 [1607, 2292, 14976, 139217, 4258, 355, 2763884103, 4254] = true := ok1493_1607C.down
private def ok1493_1609C : PLift (certOK3 1493 [1609, 2291, 14958, 138699, 4260, 355, 2767319625, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1609 : certOK3 1493 [1609, 2291, 14958, 138699, 4260, 355, 2767319625, 4254] = true := ok1493_1609C.down
private def ok1493_1613C : PLift (certOK3 1493 [1613, 2288, 14921, 137671, 4264, 355, 2774190669] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1613 : certOK3 1493 [1613, 2288, 14921, 137671, 4264, 355, 2774190669] = true := ok1493_1613C.down
private def ok1493_1619C : PLift (certOK3 1493 [1619, 2284, 14865, 136148, 4270, 356, 2784497235, 4266] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1619 : certOK3 1493 [1619, 2284, 14865, 136148, 4270, 356, 2784497235, 4266] = true := ok1493_1619C.down
private def ok1493_1621C : PLift (certOK3 1493 [1621, 2283, 14847, 135645, 4272, 356, 2787932757, 4266] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1621 : certOK3 1493 [1621, 2283, 14847, 135645, 4272, 356, 2787932757, 4266] = true := ok1493_1621C.down
private def ok1493_1627C : PLift (certOK3 1493 [1627, 2279, 14792, 134152, 4278, 356, 2798239323] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1627 : certOK3 1493 [1627, 2279, 14792, 134152, 4278, 356, 2798239323] = true := ok1493_1627C.down
private def ok1493_1637C : PLift (certOK3 1493 [1637, 2272, 14702, 131711, 4288, 357, 2815416933] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1637 : certOK3 1493 [1637, 2272, 14702, 131711, 4288, 357, 2815416933] = true := ok1493_1637C.down
private def ok1493_1657C : PLift (certOK3 1493 [1657, 2260, 14525, 127005, 4308, 359, 2849772153, 4302] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1657 : certOK3 1493 [1657, 2260, 14525, 127005, 4308, 359, 2849772153, 4302] = true := ok1493_1657C.down
private def ok1493_1663C : PLift (certOK3 1493 [1663, 2256, 14472, 125637, 4314, 359, 2860078719] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1663 : certOK3 1493 [1663, 2256, 14472, 125637, 4314, 359, 2860078719] = true := ok1493_1663C.down
private def ok1493_1667C : PLift (certOK3 1493 [1667, 2253, 14438, 124736, 4318, 360, 2866949763, 4314] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1667 : certOK3 1493 [1667, 2253, 14438, 124736, 4318, 360, 2866949763, 4314] = true := ok1493_1667C.down
private def ok1493_1669C : PLift (certOK3 1493 [1669, 2252, 14420, 124289, 4320, 360, 2870385285, 4314] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1669 : certOK3 1493 [1669, 2252, 14420, 124289, 4320, 360, 2870385285, 4314] = true := ok1493_1669C.down
private def ok1493_1693C : PLift (certOK3 1493 [1693, 2238, 14216, 119083, 4344, 362, 2911611549, 4338] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1693 : certOK3 1493 [1693, 2238, 14216, 119083, 4344, 362, 2911611549, 4338] = true := ok1493_1693C.down
private def ok1493_1697C : PLift (certOK3 1493 [1697, 2236, 14183, 118244, 4348, 362, 2918482593] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1697 : certOK3 1493 [1697, 2236, 14183, 118244, 4348, 362, 2918482593] = true := ok1493_1697C.down
private def ok1493_1699C : PLift (certOK3 1493 [1699, 2234, 14166, 117828, 4350, 362, 2921918115] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1699 : certOK3 1493 [1699, 2234, 14166, 117828, 4350, 362, 2921918115] = true := ok1493_1699C.down
private def ok1493_1709C : PLift (certOK3 1493 [1709, 2229, 14083, 115774, 4360, 363, 2939095725] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1709 : certOK3 1493 [1709, 2229, 14083, 115774, 4360, 363, 2939095725] = true := ok1493_1709C.down
private def ok1493_1721C : PLift (certOK3 1493 [1721, 2222, 13985, 113372, 4372, 364, 2959708857] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1721 : certOK3 1493 [1721, 2222, 13985, 113372, 4372, 364, 2959708857] = true := ok1493_1721C.down
private def ok1493_1723C : PLift (certOK3 1493 [1723, 2221, 13969, 112978, 4374, 364, 2963144379] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1723 : certOK3 1493 [1723, 2221, 13969, 112978, 4374, 364, 2963144379] = true := ok1493_1723C.down
private def ok1493_1733C : PLift (certOK3 1493 [1733, 2215, 13888, 111036, 4384, 365, 2980321989] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1733 : certOK3 1493 [1733, 2215, 13888, 111036, 4384, 365, 2980321989] = true := ok1493_1733C.down
private def ok1493_1741C : PLift (certOK3 1493 [1741, 2211, 13824, 109514, 4392, 366, 2994064077, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1741 : certOK3 1493 [1741, 2211, 13824, 109514, 4392, 366, 2994064077, 4386] = true := ok1493_1741C.down
private def ok1493_1747C : PLift (certOK3 1493 [1747, 2208, 13777, 108391, 4398, 366, 3004370643] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1747 : certOK3 1493 [1747, 2208, 13777, 108391, 4398, 366, 3004370643] = true := ok1493_1747C.down
private def ok1493_1753C : PLift (certOK3 1493 [1753, 2205, 13730, 107283, 4404, 367, 3014677209, 4398] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1753 : certOK3 1493 [1753, 2205, 13730, 107283, 4404, 367, 3014677209, 4398] = true := ok1493_1753C.down
private def ok1493_1759C : PLift (certOK3 1493 [1759, 2201, 13683, 106190, 4410, 367, 3024983775] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1759 : certOK3 1493 [1759, 2201, 13683, 106190, 4410, 367, 3024983775] = true := ok1493_1759C.down
private def ok1493_1777C : PLift (certOK3 1493 [1777, 2192, 13545, 102999, 4428, 369, 3055903473, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1777 : certOK3 1493 [1777, 2192, 13545, 102999, 4428, 369, 3055903473, 4422] = true := ok1493_1777C.down
private def ok1493_1783C : PLift (certOK3 1493 [1783, 2189, 13499, 101964, 4434, 369, 3066210039] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1783 : certOK3 1493 [1783, 2189, 13499, 101964, 4434, 369, 3066210039] = true := ok1493_1783C.down
private def ok1493_1787C : PLift (certOK3 1493 [1787, 2187, 13469, 101281, 4438, 370, 3073081083, 4434] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1787 : certOK3 1493 [1787, 2187, 13469, 101281, 4438, 370, 3073081083, 4434] = true := ok1493_1787C.down
private def ok1493_1789C : PLift (certOK3 1493 [1789, 2186, 13454, 100943, 4440, 370, 3076516605, 4434] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1789 : certOK3 1493 [1789, 2186, 13454, 100943, 4440, 370, 3076516605, 4434] = true := ok1493_1789C.down
private def ok1493_1801C : PLift (certOK3 1493 [1801, 2180, 13364, 98940, 4452, 371, 3097129737, 4446] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1801 : certOK3 1493 [1801, 2180, 13364, 98940, 4452, 371, 3097129737, 4446] = true := ok1493_1801C.down
private def ok1493_1811C : PLift (certOK3 1493 [1811, 2175, 13290, 97312, 4462, 372, 3114307347, 4458] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1811 : certOK3 1493 [1811, 2175, 13290, 97312, 4462, 372, 3114307347, 4458] = true := ok1493_1811C.down
private def ok1493_1823C : PLift (certOK3 1493 [1823, 2170, 13203, 95405, 4474, 373, 3134920479, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1823 : certOK3 1493 [1823, 2170, 13203, 95405, 4474, 373, 3134920479, 4470] = true := ok1493_1823C.down
private def ok1493_1831C : PLift (certOK3 1493 [1831, 2166, 13145, 94162, 4482, 373, 3148662567] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1831 : certOK3 1493 [1831, 2166, 13145, 94162, 4482, 373, 3148662567] = true := ok1493_1831C.down
private def ok1493_1847C : PLift (certOK3 1493 [1847, 2159, 13031, 91738, 1158, 96, 3176146743] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1847 : certOK3 1493 [1847, 2159, 13031, 91738, 1158, 96, 3176146743] = true := ok1493_1847C.down
private def ok1493_1861C : PLift (certOK3 1493 [1861, 2152, 12934, 89686, 1158, 96, 3200195397] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1861 : certOK3 1493 [1861, 2152, 12934, 89686, 1158, 96, 3200195397] = true := ok1493_1861C.down
private def ok1493_1867C : PLift (certOK3 1493 [1867, 2150, 12892, 88825, 1158, 96, 3210501963] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1867 : certOK3 1493 [1867, 2150, 12892, 88825, 1158, 96, 3210501963] = true := ok1493_1867C.down
private def ok1493_1871C : PLift (certOK3 1493 [1871, 2148, 12864, 88257, 1158, 96, 3217373007] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1871 : certOK3 1493 [1871, 2148, 12864, 88257, 1158, 96, 3217373007] = true := ok1493_1871C.down
private def ok1493_1873C : PLift (certOK3 1493 [1873, 2147, 12851, 87975, 1158, 96, 3220808529] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1873 : certOK3 1493 [1873, 2147, 12851, 87975, 1158, 96, 3220808529] = true := ok1493_1873C.down
private def ok1493_1877C : PLift (certOK3 1493 [1877, 2145, 12823, 87414, 1158, 96, 3227679573] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1877 : certOK3 1493 [1877, 2145, 12823, 87414, 1158, 96, 3227679573] = true := ok1493_1877C.down
private def ok1493_1879C : PLift (certOK3 1493 [1879, 2144, 12810, 87135, 1158, 96, 3231115095] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1879 : certOK3 1493 [1879, 2144, 12810, 87135, 1158, 96, 3231115095] = true := ok1493_1879C.down
private def ok1493_1889C : PLift (certOK3 1493 [1889, 2140, 12742, 85760, 1158, 96, 3248292705] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1889 : certOK3 1493 [1889, 2140, 12742, 85760, 1158, 96, 3248292705] = true := ok1493_1889C.down
private def ok1493_1901C : PLift (certOK3 1493 [1901, 2135, 12662, 84148, 1158, 96, 3268905837] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1901 : certOK3 1493 [1901, 2135, 12662, 84148, 1158, 96, 3268905837] = true := ok1493_1901C.down
private def ok1493_1907C : PLift (certOK3 1493 [1907, 2132, 12622, 83357, 1158, 96, 3279212403] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1907 : certOK3 1493 [1907, 2132, 12622, 83357, 1158, 96, 3279212403] = true := ok1493_1907C.down
private def ok1493_1913C : PLift (certOK3 1493 [1913, 2130, 12582, 82576, 1158, 96, 3289518969] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1913 : certOK3 1493 [1913, 2130, 12582, 82576, 1158, 96, 3289518969] = true := ok1493_1913C.down
private def ok1493_1931C : PLift (certOK3 1493 [1931, 2122, 12465, 80291, 1158, 96, 3320438667] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1931 : certOK3 1493 [1931, 2122, 12465, 80291, 1158, 96, 3320438667] = true := ok1493_1931C.down
private def ok1493_1933C : PLift (certOK3 1493 [1933, 2122, 12452, 80042, 1158, 96, 3323874189] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1933 : certOK3 1493 [1933, 2122, 12452, 80042, 1158, 96, 3323874189] = true := ok1493_1933C.down
private def ok1493_1949C : PLift (certOK3 1493 [1949, 2115, 12350, 78089, 1158, 96, 3351358365] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1949 : certOK3 1493 [1949, 2115, 12350, 78089, 1158, 96, 3351358365] = true := ok1493_1949C.down
private def ok1493_1951C : PLift (certOK3 1493 [1951, 2115, 12337, 77849, 1158, 96, 3354793887] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1951 : certOK3 1493 [1951, 2115, 12337, 77849, 1158, 96, 3354793887] = true := ok1493_1951C.down
private def ok1493_1973C : PLift (certOK3 1493 [1973, 2106, 12200, 75277, 1158, 96, 3392584629] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1973 : certOK3 1493 [1973, 2106, 12200, 75277, 1158, 96, 3392584629] = true := ok1493_1973C.down
private def ok1493_1979C : PLift (certOK3 1493 [1979, 2104, 12163, 74595, 1158, 96, 3402891195] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1979 : certOK3 1493 [1979, 2104, 12163, 74595, 1158, 96, 3402891195] = true := ok1493_1979C.down
private def ok1493_1987C : PLift (certOK3 1493 [1987, 2101, 12114, 73698, 1158, 96, 3416633283] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1987 : certOK3 1493 [1987, 2101, 12114, 73698, 1158, 96, 3416633283] = true := ok1493_1987C.down
private def ok1493_1993C : PLift (certOK3 1493 [1993, 2099, 12077, 73035, 1158, 96, 3426939849] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1993 : certOK3 1493 [1993, 2099, 12077, 73035, 1158, 96, 3426939849] = true := ok1493_1993C.down
private def ok1493_1997C : PLift (certOK3 1493 [1997, 2097, 12053, 72598, 1158, 96, 3433810893] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1997 : certOK3 1493 [1997, 2097, 12053, 72598, 1158, 96, 3433810893] = true := ok1493_1997C.down
private def ok1493_1999C : PLift (certOK3 1493 [1999, 2096, 12041, 72380, 1158, 96, 3437246415] = true) := ⟨by decide +kernel⟩
private lemma ok1493_1999 : certOK3 1493 [1999, 2096, 12041, 72380, 1158, 96, 3437246415] = true := ok1493_1999C.down
private def ok1493_2003C : PLift (certOK3 1493 [2003, 2095, 12017, 71948, 1158, 96, 3444117459] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2003 : certOK3 1493 [2003, 2095, 12017, 71948, 1158, 96, 3444117459] = true := ok1493_2003C.down
private def ok1493_2011C : PLift (certOK3 1493 [2011, 2092, 11969, 71094, 1158, 96, 3457859547] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2011 : certOK3 1493 [2011, 2092, 11969, 71094, 1158, 96, 3457859547] = true := ok1493_2011C.down
private def ok1493_2017C : PLift (certOK3 1493 [2017, 2090, 11934, 70462, 1158, 96, 3468166113] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2017 : certOK3 1493 [2017, 2090, 11934, 70462, 1158, 96, 3468166113] = true := ok1493_2017C.down
private def ok1493_2027C : PLift (certOK3 1493 [2027, 2086, 11875, 69425, 1158, 96, 3485343723] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2027 : certOK3 1493 [2027, 2086, 11875, 69425, 1158, 96, 3485343723] = true := ok1493_2027C.down
private def ok1493_2029C : PLift (certOK3 1493 [2029, 2086, 11863, 69220, 1158, 96, 3488779245] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2029 : certOK3 1493 [2029, 2086, 11863, 69220, 1158, 96, 3488779245] = true := ok1493_2029C.down
private def ok1493_2039C : PLift (certOK3 1493 [2039, 2082, 11805, 68208, 1158, 96, 3505956855] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2039 : certOK3 1493 [2039, 2082, 11805, 68208, 1158, 96, 3505956855] = true := ok1493_2039C.down
private def ok1493_2053C : PLift (certOK3 1493 [2053, 2077, 11725, 66823, 1158, 96, 3530005509] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2053 : certOK3 1493 [2053, 2077, 11725, 66823, 1158, 96, 3530005509] = true := ok1493_2053C.down
private def ok1493_2063C : PLift (certOK3 1493 [2063, 2074, 11668, 65857, 1158, 96, 3547183119] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2063 : certOK3 1493 [2063, 2074, 11668, 65857, 1158, 96, 3547183119] = true := ok1493_2063C.down
private def ok1493_2069C : PLift (certOK3 1493 [2069, 2072, 11634, 65286, 1158, 96, 3557489685] = true) := ⟨by decide +kernel⟩
private lemma ok1493_2069 : certOK3 1493 [2069, 2072, 11634, 65286, 1158, 96, 3557489685] = true := ok1493_2069C.down

private def window1493C : PLift (windowOK4 1493 1495 2070 [1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069] = true) := ⟨by decide +kernel⟩

private lemma chain1493 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1493,1,false)] (1493 + 2) 4 (10^21) := by
  refine linkG4 window1493C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1493_1499, boxG3 ok1493_1511, boxG3 ok1493_1523, boxG3 ok1493_1531, boxG3 ok1493_1543, boxG3 ok1493_1549, boxG3 ok1493_1553, boxG3 ok1493_1559, boxG3 ok1493_1567, boxG3 ok1493_1571, boxG3 ok1493_1579, boxG3 ok1493_1583, boxG3 ok1493_1597, boxG3 ok1493_1601, boxG3 ok1493_1607, boxG3 ok1493_1609, boxG3 ok1493_1613, boxG3 ok1493_1619, boxG3 ok1493_1621, boxG3 ok1493_1627, boxG3 ok1493_1637, boxG3 ok1493_1657, boxG3 ok1493_1663, boxG3 ok1493_1667, boxG3 ok1493_1669, boxG3 ok1493_1693, boxG3 ok1493_1697, boxG3 ok1493_1699, boxG3 ok1493_1709, boxG3 ok1493_1721, boxG3 ok1493_1723, boxG3 ok1493_1733, boxG3 ok1493_1741, boxG3 ok1493_1747, boxG3 ok1493_1753, boxG3 ok1493_1759, boxG3 ok1493_1777, boxG3 ok1493_1783, boxG3 ok1493_1787, boxG3 ok1493_1789, boxG3 ok1493_1801, boxG3 ok1493_1811, boxG3 ok1493_1823, boxG3 ok1493_1831, boxG3 ok1493_1847, boxG3 ok1493_1861, boxG3 ok1493_1867, boxG3 ok1493_1871, boxG3 ok1493_1873, boxG3 ok1493_1877, boxG3 ok1493_1879, boxG3 ok1493_1889, boxG3 ok1493_1901, boxG3 ok1493_1907, boxG3 ok1493_1913, boxG3 ok1493_1931, boxG3 ok1493_1933, boxG3 ok1493_1949, boxG3 ok1493_1951, boxG3 ok1493_1973, boxG3 ok1493_1979, boxG3 ok1493_1987, boxG3 ok1493_1993, boxG3 ok1493_1997, boxG3 ok1493_1999, boxG3 ok1493_2003, boxG3 ok1493_2011, boxG3 ok1493_2017, boxG3 ok1493_2027, boxG3 ok1493_2029, boxG3 ok1493_2039, boxG3 ok1493_2053, boxG3 ok1493_2063, boxG3 ok1493_2069]

private def ok1499_1511C : PLift (certOK3 1499 [1511, 2359, 15895, 166764, 4168, 347, 2609409705] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1511 : certOK3 1499 [1511, 2359, 15895, 166764, 4168, 347, 2609409705] = true := ok1499_1511C.down
private def ok1499_1523C : PLift (certOK3 1499 [1523, 2349, 15770, 162858, 4180, 348, 2630105565] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1523 : certOK3 1499 [1523, 2349, 15770, 162858, 4180, 348, 2630105565] = true := ok1499_1523C.down
private def ok1499_1531C : PLift (certOK3 1499 [1531, 2343, 15688, 160322, 4188, 349, 2643902805, 4182] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1531 : certOK3 1499 [1531, 2343, 15688, 160322, 4188, 349, 2643902805, 4182] = true := ok1499_1531C.down
private def ok1499_1543C : PLift (certOK3 1499 [1543, 2333, 15566, 156615, 4200, 350, 2664598665, 4194] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1543 : certOK3 1499 [1543, 2333, 15566, 156615, 4200, 350, 2664598665, 4194] = true := ok1499_1543C.down
private def ok1499_1549C : PLift (certOK3 1499 [1549, 2329, 15506, 154804, 4206, 350, 2674946595] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1549 : certOK3 1499 [1549, 2329, 15506, 154804, 4206, 350, 2674946595] = true := ok1499_1549C.down
private def ok1499_1553C : PLift (certOK3 1499 [1553, 2326, 15466, 153613, 4210, 351, 2681845215, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1553 : certOK3 1499 [1553, 2326, 15466, 153613, 4210, 351, 2681845215, 4206] = true := ok1499_1553C.down
private def ok1499_1559C : PLift (certOK3 1499 [1559, 2321, 15406, 151848, 4216, 351, 2692193145] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1559 : certOK3 1499 [1559, 2321, 15406, 151848, 4216, 351, 2692193145] = true := ok1499_1559C.down
private def ok1499_1567C : PLift (certOK3 1499 [1567, 2315, 15328, 149537, 4224, 352, 2705990385, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1567 : certOK3 1499 [1567, 2315, 15328, 149537, 4224, 352, 2705990385, 4218] = true := ok1499_1567C.down
private def ok1499_1571C : PLift (certOK3 1499 [1571, 2313, 15289, 148399, 4228, 352, 2712889005] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1571 : certOK3 1499 [1571, 2313, 15289, 148399, 4228, 352, 2712889005] = true := ok1499_1571C.down
private def ok1499_1579C : PLift (certOK3 1499 [1579, 2307, 15211, 146158, 4236, 353, 2726686245, 4230] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1579 : certOK3 1499 [1579, 2307, 15211, 146158, 4236, 353, 2726686245, 4230] = true := ok1499_1579C.down
private def ok1499_1583C : PLift (certOK3 1499 [1583, 2304, 15173, 145054, 4240, 353, 2733584865] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1583 : certOK3 1499 [1583, 2304, 15173, 145054, 4240, 353, 2733584865] = true := ok1499_1583C.down
private def ok1499_1597C : PLift (certOK3 1499 [1597, 2294, 15040, 141278, 4254, 354, 2757730035] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1597 : certOK3 1499 [1597, 2294, 15040, 141278, 4254, 354, 2757730035] = true := ok1499_1597C.down
private def ok1499_1601C : PLift (certOK3 1499 [1601, 2291, 15002, 140223, 4258, 355, 2764628655, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1601 : certOK3 1499 [1601, 2291, 15002, 140223, 4258, 355, 2764628655, 4254] = true := ok1499_1601C.down
private def ok1499_1607C : PLift (certOK3 1499 [1607, 2287, 14946, 138660, 4264, 355, 2774976585] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1607 : certOK3 1499 [1607, 2287, 14946, 138660, 4264, 355, 2774976585] = true := ok1499_1607C.down
private def ok1499_1609C : PLift (certOK3 1499 [1609, 2286, 14928, 138144, 4266, 355, 2778425895] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1609 : certOK3 1499 [1609, 2286, 14928, 138144, 4266, 355, 2778425895] = true := ok1499_1609C.down
private def ok1499_1613C : PLift (certOK3 1499 [1613, 2283, 14891, 137120, 4270, 356, 2785324515, 4266] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1613 : certOK3 1499 [1613, 2283, 14891, 137120, 4270, 356, 2785324515, 4266] = true := ok1499_1613C.down
private def ok1499_1619C : PLift (certOK3 1499 [1619, 2279, 14836, 135603, 4276, 356, 2795672445] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1619 : certOK3 1499 [1619, 2279, 14836, 135603, 4276, 356, 2795672445] = true := ok1499_1619C.down
private def ok1499_1621C : PLift (certOK3 1499 [1621, 2278, 14817, 135102, 4278, 356, 2799121755] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1621 : certOK3 1499 [1621, 2278, 14817, 135102, 4278, 356, 2799121755] = true := ok1499_1621C.down
private def ok1499_1627C : PLift (certOK3 1499 [1627, 2274, 14763, 133615, 4284, 357, 2809469685, 4278] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1627 : certOK3 1499 [1627, 2274, 14763, 133615, 4284, 357, 2809469685, 4278] = true := ok1499_1627C.down
private def ok1499_1637C : PLift (certOK3 1499 [1637, 2268, 14673, 131184, 4294, 358, 2826716235, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1637 : certOK3 1499 [1637, 2268, 14673, 131184, 4294, 358, 2826716235, 4290] = true := ok1499_1637C.down
private def ok1499_1657C : PLift (certOK3 1499 [1657, 2255, 14496, 126497, 4314, 359, 2861209335] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1657 : certOK3 1499 [1657, 2255, 14496, 126497, 4314, 359, 2861209335] = true := ok1499_1657C.down
private def ok1499_1663C : PLift (certOK3 1499 [1663, 2251, 14443, 125134, 4320, 360, 2871557265, 4314] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1663 : certOK3 1499 [1663, 2251, 14443, 125134, 4320, 360, 2871557265, 4314] = true := ok1499_1663C.down
private def ok1499_1667C : PLift (certOK3 1499 [1667, 2249, 14409, 124237, 4324, 360, 2878455885] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1667 : certOK3 1499 [1667, 2249, 14409, 124237, 4324, 360, 2878455885] = true := ok1499_1667C.down
private def ok1499_1669C : PLift (certOK3 1499 [1669, 2248, 14392, 123791, 4326, 360, 2881905195] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1669 : certOK3 1499 [1669, 2248, 14392, 123791, 4326, 360, 2881905195] = true := ok1499_1669C.down
private def ok1499_1693C : PLift (certOK3 1499 [1693, 2233, 14188, 118607, 4350, 362, 2923296915] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1693 : certOK3 1499 [1693, 2233, 14188, 118607, 4350, 362, 2923296915] = true := ok1499_1693C.down
private def ok1499_1697C : PLift (certOK3 1499 [1697, 2231, 14154, 117771, 4354, 363, 2930195535, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1697 : certOK3 1499 [1697, 2231, 14154, 117771, 4354, 363, 2930195535, 4350] = true := ok1499_1697C.down
private def ok1499_1699C : PLift (certOK3 1499 [1699, 2230, 14138, 117356, 4356, 363, 2933644845, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1699 : certOK3 1499 [1699, 2230, 14138, 117356, 4356, 363, 2933644845, 4350] = true := ok1499_1699C.down
private def ok1499_1709C : PLift (certOK3 1499 [1709, 2224, 14055, 115310, 4366, 364, 2950891395, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1709 : certOK3 1499 [1709, 2224, 14055, 115310, 4366, 364, 2950891395, 4362] = true := ok1499_1709C.down
private def ok1499_1721C : PLift (certOK3 1499 [1721, 2218, 13957, 112918, 4378, 365, 2971587255, 4374] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1721 : certOK3 1499 [1721, 2218, 13957, 112918, 4378, 365, 2971587255, 4374] = true := ok1499_1721C.down
private def ok1499_1723C : PLift (certOK3 1499 [1723, 2216, 13941, 112526, 4380, 365, 2975036565, 4374] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1723 : certOK3 1499 [1723, 2216, 13941, 112526, 4380, 365, 2975036565, 4374] = true := ok1499_1723C.down
private def ok1499_1733C : PLift (certOK3 1499 [1733, 2211, 13860, 110591, 4390, 366, 2992283115, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1733 : certOK3 1499 [1733, 2211, 13860, 110591, 4390, 366, 2992283115, 4386] = true := ok1499_1733C.down
private def ok1499_1741C : PLift (certOK3 1499 [1741, 2207, 13797, 109075, 4398, 366, 3006080355] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1741 : certOK3 1499 [1741, 2207, 13797, 109075, 4398, 366, 3006080355] = true := ok1499_1741C.down
private def ok1499_1747C : PLift (certOK3 1499 [1747, 2203, 13749, 107957, 4404, 367, 3016428285, 4398] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1747 : certOK3 1499 [1747, 2203, 13749, 107957, 4404, 367, 3016428285, 4398] = true := ok1499_1747C.down
private def ok1499_1753C : PLift (certOK3 1499 [1753, 2200, 13702, 106853, 4410, 367, 3026776215] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1753 : certOK3 1499 [1753, 2200, 13702, 106853, 4410, 367, 3026776215] = true := ok1499_1753C.down
private def ok1499_1759C : PLift (certOK3 1499 [1759, 2197, 13656, 105765, 4416, 368, 3037124145, 4410] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1759 : certOK3 1499 [1759, 2197, 13656, 105765, 4416, 368, 3037124145, 4410] = true := ok1499_1759C.down
private def ok1499_1777C : PLift (certOK3 1499 [1777, 2188, 13517, 102587, 4434, 369, 3068167935] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1777 : certOK3 1499 [1777, 2188, 13517, 102587, 4434, 369, 3068167935] = true := ok1499_1777C.down
private def ok1499_1783C : PLift (certOK3 1499 [1783, 2185, 13472, 101556, 4440, 370, 3078515865, 4434] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1783 : certOK3 1499 [1783, 2185, 13472, 101556, 4440, 370, 3078515865, 4434] = true := ok1499_1783C.down
private def ok1499_1787C : PLift (certOK3 1499 [1787, 2183, 13442, 100876, 4444, 370, 3085414485] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1787 : certOK3 1499 [1787, 2183, 13442, 100876, 4444, 370, 3085414485] = true := ok1499_1787C.down
private def ok1499_1789C : PLift (certOK3 1499 [1789, 2182, 13427, 100538, 4446, 370, 3088863795] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1789 : certOK3 1499 [1789, 2182, 13427, 100538, 4446, 370, 3088863795] = true := ok1499_1789C.down
private def ok1499_1801C : PLift (certOK3 1499 [1801, 2176, 13337, 98544, 4458, 371, 3109559655] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1801 : certOK3 1499 [1801, 2176, 13337, 98544, 4458, 371, 3109559655] = true := ok1499_1801C.down
private def ok1499_1811C : PLift (certOK3 1499 [1811, 2171, 13264, 96923, 4468, 372, 3126806205] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1811 : certOK3 1499 [1811, 2171, 13264, 96923, 4468, 372, 3126806205] = true := ok1499_1811C.down
private def ok1499_1823C : PLift (certOK3 1499 [1823, 2165, 13176, 95023, 4480, 373, 3147502065] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1823 : certOK3 1499 [1823, 2165, 13176, 95023, 4480, 373, 3147502065] = true := ok1499_1823C.down
private def ok1499_1831C : PLift (certOK3 1499 [1831, 2162, 13119, 93785, 4488, 374, 3161299305, 4482] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1831 : certOK3 1499 [1831, 2162, 13119, 93785, 4488, 374, 3161299305, 4482] = true := ok1499_1831C.down
private def ok1499_1847C : PLift (certOK3 1499 [1847, 2154, 13005, 91371, 4500, 375, 3188893785] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1847 : certOK3 1499 [1847, 2154, 13005, 91371, 4500, 375, 3188893785] = true := ok1499_1847C.down
private def ok1499_1861C : PLift (certOK3 1499 [1861, 2148, 12908, 89327, 1158, 96, 3213038955] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1861 : certOK3 1499 [1861, 2148, 12908, 89327, 1158, 96, 3213038955] = true := ok1499_1861C.down
private def ok1499_1867C : PLift (certOK3 1499 [1867, 2145, 12866, 88469, 1158, 96, 3223386885] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1867 : certOK3 1499 [1867, 2145, 12866, 88469, 1158, 96, 3223386885] = true := ok1499_1867C.down
private def ok1499_1871C : PLift (certOK3 1499 [1871, 2144, 12839, 87903, 1158, 96, 3230285505] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1871 : certOK3 1499 [1871, 2144, 12839, 87903, 1158, 96, 3230285505] = true := ok1499_1871C.down
private def ok1499_1873C : PLift (certOK3 1499 [1873, 2143, 12825, 87622, 1158, 96, 3233734815] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1873 : certOK3 1499 [1873, 2143, 12825, 87622, 1158, 96, 3233734815] = true := ok1499_1873C.down
private def ok1499_1877C : PLift (certOK3 1499 [1877, 2141, 12798, 87064, 1158, 96, 3240633435] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1877 : certOK3 1499 [1877, 2141, 12798, 87064, 1158, 96, 3240633435] = true := ok1499_1877C.down
private def ok1499_1879C : PLift (certOK3 1499 [1879, 2140, 12784, 86787, 1158, 96, 3244082745] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1879 : certOK3 1499 [1879, 2140, 12784, 86787, 1158, 96, 3244082745] = true := ok1499_1879C.down
private def ok1499_1889C : PLift (certOK3 1499 [1889, 2136, 12716, 85417, 1158, 96, 3261329295] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1889 : certOK3 1499 [1889, 2136, 12716, 85417, 1158, 96, 3261329295] = true := ok1499_1889C.down
private def ok1499_1901C : PLift (certOK3 1499 [1901, 2131, 12636, 83811, 1158, 96, 3282025155] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1901 : certOK3 1499 [1901, 2131, 12636, 83811, 1158, 96, 3282025155] = true := ok1499_1901C.down
private def ok1499_1907C : PLift (certOK3 1499 [1907, 2128, 12596, 83024, 1158, 96, 3292373085] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1907 : certOK3 1499 [1907, 2128, 12596, 83024, 1158, 96, 3292373085] = true := ok1499_1907C.down
private def ok1499_1913C : PLift (certOK3 1499 [1913, 2126, 12557, 82246, 1158, 96, 3302721015] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1913 : certOK3 1499 [1913, 2126, 12557, 82246, 1158, 96, 3302721015] = true := ok1499_1913C.down
private def ok1499_1931C : PLift (certOK3 1499 [1931, 2118, 12440, 79969, 1158, 96, 3333764805] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1931 : certOK3 1499 [1931, 2118, 12440, 79969, 1158, 96, 3333764805] = true := ok1499_1931C.down
private def ok1499_1933C : PLift (certOK3 1499 [1933, 2118, 12427, 79722, 1158, 96, 3337214115] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1933 : certOK3 1499 [1933, 2118, 12427, 79722, 1158, 96, 3337214115] = true := ok1499_1933C.down
private def ok1499_1949C : PLift (certOK3 1499 [1949, 2111, 12325, 77776, 1158, 96, 3364808595] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1949 : certOK3 1499 [1949, 2111, 12325, 77776, 1158, 96, 3364808595] = true := ok1499_1949C.down
private def ok1499_1951C : PLift (certOK3 1499 [1951, 2111, 12312, 77538, 1158, 96, 3368257905] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1951 : certOK3 1499 [1951, 2111, 12312, 77538, 1158, 96, 3368257905] = true := ok1499_1951C.down
private def ok1499_1973C : PLift (certOK3 1499 [1973, 2102, 12175, 74975, 1158, 96, 3406200315] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1973 : certOK3 1499 [1973, 2102, 12175, 74975, 1158, 96, 3406200315] = true := ok1499_1973C.down
private def ok1499_1979C : PLift (certOK3 1499 [1979, 2100, 12138, 74296, 1158, 96, 3416548245] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1979 : certOK3 1499 [1979, 2100, 12138, 74296, 1158, 96, 3416548245] = true := ok1499_1979C.down
private def ok1499_1987C : PLift (certOK3 1499 [1987, 2097, 12090, 73403, 1158, 96, 3430345485] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1987 : certOK3 1499 [1987, 2097, 12090, 73403, 1158, 96, 3430345485] = true := ok1499_1987C.down
private def ok1499_1993C : PLift (certOK3 1499 [1993, 2095, 12053, 72743, 1158, 96, 3440693415] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1993 : certOK3 1499 [1993, 2095, 12053, 72743, 1158, 96, 3440693415] = true := ok1499_1993C.down
private def ok1499_1997C : PLift (certOK3 1499 [1997, 2093, 12029, 72307, 1158, 96, 3447592035] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1997 : certOK3 1499 [1997, 2093, 12029, 72307, 1158, 96, 3447592035] = true := ok1499_1997C.down
private def ok1499_1999C : PLift (certOK3 1499 [1999, 2092, 12017, 72091, 1158, 96, 3451041345] = true) := ⟨by decide +kernel⟩
private lemma ok1499_1999 : certOK3 1499 [1999, 2092, 12017, 72091, 1158, 96, 3451041345] = true := ok1499_1999C.down
private def ok1499_2003C : PLift (certOK3 1499 [2003, 2091, 11993, 71660, 1158, 96, 3457939965] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2003 : certOK3 1499 [2003, 2091, 11993, 71660, 1158, 96, 3457939965] = true := ok1499_2003C.down
private def ok1499_2011C : PLift (certOK3 1499 [2011, 2088, 11945, 70809, 1158, 96, 3471737205] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2011 : certOK3 1499 [2011, 2088, 11945, 70809, 1158, 96, 3471737205] = true := ok1499_2011C.down
private def ok1499_2017C : PLift (certOK3 1499 [2017, 2086, 11910, 70180, 1158, 96, 3482085135] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2017 : certOK3 1499 [2017, 2086, 11910, 70180, 1158, 96, 3482085135] = true := ok1499_2017C.down
private def ok1499_2027C : PLift (certOK3 1499 [2027, 2082, 11851, 69147, 1158, 96, 3499331685] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2027 : certOK3 1499 [2027, 2082, 11851, 69147, 1158, 96, 3499331685] = true := ok1499_2027C.down
private def ok1499_2029C : PLift (certOK3 1499 [2029, 2082, 11839, 68943, 1158, 96, 3502780995] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2029 : certOK3 1499 [2029, 2082, 11839, 68943, 1158, 96, 3502780995] = true := ok1499_2029C.down
private def ok1499_2039C : PLift (certOK3 1499 [2039, 2078, 11781, 67935, 1158, 96, 3520027545] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2039 : certOK3 1499 [2039, 2078, 11781, 67935, 1158, 96, 3520027545] = true := ok1499_2039C.down
private def ok1499_2053C : PLift (certOK3 1499 [2053, 2073, 11701, 66556, 1158, 96, 3544172715] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2053 : certOK3 1499 [2053, 2073, 11701, 66556, 1158, 96, 3544172715] = true := ok1499_2053C.down
private def ok1499_2063C : PLift (certOK3 1499 [2063, 2070, 11644, 65593, 1158, 96, 3561419265] = true) := ⟨by decide +kernel⟩
private lemma ok1499_2063 : certOK3 1499 [2063, 2070, 11644, 65593, 1158, 96, 3561419265] = true := ok1499_2063C.down

private def window1499C : PLift (windowOK4 1499 1501 2067 [1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063] = true) := ⟨by decide +kernel⟩

private lemma chain1499 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1499,1,false)] (1499 + 2) 4 (10^21) := by
  refine linkG4 window1499C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1499_1511, boxG3 ok1499_1523, boxG3 ok1499_1531, boxG3 ok1499_1543, boxG3 ok1499_1549, boxG3 ok1499_1553, boxG3 ok1499_1559, boxG3 ok1499_1567, boxG3 ok1499_1571, boxG3 ok1499_1579, boxG3 ok1499_1583, boxG3 ok1499_1597, boxG3 ok1499_1601, boxG3 ok1499_1607, boxG3 ok1499_1609, boxG3 ok1499_1613, boxG3 ok1499_1619, boxG3 ok1499_1621, boxG3 ok1499_1627, boxG3 ok1499_1637, boxG3 ok1499_1657, boxG3 ok1499_1663, boxG3 ok1499_1667, boxG3 ok1499_1669, boxG3 ok1499_1693, boxG3 ok1499_1697, boxG3 ok1499_1699, boxG3 ok1499_1709, boxG3 ok1499_1721, boxG3 ok1499_1723, boxG3 ok1499_1733, boxG3 ok1499_1741, boxG3 ok1499_1747, boxG3 ok1499_1753, boxG3 ok1499_1759, boxG3 ok1499_1777, boxG3 ok1499_1783, boxG3 ok1499_1787, boxG3 ok1499_1789, boxG3 ok1499_1801, boxG3 ok1499_1811, boxG3 ok1499_1823, boxG3 ok1499_1831, boxG3 ok1499_1847, boxG3 ok1499_1861, boxG3 ok1499_1867, boxG3 ok1499_1871, boxG3 ok1499_1873, boxG3 ok1499_1877, boxG3 ok1499_1879, boxG3 ok1499_1889, boxG3 ok1499_1901, boxG3 ok1499_1907, boxG3 ok1499_1913, boxG3 ok1499_1931, boxG3 ok1499_1933, boxG3 ok1499_1949, boxG3 ok1499_1951, boxG3 ok1499_1973, boxG3 ok1499_1979, boxG3 ok1499_1987, boxG3 ok1499_1993, boxG3 ok1499_1997, boxG3 ok1499_1999, boxG3 ok1499_2003, boxG3 ok1499_2011, boxG3 ok1499_2017, boxG3 ok1499_2027, boxG3 ok1499_2029, boxG3 ok1499_2039, boxG3 ok1499_2053, boxG3 ok1499_2063]

private def ok1511_1523C : PLift (certOK3 1511 [1523, 2339, 15707, 161565, 4192, 349, 2651132337] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1523 : certOK3 1511 [1523, 2339, 15707, 161565, 4192, 349, 2651132337] = true := ok1511_1523C.down
private def ok1511_1531C : PLift (certOK3 1511 [1531, 2333, 15625, 159048, 4200, 350, 2665039881, 4194] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1531 : certOK3 1511 [1531, 2333, 15625, 159048, 4200, 350, 2665039881, 4194] = true := ok1511_1531C.down
private def ok1511_1543C : PLift (certOK3 1511 [1543, 2324, 15504, 155371, 4212, 351, 2685901197, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1543 : certOK3 1511 [1543, 2324, 15504, 155371, 4212, 351, 2685901197, 4206] = true := ok1511_1543C.down
private def ok1511_1549C : PLift (certOK3 1511 [1549, 2319, 15444, 153575, 4218, 351, 2696331855] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1549 : certOK3 1511 [1549, 2319, 15444, 153575, 4218, 351, 2696331855] = true := ok1511_1549C.down
private def ok1511_1553C : PLift (certOK3 1511 [1553, 2316, 15404, 152393, 4222, 352, 2703285627, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1553 : certOK3 1511 [1553, 2316, 15404, 152393, 4222, 352, 2703285627, 4218] = true := ok1511_1553C.down
private def ok1511_1559C : PLift (certOK3 1511 [1559, 2312, 15345, 150642, 4228, 352, 2713716285] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1559 : certOK3 1511 [1559, 2312, 15345, 150642, 4228, 352, 2713716285] = true := ok1511_1559C.down
private def ok1511_1567C : PLift (certOK3 1511 [1567, 2306, 15267, 148350, 4236, 353, 2727623829, 4230] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1567 : certOK3 1511 [1567, 2306, 15267, 148350, 4236, 353, 2727623829, 4230] = true := ok1511_1567C.down
private def ok1511_1571C : PLift (certOK3 1511 [1571, 2303, 15228, 147221, 4240, 353, 2734577601] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1571 : certOK3 1511 [1571, 2303, 15228, 147221, 4240, 353, 2734577601] = true := ok1511_1571C.down
private def ok1511_1579C : PLift (certOK3 1511 [1579, 2297, 15151, 144997, 4248, 354, 2748485145, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1579 : certOK3 1511 [1579, 2297, 15151, 144997, 4248, 354, 2748485145, 4242] = true := ok1511_1579C.down
private def ok1511_1583C : PLift (certOK3 1511 [1583, 2295, 15112, 143902, 4252, 354, 2755438917] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1583 : certOK3 1511 [1583, 2295, 15112, 143902, 4252, 354, 2755438917] = true := ok1511_1583C.down
private def ok1511_1597C : PLift (certOK3 1511 [1597, 2285, 14980, 140156, 4266, 355, 2779777119] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1597 : certOK3 1511 [1597, 2285, 14980, 140156, 4266, 355, 2779777119] = true := ok1511_1597C.down
private def ok1511_1601C : PLift (certOK3 1511 [1601, 2282, 14943, 139109, 4270, 356, 2786730891, 4266] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1601 : certOK3 1511 [1601, 2282, 14943, 139109, 4270, 356, 2786730891, 4266] = true := ok1511_1601C.down
private def ok1511_1607C : PLift (certOK3 1511 [1607, 2278, 14887, 137559, 4276, 356, 2797161549] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1607 : certOK3 1511 [1607, 2278, 14887, 137559, 4276, 356, 2797161549] = true := ok1511_1607C.down
private def ok1511_1609C : PLift (certOK3 1511 [1609, 2277, 14868, 137047, 4278, 356, 2800638435] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1609 : certOK3 1511 [1609, 2277, 14868, 137047, 4278, 356, 2800638435] = true := ok1511_1609C.down
private def ok1511_1613C : PLift (certOK3 1511 [1613, 2274, 14832, 136031, 4282, 357, 2807592207, 4278] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1613 : certOK3 1511 [1613, 2274, 14832, 136031, 4282, 357, 2807592207, 4278] = true := ok1511_1613C.down
private def ok1511_1619C : PLift (certOK3 1511 [1619, 2270, 14777, 134526, 4288, 357, 2818022865] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1619 : certOK3 1511 [1619, 2270, 14777, 134526, 4288, 357, 2818022865] = true := ok1511_1619C.down
private def ok1511_1621C : PLift (certOK3 1511 [1621, 2269, 14758, 134029, 4290, 357, 2821499751] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1621 : certOK3 1511 [1621, 2269, 14758, 134029, 4290, 357, 2821499751] = true := ok1511_1621C.down
private def ok1511_1627C : PLift (certOK3 1511 [1627, 2265, 14704, 132554, 4296, 358, 2831930409, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1627 : certOK3 1511 [1627, 2265, 14704, 132554, 4296, 358, 2831930409, 4290] = true := ok1511_1627C.down
private def ok1511_1637C : PLift (certOK3 1511 [1637, 2259, 14614, 130142, 4306, 359, 2849314839, 4302] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1637 : certOK3 1511 [1637, 2259, 14614, 130142, 4306, 359, 2849314839, 4302] = true := ok1511_1637C.down
private def ok1511_1657C : PLift (certOK3 1511 [1657, 2246, 14438, 125492, 4326, 360, 2884083699] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1657 : certOK3 1511 [1657, 2246, 14438, 125492, 4326, 360, 2884083699] = true := ok1511_1657C.down
private def ok1511_1663C : PLift (certOK3 1511 [1663, 2242, 14386, 124140, 4332, 361, 2894514357, 4326] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1663 : certOK3 1511 [1663, 2242, 14386, 124140, 4332, 361, 2894514357, 4326] = true := ok1511_1663C.down
private def ok1511_1667C : PLift (certOK3 1511 [1667, 2240, 14351, 123250, 4336, 361, 2901468129] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1667 : certOK3 1511 [1667, 2240, 14351, 123250, 4336, 361, 2901468129] = true := ok1511_1667C.down
private def ok1511_1669C : PLift (certOK3 1511 [1669, 2239, 14334, 122808, 4338, 361, 2904945015] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1669 : certOK3 1511 [1669, 2239, 14334, 122808, 4338, 361, 2904945015] = true := ok1511_1669C.down
private def ok1511_1693C : PLift (certOK3 1511 [1693, 2225, 14131, 117665, 4362, 363, 2946667647] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1693 : certOK3 1511 [1693, 2225, 14131, 117665, 4362, 363, 2946667647] = true := ok1511_1693C.down
private def ok1511_1697C : PLift (certOK3 1511 [1697, 2222, 14098, 116836, 4366, 364, 2953621419, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1697 : certOK3 1511 [1697, 2222, 14098, 116836, 4366, 364, 2953621419, 4362] = true := ok1511_1697C.down
private def ok1511_1699C : PLift (certOK3 1511 [1699, 2221, 14081, 116424, 4368, 364, 2957098305, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1699 : certOK3 1511 [1699, 2221, 14081, 116424, 4368, 364, 2957098305, 4362] = true := ok1511_1699C.down
private def ok1511_1709C : PLift (certOK3 1511 [1709, 2216, 13999, 114395, 4378, 365, 2974482735, 4374] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1709 : certOK3 1511 [1709, 2216, 13999, 114395, 4378, 365, 2974482735, 4374] = true := ok1511_1709C.down
private def ok1511_1721C : PLift (certOK3 1511 [1721, 2209, 13901, 112021, 4390, 366, 2995344051, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1721 : certOK3 1511 [1721, 2209, 13901, 112021, 4390, 366, 2995344051, 4386] = true := ok1511_1721C.down
private def ok1511_1723C : PLift (certOK3 1511 [1723, 2208, 13885, 111632, 4392, 366, 2998820937, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1723 : certOK3 1511 [1723, 2208, 13885, 111632, 4392, 366, 2998820937, 4386] = true := ok1511_1723C.down
private def ok1511_1733C : PLift (certOK3 1511 [1733, 2202, 13805, 109713, 4402, 367, 3016205367, 4398] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1733 : certOK3 1511 [1733, 2202, 13805, 109713, 4402, 367, 3016205367, 4398] = true := ok1511_1733C.down
private def ok1511_1741C : PLift (certOK3 1511 [1741, 2198, 13742, 108209, 4410, 367, 3030112911] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1741 : certOK3 1511 [1741, 2198, 13742, 108209, 4410, 367, 3030112911] = true := ok1511_1741C.down
private def ok1511_1747C : PLift (certOK3 1511 [1747, 2195, 13695, 107099, 4416, 368, 3040543569, 4410] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1747 : certOK3 1511 [1747, 2195, 13695, 107099, 4416, 368, 3040543569, 4410] = true := ok1511_1747C.down
private def ok1511_1753C : PLift (certOK3 1511 [1753, 2192, 13648, 106005, 4422, 368, 3050974227] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1753 : certOK3 1511 [1753, 2192, 13648, 106005, 4422, 368, 3050974227] = true := ok1511_1753C.down
private def ok1511_1759C : PLift (certOK3 1511 [1759, 2189, 13601, 104925, 4428, 369, 3061404885, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1759 : certOK3 1511 [1759, 2189, 13601, 104925, 4428, 369, 3061404885, 4422] = true := ok1511_1759C.down
private def ok1511_1777C : PLift (certOK3 1511 [1777, 2179, 13464, 101772, 4446, 370, 3092696859] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1777 : certOK3 1511 [1777, 2179, 13464, 101772, 4446, 370, 3092696859] = true := ok1511_1777C.down
private def ok1511_1783C : PLift (certOK3 1511 [1783, 2176, 13418, 100749, 4452, 371, 3103127517, 4446] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1783 : certOK3 1511 [1783, 2176, 13418, 100749, 4452, 371, 3103127517, 4446] = true := ok1511_1783C.down
private def ok1511_1787C : PLift (certOK3 1511 [1787, 2174, 13388, 100075, 4456, 371, 3110081289] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1787 : certOK3 1511 [1787, 2174, 13388, 100075, 4456, 371, 3110081289] = true := ok1511_1787C.down
private def ok1511_1789C : PLift (certOK3 1511 [1789, 2174, 13373, 99740, 4458, 371, 3113558175] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1789 : certOK3 1511 [1789, 2174, 13373, 99740, 4458, 371, 3113558175] = true := ok1511_1789C.down
private def ok1511_1801C : PLift (certOK3 1511 [1801, 2168, 13284, 97762, 4470, 372, 3134419491] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1801 : certOK3 1511 [1801, 2168, 13284, 97762, 4470, 372, 3134419491] = true := ok1511_1801C.down
private def ok1511_1811C : PLift (certOK3 1511 [1811, 2163, 13211, 96153, 4480, 373, 3151803921] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1811 : certOK3 1511 [1811, 2163, 13211, 96153, 4480, 373, 3151803921] = true := ok1511_1811C.down
private def ok1511_1823C : PLift (certOK3 1511 [1823, 2157, 13124, 94269, 4492, 374, 3172665237] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1823 : certOK3 1511 [1823, 2157, 13124, 94269, 4492, 374, 3172665237] = true := ok1511_1823C.down
private def ok1511_1831C : PLift (certOK3 1511 [1831, 2153, 13067, 93040, 4500, 375, 3186572781, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1831 : certOK3 1511 [1831, 2153, 13067, 93040, 4500, 375, 3186572781, 4494] = true := ok1511_1831C.down
private def ok1511_1847C : PLift (certOK3 1511 [1847, 2146, 12954, 90645, 4516, 376, 3214387869] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1847 : certOK3 1511 [1847, 2146, 12954, 90645, 4516, 376, 3214387869] = true := ok1511_1847C.down
private def ok1511_1861C : PLift (certOK3 1511 [1861, 2140, 12856, 88617, 4530, 377, 3238726071] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1861 : certOK3 1511 [1861, 2140, 12856, 88617, 4530, 377, 3238726071] = true := ok1511_1861C.down
private def ok1511_1867C : PLift (certOK3 1511 [1867, 2137, 12815, 87766, 4536, 378, 3249156729, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1867 : certOK3 1511 [1867, 2137, 12815, 87766, 4536, 378, 3249156729, 4530] = true := ok1511_1867C.down
private def ok1511_1871C : PLift (certOK3 1511 [1871, 2136, 12788, 87205, 4536, 378, 3256110501] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1871 : certOK3 1511 [1871, 2136, 12788, 87205, 4536, 378, 3256110501] = true := ok1511_1871C.down
private def ok1511_1873C : PLift (certOK3 1511 [1873, 2135, 12774, 86927, 4536, 378, 3259587387] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1873 : certOK3 1511 [1873, 2135, 12774, 86927, 4536, 378, 3259587387] = true := ok1511_1873C.down
private def ok1511_1877C : PLift (certOK3 1511 [1877, 2133, 12747, 86373, 4536, 378, 3266541159] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1877 : certOK3 1511 [1877, 2133, 12747, 86373, 4536, 378, 3266541159] = true := ok1511_1877C.down
private def ok1511_1879C : PLift (certOK3 1511 [1879, 2132, 12733, 86097, 1158, 96, 3270018045] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1879 : certOK3 1511 [1879, 2132, 12733, 86097, 1158, 96, 3270018045] = true := ok1511_1879C.down
private def ok1511_1889C : PLift (certOK3 1511 [1889, 2128, 12666, 84739, 1158, 96, 3287402475] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1889 : certOK3 1511 [1889, 2128, 12666, 84739, 1158, 96, 3287402475] = true := ok1511_1889C.down
private def ok1511_1901C : PLift (certOK3 1511 [1901, 2123, 12586, 83146, 1158, 96, 3308263791] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1901 : certOK3 1511 [1901, 2123, 12586, 83146, 1158, 96, 3308263791] = true := ok1511_1901C.down
private def ok1511_1907C : PLift (certOK3 1511 [1907, 2120, 12546, 82364, 1158, 96, 3318694449] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1907 : certOK3 1511 [1907, 2120, 12546, 82364, 1158, 96, 3318694449] = true := ok1511_1907C.down
private def ok1511_1913C : PLift (certOK3 1511 [1913, 2118, 12507, 81593, 1158, 96, 3329125107] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1913 : certOK3 1511 [1913, 2118, 12507, 81593, 1158, 96, 3329125107] = true := ok1511_1913C.down
private def ok1511_1931C : PLift (certOK3 1511 [1931, 2111, 12390, 79334, 1158, 96, 3360417081] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1931 : certOK3 1511 [1931, 2111, 12390, 79334, 1158, 96, 3360417081] = true := ok1511_1931C.down
private def ok1511_1933C : PLift (certOK3 1511 [1933, 2110, 12378, 79089, 1158, 96, 3363893967] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1933 : certOK3 1511 [1933, 2110, 12378, 79089, 1158, 96, 3363893967] = true := ok1511_1933C.down
private def ok1511_1949C : PLift (certOK3 1511 [1949, 2103, 12276, 77159, 1158, 96, 3391709055] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1949 : certOK3 1511 [1949, 2103, 12276, 77159, 1158, 96, 3391709055] = true := ok1511_1949C.down
private def ok1511_1951C : PLift (certOK3 1511 [1951, 2103, 12264, 76922, 1158, 96, 3395185941] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1951 : certOK3 1511 [1951, 2103, 12264, 76922, 1158, 96, 3395185941] = true := ok1511_1951C.down
private def ok1511_1973C : PLift (certOK3 1511 [1973, 2094, 12127, 74380, 1158, 96, 3433431687] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1973 : certOK3 1511 [1973, 2094, 12127, 74380, 1158, 96, 3433431687] = true := ok1511_1973C.down
private def ok1511_1979C : PLift (certOK3 1511 [1979, 2092, 12090, 73706, 1158, 96, 3443862345] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1979 : certOK3 1511 [1979, 2092, 12090, 73706, 1158, 96, 3443862345] = true := ok1511_1979C.down
private def ok1511_1987C : PLift (certOK3 1511 [1987, 2089, 12041, 72820, 1158, 96, 3457769889] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1987 : certOK3 1511 [1987, 2089, 12041, 72820, 1158, 96, 3457769889] = true := ok1511_1987C.down
private def ok1511_1993C : PLift (certOK3 1511 [1993, 2087, 12005, 72165, 1158, 96, 3468200547] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1993 : certOK3 1511 [1993, 2087, 12005, 72165, 1158, 96, 3468200547] = true := ok1511_1993C.down
private def ok1511_1997C : PLift (certOK3 1511 [1997, 2085, 11981, 71733, 1158, 96, 3475154319] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1997 : certOK3 1511 [1997, 2085, 11981, 71733, 1158, 96, 3475154319] = true := ok1511_1997C.down
private def ok1511_1999C : PLift (certOK3 1511 [1999, 2085, 11969, 71518, 1158, 96, 3478631205] = true) := ⟨by decide +kernel⟩
private lemma ok1511_1999 : certOK3 1511 [1999, 2085, 11969, 71518, 1158, 96, 3478631205] = true := ok1511_1999C.down
private def ok1511_2003C : PLift (certOK3 1511 [2003, 2083, 11945, 71091, 1158, 96, 3485584977] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2003 : certOK3 1511 [2003, 2083, 11945, 71091, 1158, 96, 3485584977] = true := ok1511_2003C.down
private def ok1511_2011C : PLift (certOK3 1511 [2011, 2080, 11898, 70247, 1158, 96, 3499492521] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2011 : certOK3 1511 [2011, 2080, 11898, 70247, 1158, 96, 3499492521] = true := ok1511_2011C.down
private def ok1511_2017C : PLift (certOK3 1511 [2017, 2078, 11862, 69622, 1158, 96, 3509923179] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2017 : certOK3 1511 [2017, 2078, 11862, 69622, 1158, 96, 3509923179] = true := ok1511_2017C.down
private def ok1511_2027C : PLift (certOK3 1511 [2027, 2075, 11804, 68598, 1158, 96, 3527307609] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2027 : certOK3 1511 [2027, 2075, 11804, 68598, 1158, 96, 3527307609] = true := ok1511_2027C.down
private def ok1511_2029C : PLift (certOK3 1511 [2029, 2074, 11792, 68395, 1158, 96, 3530784495] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2029 : certOK3 1511 [2029, 2074, 11792, 68395, 1158, 96, 3530784495] = true := ok1511_2029C.down
private def ok1511_2039C : PLift (certOK3 1511 [2039, 2071, 11735, 67395, 1158, 96, 3548168925] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2039 : certOK3 1511 [2039, 2071, 11735, 67395, 1158, 96, 3548168925] = true := ok1511_2039C.down
private def ok1511_2053C : PLift (certOK3 1511 [2053, 2066, 11655, 66027, 1158, 96, 3572507127] = true) := ⟨by decide +kernel⟩
private lemma ok1511_2053 : certOK3 1511 [2053, 2066, 11655, 66027, 1158, 96, 3572507127] = true := ok1511_2053C.down

private def window1511C : PLift (windowOK4 1511 1513 2061 [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053] = true) := ⟨by decide +kernel⟩

private lemma chain1511 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1511,1,false)] (1511 + 2) 4 (10^21) := by
  refine linkG4 window1511C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1511_1523, boxG3 ok1511_1531, boxG3 ok1511_1543, boxG3 ok1511_1549, boxG3 ok1511_1553, boxG3 ok1511_1559, boxG3 ok1511_1567, boxG3 ok1511_1571, boxG3 ok1511_1579, boxG3 ok1511_1583, boxG3 ok1511_1597, boxG3 ok1511_1601, boxG3 ok1511_1607, boxG3 ok1511_1609, boxG3 ok1511_1613, boxG3 ok1511_1619, boxG3 ok1511_1621, boxG3 ok1511_1627, boxG3 ok1511_1637, boxG3 ok1511_1657, boxG3 ok1511_1663, boxG3 ok1511_1667, boxG3 ok1511_1669, boxG3 ok1511_1693, boxG3 ok1511_1697, boxG3 ok1511_1699, boxG3 ok1511_1709, boxG3 ok1511_1721, boxG3 ok1511_1723, boxG3 ok1511_1733, boxG3 ok1511_1741, boxG3 ok1511_1747, boxG3 ok1511_1753, boxG3 ok1511_1759, boxG3 ok1511_1777, boxG3 ok1511_1783, boxG3 ok1511_1787, boxG3 ok1511_1789, boxG3 ok1511_1801, boxG3 ok1511_1811, boxG3 ok1511_1823, boxG3 ok1511_1831, boxG3 ok1511_1847, boxG3 ok1511_1861, boxG3 ok1511_1867, boxG3 ok1511_1871, boxG3 ok1511_1873, boxG3 ok1511_1877, boxG3 ok1511_1879, boxG3 ok1511_1889, boxG3 ok1511_1901, boxG3 ok1511_1907, boxG3 ok1511_1913, boxG3 ok1511_1931, boxG3 ok1511_1933, boxG3 ok1511_1949, boxG3 ok1511_1951, boxG3 ok1511_1973, boxG3 ok1511_1979, boxG3 ok1511_1987, boxG3 ok1511_1993, boxG3 ok1511_1997, boxG3 ok1511_1999, boxG3 ok1511_2003, boxG3 ok1511_2011, boxG3 ok1511_2017, boxG3 ok1511_2027, boxG3 ok1511_2029, boxG3 ok1511_2039, boxG3 ok1511_2053]

private def ok1523_1531C : PLift (certOK3 1523 [1531, 2324, 15564, 157795, 4212, 351, 2686176957, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1531 : certOK3 1523 [1531, 2324, 15564, 157795, 4212, 351, 2686176957, 4206] = true := ok1523_1531C.down
private def ok1523_1543C : PLift (certOK3 1523 [1543, 2314, 15443, 154147, 4224, 352, 2707203729, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1543 : certOK3 1523 [1543, 2314, 15443, 154147, 4224, 352, 2707203729, 4218] = true := ok1523_1543C.down
private def ok1523_1549C : PLift (certOK3 1523 [1549, 2310, 15383, 152365, 4230, 352, 2717717115] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1549 : certOK3 1523 [1549, 2310, 15383, 152365, 4230, 352, 2717717115] = true := ok1523_1549C.down
private def ok1523_1553C : PLift (certOK3 1523 [1553, 2307, 15343, 151192, 4234, 353, 2724726039, 4230] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1553 : certOK3 1523 [1553, 2307, 15343, 151192, 4234, 353, 2724726039, 4230] = true := ok1523_1553C.down
private def ok1523_1559C : PLift (certOK3 1523 [1559, 2303, 15284, 149455, 4240, 353, 2735239425] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1559 : certOK3 1523 [1559, 2303, 15284, 149455, 4240, 353, 2735239425] = true := ok1523_1559C.down
private def ok1523_1567C : PLift (certOK3 1523 [1567, 2297, 15206, 147181, 4248, 354, 2749257273, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1567 : certOK3 1523 [1567, 2297, 15206, 147181, 4248, 354, 2749257273, 4242] = true := ok1523_1567C.down
private def ok1523_1571C : PLift (certOK3 1523 [1571, 2294, 15168, 146061, 4252, 354, 2756266197] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1571 : certOK3 1523 [1571, 2294, 15168, 146061, 4252, 354, 2756266197] = true := ok1523_1571C.down
private def ok1523_1579C : PLift (certOK3 1523 [1579, 2288, 15091, 143855, 4260, 355, 2770284045, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1579 : certOK3 1523 [1579, 2288, 15091, 143855, 4260, 355, 2770284045, 4254] = true := ok1523_1579C.down
private def ok1523_1583C : PLift (certOK3 1523 [1583, 2285, 15053, 142769, 4264, 355, 2777292969] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1583 : certOK3 1523 [1583, 2285, 15053, 142769, 4264, 355, 2777292969] = true := ok1523_1583C.down
private def ok1523_1597C : PLift (certOK3 1523 [1597, 2276, 14921, 139051, 4278, 356, 2801824203] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1597 : certOK3 1523 [1597, 2276, 14921, 139051, 4278, 356, 2801824203] = true := ok1523_1597C.down
private def ok1523_1601C : PLift (certOK3 1523 [1601, 2273, 14884, 138013, 4282, 357, 2808833127, 4278] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1601 : certOK3 1523 [1601, 2273, 14884, 138013, 4282, 357, 2808833127, 4278] = true := ok1523_1601C.down
private def ok1523_1607C : PLift (certOK3 1523 [1607, 2269, 14828, 136475, 4288, 357, 2819346513] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1607 : certOK3 1523 [1607, 2269, 14828, 136475, 4288, 357, 2819346513] = true := ok1523_1607C.down
private def ok1523_1609C : PLift (certOK3 1523 [1609, 2268, 14810, 135967, 4290, 357, 2822850975] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1609 : certOK3 1523 [1609, 2268, 14810, 135967, 4290, 357, 2822850975] = true := ok1523_1609C.down
private def ok1523_1613C : PLift (certOK3 1523 [1613, 2265, 14773, 134959, 4294, 358, 2829859899, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1613 : certOK3 1523 [1613, 2265, 14773, 134959, 4294, 358, 2829859899, 4290] = true := ok1523_1613C.down
private def ok1523_1619C : PLift (certOK3 1523 [1619, 2261, 14718, 133466, 4300, 358, 2840373285] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1619 : certOK3 1523 [1619, 2261, 14718, 133466, 4300, 358, 2840373285] = true := ok1523_1619C.down
private def ok1523_1621C : PLift (certOK3 1523 [1621, 2260, 14700, 132973, 4302, 358, 2843877747] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1621 : certOK3 1523 [1621, 2260, 14700, 132973, 4302, 358, 2843877747] = true := ok1523_1621C.down
private def ok1523_1627C : PLift (certOK3 1523 [1627, 2256, 14646, 131510, 4308, 359, 2854391133, 4302] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1627 : certOK3 1523 [1627, 2256, 14646, 131510, 4308, 359, 2854391133, 4302] = true := ok1523_1627C.down
private def ok1523_1637C : PLift (certOK3 1523 [1637, 2250, 14557, 129117, 4318, 360, 2871913443, 4314] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1637 : certOK3 1523 [1637, 2250, 14557, 129117, 4318, 360, 2871913443, 4314] = true := ok1523_1637C.down
private def ok1523_1657C : PLift (certOK3 1523 [1657, 2237, 14381, 124503, 4338, 361, 2906958063] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1657 : certOK3 1523 [1657, 2237, 14381, 124503, 4338, 361, 2906958063] = true := ok1523_1657C.down
private def ok1523_1663C : PLift (certOK3 1523 [1663, 2234, 14329, 123162, 4344, 362, 2917471449, 4338] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1663 : certOK3 1523 [1663, 2234, 14329, 123162, 4344, 362, 2917471449, 4338] = true := ok1523_1663C.down
private def ok1523_1667C : PLift (certOK3 1523 [1667, 2231, 14295, 122279, 4348, 362, 2924480373] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1667 : certOK3 1523 [1667, 2231, 14295, 122279, 4348, 362, 2924480373] = true := ok1523_1667C.down
private def ok1523_1669C : PLift (certOK3 1523 [1669, 2230, 14278, 121840, 4350, 362, 2927984835] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1669 : certOK3 1523 [1669, 2230, 14278, 121840, 4350, 362, 2927984835] = true := ok1523_1669C.down
private def ok1523_1693C : PLift (certOK3 1523 [1693, 2216, 14075, 116738, 4374, 364, 2970038379] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1693 : certOK3 1523 [1693, 2216, 14075, 116738, 4374, 364, 2970038379] = true := ok1523_1693C.down
private def ok1523_1697C : PLift (certOK3 1523 [1697, 2214, 14042, 115915, 4378, 365, 2977047303, 4374] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1697 : certOK3 1523 [1697, 2214, 14042, 115915, 4378, 365, 2977047303, 4374] = true := ok1523_1697C.down
private def ok1523_1699C : PLift (certOK3 1523 [1699, 2213, 14026, 115507, 4380, 365, 2980551765, 4374] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1699 : certOK3 1523 [1699, 2213, 14026, 115507, 4380, 365, 2980551765, 4374] = true := ok1523_1699C.down
private def ok1523_1709C : PLift (certOK3 1523 [1709, 2207, 13944, 113493, 4390, 366, 2998074075, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1709 : certOK3 1523 [1709, 2207, 13944, 113493, 4390, 366, 2998074075, 4386] = true := ok1523_1709C.down
private def ok1523_1721C : PLift (certOK3 1523 [1721, 2200, 13847, 111139, 4402, 367, 3019100847, 4398] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1721 : certOK3 1523 [1721, 2200, 13847, 111139, 4402, 367, 3019100847, 4398] = true := ok1523_1721C.down
private def ok1523_1723C : PLift (certOK3 1523 [1723, 2199, 13830, 110752, 4404, 367, 3022605309, 4398] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1723 : certOK3 1523 [1723, 2199, 13830, 110752, 4404, 367, 3022605309, 4398] = true := ok1523_1723C.down
private def ok1523_1733C : PLift (certOK3 1523 [1733, 2194, 13751, 108848, 4414, 368, 3040127619, 4410] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1733 : certOK3 1523 [1733, 2194, 13751, 108848, 4414, 368, 3040127619, 4410] = true := ok1523_1733C.down
private def ok1523_1741C : PLift (certOK3 1523 [1741, 2190, 13688, 107357, 4422, 368, 3054145467] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1741 : certOK3 1523 [1741, 2190, 13688, 107357, 4422, 368, 3054145467] = true := ok1523_1741C.down
private def ok1523_1747C : PLift (certOK3 1523 [1747, 2187, 13641, 106255, 4428, 369, 3064658853, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1747 : certOK3 1523 [1747, 2187, 13641, 106255, 4428, 369, 3064658853, 4422] = true := ok1523_1747C.down
private def ok1523_1753C : PLift (certOK3 1523 [1753, 2183, 13594, 105169, 4434, 369, 3075172239] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1753 : certOK3 1523 [1753, 2183, 13594, 105169, 4434, 369, 3075172239] = true := ok1523_1753C.down
private def ok1523_1759C : PLift (certOK3 1523 [1759, 2180, 13548, 104098, 4440, 370, 3085685625, 4434] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1759 : certOK3 1523 [1759, 2180, 13548, 104098, 4440, 370, 3085685625, 4434] = true := ok1523_1759C.down
private def ok1523_1777C : PLift (certOK3 1523 [1777, 2171, 13410, 100970, 4458, 371, 3117225783] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1777 : certOK3 1523 [1777, 2171, 13410, 100970, 4458, 371, 3117225783] = true := ok1523_1777C.down
private def ok1523_1783C : PLift (certOK3 1523 [1783, 2168, 13365, 99955, 4464, 372, 3127739169, 4458] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1783 : certOK3 1523 [1783, 2168, 13365, 99955, 4464, 372, 3127739169, 4458] = true := ok1523_1783C.down
private def ok1523_1787C : PLift (certOK3 1523 [1787, 2166, 13335, 99286, 4468, 372, 3134748093] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1787 : certOK3 1523 [1787, 2166, 13335, 99286, 4468, 372, 3134748093] = true := ok1523_1787C.down
private def ok1523_1789C : PLift (certOK3 1523 [1789, 2165, 13321, 98954, 4470, 372, 3138252555] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1789 : certOK3 1523 [1789, 2165, 13321, 98954, 4470, 372, 3138252555] = true := ok1523_1789C.down
private def ok1523_1801C : PLift (certOK3 1523 [1801, 2160, 13232, 96992, 4482, 373, 3159279327] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1801 : certOK3 1523 [1801, 2160, 13232, 96992, 4482, 373, 3159279327] = true := ok1523_1801C.down
private def ok1523_1811C : PLift (certOK3 1523 [1811, 2155, 13159, 95395, 4492, 374, 3176801637] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1811 : certOK3 1523 [1811, 2155, 13159, 95395, 4492, 374, 3176801637] = true := ok1523_1811C.down
private def ok1523_1823C : PLift (certOK3 1523 [1823, 2149, 13072, 93526, 4504, 375, 3197828409] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1823 : certOK3 1523 [1823, 2149, 13072, 93526, 4504, 375, 3197828409] = true := ok1523_1823C.down
private def ok1523_1831C : PLift (certOK3 1523 [1831, 2145, 13015, 92307, 4512, 376, 3211846257, 4506] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1831 : certOK3 1523 [1831, 2145, 13015, 92307, 4512, 376, 3211846257, 4506] = true := ok1523_1831C.down
private def ok1523_1847C : PLift (certOK3 1523 [1847, 2138, 12903, 89931, 4528, 377, 3239881953] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1847 : certOK3 1523 [1847, 2138, 12903, 89931, 4528, 377, 3239881953] = true := ok1523_1847C.down
private def ok1523_1861C : PLift (certOK3 1523 [1861, 2132, 12805, 87919, 4542, 378, 3264413187] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1861 : certOK3 1523 [1861, 2132, 12805, 87919, 4542, 378, 3264413187] = true := ok1523_1861C.down
private def ok1523_1867C : PLift (certOK3 1523 [1867, 2129, 12764, 87075, 4548, 379, 3274926573, 4542] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1867 : certOK3 1523 [1867, 2129, 12764, 87075, 4548, 379, 3274926573, 4542] = true := ok1523_1867C.down
private def ok1523_1871C : PLift (certOK3 1523 [1871, 2128, 12737, 86518, 4552, 379, 3281935497] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1871 : certOK3 1523 [1871, 2128, 12737, 86518, 4552, 379, 3281935497] = true := ok1523_1871C.down
private def ok1523_1873C : PLift (certOK3 1523 [1873, 2127, 12724, 86242, 4554, 379, 3285439959] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1873 : certOK3 1523 [1873, 2127, 12724, 86242, 4554, 379, 3285439959] = true := ok1523_1873C.down
private def ok1523_1877C : PLift (certOK3 1523 [1877, 2125, 12696, 85692, 4558, 380, 3292448883, 4554] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1877 : certOK3 1523 [1877, 2125, 12696, 85692, 4558, 380, 3292448883, 4554] = true := ok1523_1877C.down
private def ok1523_1879C : PLift (certOK3 1523 [1879, 2124, 12683, 85419, 4560, 380, 3295953345, 4554] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1879 : certOK3 1523 [1879, 2124, 12683, 85419, 4560, 380, 3295953345, 4554] = true := ok1523_1879C.down
private def ok1523_1889C : PLift (certOK3 1523 [1889, 2120, 12616, 84071, 4567, 381, 3313475655, 4566] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1889 : certOK3 1523 [1889, 2120, 12616, 84071, 4567, 381, 3313475655, 4566] = true := ok1523_1889C.down
private def ok1523_1901C : PLift (certOK3 1523 [1901, 2115, 12536, 82491, 4572, 381, 3334502427] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1901 : certOK3 1523 [1901, 2115, 12536, 82491, 4572, 381, 3334502427] = true := ok1523_1901C.down
private def ok1523_1907C : PLift (certOK3 1523 [1907, 2113, 12497, 81715, 1158, 96, 3345015813] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1907 : certOK3 1523 [1907, 2113, 12497, 81715, 1158, 96, 3345015813] = true := ok1523_1907C.down
private def ok1523_1913C : PLift (certOK3 1523 [1913, 2110, 12458, 80950, 1158, 96, 3355529199] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1913 : certOK3 1523 [1913, 2110, 12458, 80950, 1158, 96, 3355529199] = true := ok1523_1913C.down
private def ok1523_1931C : PLift (certOK3 1523 [1931, 2103, 12342, 78709, 1158, 96, 3387069357] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1931 : certOK3 1523 [1931, 2103, 12342, 78709, 1158, 96, 3387069357] = true := ok1523_1931C.down
private def ok1523_1933C : PLift (certOK3 1523 [1933, 2102, 12329, 78465, 1158, 96, 3390573819] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1933 : certOK3 1523 [1933, 2102, 12329, 78465, 1158, 96, 3390573819] = true := ok1523_1933C.down
private def ok1523_1949C : PLift (certOK3 1523 [1949, 2096, 12228, 76551, 1158, 96, 3418609515] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1949 : certOK3 1523 [1949, 2096, 12228, 76551, 1158, 96, 3418609515] = true := ok1523_1949C.down
private def ok1523_1951C : PLift (certOK3 1523 [1951, 2095, 12215, 76316, 1158, 96, 3422113977] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1951 : certOK3 1523 [1951, 2095, 12215, 76316, 1158, 96, 3422113977] = true := ok1523_1951C.down
private def ok1523_1973C : PLift (certOK3 1523 [1973, 2087, 12079, 73794, 1158, 96, 3460663059] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1973 : certOK3 1523 [1973, 2087, 12079, 73794, 1158, 96, 3460663059] = true := ok1523_1973C.down
private def ok1523_1979C : PLift (certOK3 1523 [1979, 2084, 12042, 73125, 1158, 96, 3471176445] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1979 : certOK3 1523 [1979, 2084, 12042, 73125, 1158, 96, 3471176445] = true := ok1523_1979C.down
private def ok1523_1987C : PLift (certOK3 1523 [1987, 2082, 11994, 72247, 1158, 96, 3485194293] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1987 : certOK3 1523 [1987, 2082, 11994, 72247, 1158, 96, 3485194293] = true := ok1523_1987C.down
private def ok1523_1993C : PLift (certOK3 1523 [1993, 2079, 11958, 71597, 1158, 96, 3495707679] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1993 : certOK3 1523 [1993, 2079, 11958, 71597, 1158, 96, 3495707679] = true := ok1523_1993C.down
private def ok1523_1997C : PLift (certOK3 1523 [1997, 2078, 11934, 71168, 1158, 96, 3502716603] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1997 : certOK3 1523 [1997, 2078, 11934, 71168, 1158, 96, 3502716603] = true := ok1523_1997C.down
private def ok1523_1999C : PLift (certOK3 1523 [1999, 2077, 11922, 70955, 1158, 96, 3506221065] = true) := ⟨by decide +kernel⟩
private lemma ok1523_1999 : certOK3 1523 [1999, 2077, 11922, 70955, 1158, 96, 3506221065] = true := ok1523_1999C.down
private def ok1523_2003C : PLift (certOK3 1523 [2003, 2076, 11898, 70531, 1158, 96, 3513229989] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2003 : certOK3 1523 [2003, 2076, 11898, 70531, 1158, 96, 3513229989] = true := ok1523_2003C.down
private def ok1523_2011C : PLift (certOK3 1523 [2011, 2073, 11851, 69693, 1158, 96, 3527247837] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2011 : certOK3 1523 [2011, 2073, 11851, 69693, 1158, 96, 3527247837] = true := ok1523_2011C.down
private def ok1523_2017C : PLift (certOK3 1523 [2017, 2071, 11816, 69074, 1158, 96, 3537761223] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2017 : certOK3 1523 [2017, 2071, 11816, 69074, 1158, 96, 3537761223] = true := ok1523_2017C.down
private def ok1523_2027C : PLift (certOK3 1523 [2027, 2067, 11757, 68057, 1158, 96, 3555283533] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2027 : certOK3 1523 [2027, 2067, 11757, 68057, 1158, 96, 3555283533] = true := ok1523_2027C.down
private def ok1523_2029C : PLift (certOK3 1523 [2029, 2067, 11746, 67857, 1158, 96, 3558787995] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2029 : certOK3 1523 [2029, 2067, 11746, 67857, 1158, 96, 3558787995] = true := ok1523_2029C.down
private def ok1523_2039C : PLift (certOK3 1523 [2039, 2063, 11688, 66864, 1158, 96, 3576310305] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2039 : certOK3 1523 [2039, 2063, 11688, 66864, 1158, 96, 3576310305] = true := ok1523_2039C.down
private def ok1523_2053C : PLift (certOK3 1523 [2053, 2058, 11609, 65507, 1158, 96, 3600841539] = true) := ⟨by decide +kernel⟩
private lemma ok1523_2053 : certOK3 1523 [2053, 2058, 11609, 65507, 1158, 96, 3600841539] = true := ok1523_2053C.down

private def window1523C : PLift (windowOK4 1523 1525 2056 [1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053] = true) := ⟨by decide +kernel⟩

private lemma chain1523 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1523,1,false)] (1523 + 2) 4 (10^21) := by
  refine linkG4 window1523C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1523_1531, boxG3 ok1523_1543, boxG3 ok1523_1549, boxG3 ok1523_1553, boxG3 ok1523_1559, boxG3 ok1523_1567, boxG3 ok1523_1571, boxG3 ok1523_1579, boxG3 ok1523_1583, boxG3 ok1523_1597, boxG3 ok1523_1601, boxG3 ok1523_1607, boxG3 ok1523_1609, boxG3 ok1523_1613, boxG3 ok1523_1619, boxG3 ok1523_1621, boxG3 ok1523_1627, boxG3 ok1523_1637, boxG3 ok1523_1657, boxG3 ok1523_1663, boxG3 ok1523_1667, boxG3 ok1523_1669, boxG3 ok1523_1693, boxG3 ok1523_1697, boxG3 ok1523_1699, boxG3 ok1523_1709, boxG3 ok1523_1721, boxG3 ok1523_1723, boxG3 ok1523_1733, boxG3 ok1523_1741, boxG3 ok1523_1747, boxG3 ok1523_1753, boxG3 ok1523_1759, boxG3 ok1523_1777, boxG3 ok1523_1783, boxG3 ok1523_1787, boxG3 ok1523_1789, boxG3 ok1523_1801, boxG3 ok1523_1811, boxG3 ok1523_1823, boxG3 ok1523_1831, boxG3 ok1523_1847, boxG3 ok1523_1861, boxG3 ok1523_1867, boxG3 ok1523_1871, boxG3 ok1523_1873, boxG3 ok1523_1877, boxG3 ok1523_1879, boxG3 ok1523_1889, boxG3 ok1523_1901, boxG3 ok1523_1907, boxG3 ok1523_1913, boxG3 ok1523_1931, boxG3 ok1523_1933, boxG3 ok1523_1949, boxG3 ok1523_1951, boxG3 ok1523_1973, boxG3 ok1523_1979, boxG3 ok1523_1987, boxG3 ok1523_1993, boxG3 ok1523_1997, boxG3 ok1523_1999, boxG3 ok1523_2003, boxG3 ok1523_2011, boxG3 ok1523_2017, boxG3 ok1523_2027, boxG3 ok1523_2029, boxG3 ok1523_2039, boxG3 ok1523_2053]


private def band_okC : PLift (bandOK 1493 1531 [1493, 1499, 1511, 1523] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1493, 1499, 1511, 1523], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [chain1493, chain1499, chain1511, chain1523]

end Erdos470Band1493

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := Erdos470Band1493.bandG5 Erdos470Band1493.band_okC.down Erdos470Band1493.chains
