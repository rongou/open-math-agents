import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H4.R1.H1:
-- hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1709, 1759).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1709 ≤ A < 1759 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n not covered directly are listed as exceptions
and each is covered by adding the prime p2 (or p3) to a subset. All box data is checked by kernel
computation; the divisor lists are generated and validated inside it.
-/

namespace Erdos470Band1709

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

private def ok1709_1721C : PLift (certOK3 1709 [1721, 2091, 13071, 99043, 4588, 382, 3387331185] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1721 : certOK3 1709 [1721, 2091, 13071, 99043, 4588, 382, 3387331185] = true := ok1709_1721C.down
private def ok1709_1723C : PLift (certOK3 1709 [1723, 2090, 13056, 98699, 4590, 382, 3391263075] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1723 : certOK3 1709 [1723, 2090, 13056, 98699, 4590, 382, 3391263075] = true := ok1709_1723C.down
private def ok1709_1733C : PLift (certOK3 1709 [1733, 2085, 12981, 97002, 4600, 383, 3410922525] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1733 : certOK3 1709 [1733, 2085, 12981, 97002, 4600, 383, 3410922525] = true := ok1709_1733C.down
private def ok1709_1741C : PLift (certOK3 1709 [1741, 2081, 12921, 95672, 4608, 384, 3426650085, 4602] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1741 : certOK3 1709 [1741, 2081, 12921, 95672, 4608, 384, 3426650085, 4602] = true := ok1709_1741C.down
private def ok1709_1747C : PLift (certOK3 1709 [1747, 2078, 12877, 94691, 4614, 384, 3438445755] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1747 : certOK3 1709 [1747, 2078, 12877, 94691, 4614, 384, 3438445755] = true := ok1709_1747C.down
private def ok1709_1753C : PLift (certOK3 1709 [1753, 2075, 12833, 93723, 4620, 385, 3450241425, 4614] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1753 : certOK3 1709 [1753, 2075, 12833, 93723, 4620, 385, 3450241425, 4614] = true := ok1709_1753C.down
private def ok1709_1759C : PLift (certOK3 1709 [1759, 2073, 12789, 92769, 4626, 385, 3462037095] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1759 : certOK3 1709 [1759, 2073, 12789, 92769, 4626, 385, 3462037095] = true := ok1709_1759C.down
private def ok1709_1777C : PLift (certOK3 1709 [1777, 2064, 12660, 89981, 4644, 387, 3497424105, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1777 : certOK3 1709 [1777, 2064, 12660, 89981, 4644, 387, 3497424105, 4638] = true := ok1709_1777C.down
private def ok1709_1783C : PLift (certOK3 1709 [1783, 2062, 12617, 89077, 4650, 387, 3509219775] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1783 : certOK3 1709 [1783, 2062, 12617, 89077, 4650, 387, 3509219775] = true := ok1709_1783C.down
private def ok1709_1787C : PLift (certOK3 1709 [1787, 2060, 12589, 88481, 4654, 388, 3517083555, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1787 : certOK3 1709 [1787, 2060, 12589, 88481, 4654, 388, 3517083555, 4650] = true := ok1709_1787C.down
private def ok1709_1789C : PLift (certOK3 1709 [1789, 2059, 12575, 88184, 4656, 388, 3521015445, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1789 : certOK3 1709 [1789, 2059, 12575, 88184, 4656, 388, 3521015445, 4650] = true := ok1709_1789C.down
private def ok1709_1801C : PLift (certOK3 1709 [1801, 2054, 12491, 86435, 4668, 389, 3544606785, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1801 : certOK3 1709 [1801, 2054, 12491, 86435, 4668, 389, 3544606785, 4662] = true := ok1709_1801C.down
private def ok1709_1811C : PLift (certOK3 1709 [1811, 2049, 12422, 85013, 4678, 390, 3564266235, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1811 : certOK3 1709 [1811, 2049, 12422, 85013, 4678, 390, 3564266235, 4674] = true := ok1709_1811C.down
private def ok1709_1823C : PLift (certOK3 1709 [1823, 2044, 12340, 83347, 4690, 391, 3587857575, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1823 : certOK3 1709 [1823, 2044, 12340, 83347, 4690, 391, 3587857575, 4686] = true := ok1709_1823C.down
private def ok1709_1831C : PLift (certOK3 1709 [1831, 2041, 12287, 82261, 4698, 391, 3603585135] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1831 : certOK3 1709 [1831, 2041, 12287, 82261, 4698, 391, 3603585135] = true := ok1709_1831C.down
private def ok1709_1847C : PLift (certOK3 1709 [1847, 2034, 12180, 80144, 4714, 393, 3635040255, 4710] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1847 : certOK3 1709 [1847, 2034, 12180, 80144, 4714, 393, 3635040255, 4710] = true := ok1709_1847C.down
private def ok1709_1861C : PLift (certOK3 1709 [1861, 2029, 12089, 78350, 4728, 394, 3662563485, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1861 : certOK3 1709 [1861, 2029, 12089, 78350, 4728, 394, 3662563485, 4722] = true := ok1709_1861C.down
private def ok1709_1867C : PLift (certOK3 1709 [1867, 2026, 12050, 77598, 4734, 394, 3674359155] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1867 : certOK3 1709 [1867, 2026, 12050, 77598, 4734, 394, 3674359155] = true := ok1709_1867C.down
private def ok1709_1871C : PLift (certOK3 1709 [1871, 2025, 12024, 77102, 4738, 395, 3682222935, 4734] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1871 : certOK3 1709 [1871, 2025, 12024, 77102, 4738, 395, 3682222935, 4734] = true := ok1709_1871C.down
private def ok1709_1873C : PLift (certOK3 1709 [1873, 2024, 12011, 76856, 4740, 395, 3686154825, 4734] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1873 : certOK3 1709 [1873, 2024, 12011, 76856, 4740, 395, 3686154825, 4734] = true := ok1709_1873C.down
private def ok1709_1877C : PLift (certOK3 1709 [1877, 2023, 11986, 76366, 4744, 395, 3694018605] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1877 : certOK3 1709 [1877, 2023, 11986, 76366, 4744, 395, 3694018605] = true := ok1709_1877C.down
private def ok1709_1879C : PLift (certOK3 1709 [1879, 2022, 11973, 76122, 4746, 395, 3697950495] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1879 : certOK3 1709 [1879, 2022, 11973, 76122, 4746, 395, 3697950495] = true := ok1709_1879C.down
private def ok1709_1889C : PLift (certOK3 1709 [1889, 2018, 11910, 74921, 4756, 396, 3717609945] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1889 : certOK3 1709 [1889, 2018, 11910, 74921, 4756, 396, 3717609945] = true := ok1709_1889C.down
private def ok1709_1901C : PLift (certOK3 1709 [1901, 2013, 11834, 73513, 4768, 397, 3741201285] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1901 : certOK3 1709 [1901, 2013, 11834, 73513, 4768, 397, 3741201285] = true := ok1709_1901C.down
private def ok1709_1907C : PLift (certOK3 1709 [1907, 2011, 11797, 72822, 4774, 398, 3752996955, 4770] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1907 : certOK3 1709 [1907, 2011, 11797, 72822, 4774, 398, 3752996955, 4770] = true := ok1709_1907C.down
private def ok1709_1913C : PLift (certOK3 1709 [1913, 2009, 11760, 72139, 4780, 398, 3764792625] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1913 : certOK3 1709 [1913, 2009, 11760, 72139, 4780, 398, 3764792625] = true := ok1709_1913C.down
private def ok1709_1931C : PLift (certOK3 1709 [1931, 2002, 11651, 70143, 4798, 400, 3800179635, 4794] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1931 : certOK3 1709 [1931, 2002, 11651, 70143, 4798, 400, 3800179635, 4794] = true := ok1709_1931C.down
private def ok1709_1933C : PLift (certOK3 1709 [1933, 2002, 11639, 69926, 4800, 400, 3804111525, 4794] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1933 : certOK3 1709 [1933, 2002, 11639, 69926, 4800, 400, 3804111525, 4794] = true := ok1709_1933C.down
private def ok1709_1949C : PLift (certOK3 1709 [1949, 1996, 11543, 68219, 4816, 401, 3835566645] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1949 : certOK3 1709 [1949, 1996, 11543, 68219, 4816, 401, 3835566645] = true := ok1709_1949C.down
private def ok1709_1951C : PLift (certOK3 1709 [1951, 1995, 11531, 68010, 4818, 401, 3839498535] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1951 : certOK3 1709 [1951, 1995, 11531, 68010, 4818, 401, 3839498535] = true := ok1709_1951C.down
private def ok1709_1973C : PLift (certOK3 1709 [1973, 1988, 11403, 65763, 4840, 403, 3882749325] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1973 : certOK3 1709 [1973, 1988, 11403, 65763, 4840, 403, 3882749325] = true := ok1709_1973C.down
private def ok1709_1979C : PLift (certOK3 1709 [1979, 1986, 11368, 65167, 4846, 404, 3894544995, 4842] = true) := ⟨by decide +kernel⟩
private lemma ok1709_1979 : certOK3 1709 [1979, 1986, 11368, 65167, 4846, 404, 3894544995, 4842] = true := ok1709_1979C.down

private def window1709C : PLift (windowOK4 1709 1711 1983 [1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979] = true) := ⟨by decide +kernel⟩

private lemma chain1709 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1709,1,false)] (1709 + 2) 4 (10^21) := by
  refine linkG4 window1709C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1709_1721, boxG3 ok1709_1723, boxG3 ok1709_1733, boxG3 ok1709_1741, boxG3 ok1709_1747, boxG3 ok1709_1753, boxG3 ok1709_1759, boxG3 ok1709_1777, boxG3 ok1709_1783, boxG3 ok1709_1787, boxG3 ok1709_1789, boxG3 ok1709_1801, boxG3 ok1709_1811, boxG3 ok1709_1823, boxG3 ok1709_1831, boxG3 ok1709_1847, boxG3 ok1709_1861, boxG3 ok1709_1867, boxG3 ok1709_1871, boxG3 ok1709_1873, boxG3 ok1709_1877, boxG3 ok1709_1879, boxG3 ok1709_1889, boxG3 ok1709_1901, boxG3 ok1709_1907, boxG3 ok1709_1913, boxG3 ok1709_1931, boxG3 ok1709_1933, boxG3 ok1709_1949, boxG3 ok1709_1951, boxG3 ok1709_1973, boxG3 ok1709_1979]

private def ok1721_1723C : PLift (certOK3 1721 [1723, 2084, 13011, 98011, 6321, 527, 3415047447, 2874] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1723 : certOK3 1721 [1723, 2084, 13011, 98011, 6321, 527, 3415047447, 2874] = true := ok1721_1723C.down
private def ok1721_1733C : PLift (certOK3 1721 [1733, 2079, 12936, 96326, 4612, 384, 3434844777] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1733 : certOK3 1721 [1733, 2079, 12936, 96326, 4612, 384, 3434844777] = true := ok1721_1733C.down
private def ok1721_1741C : PLift (certOK3 1721 [1741, 2075, 12876, 95005, 4620, 385, 3450682641, 4614] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1741 : certOK3 1721 [1741, 2075, 12876, 95005, 4620, 385, 3450682641, 4614] = true := ok1721_1741C.down
private def ok1721_1747C : PLift (certOK3 1721 [1747, 2072, 12832, 94031, 4626, 385, 3462561039] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1747 : certOK3 1721 [1747, 2072, 12832, 94031, 4626, 385, 3462561039] = true := ok1721_1747C.down
private def ok1721_1753C : PLift (certOK3 1721 [1753, 2069, 12788, 93070, 4632, 386, 3474439437, 4626] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1753 : certOK3 1721 [1753, 2069, 12788, 93070, 4632, 386, 3474439437, 4626] = true := ok1721_1753C.down
private def ok1721_1759C : PLift (certOK3 1721 [1759, 2067, 12745, 92122, 4638, 386, 3486317835] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1759 : certOK3 1721 [1759, 2067, 12745, 92122, 4638, 386, 3486317835] = true := ok1721_1759C.down
private def ok1721_1777C : PLift (certOK3 1721 [1777, 2059, 12615, 89354, 4656, 388, 3521953029, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1777 : certOK3 1721 [1777, 2059, 12615, 89354, 4656, 388, 3521953029, 4650] = true := ok1721_1777C.down
private def ok1721_1783C : PLift (certOK3 1721 [1783, 2056, 12573, 88456, 4662, 388, 3533831427] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1783 : certOK3 1721 [1783, 2056, 12573, 88456, 4662, 388, 3533831427] = true := ok1721_1783C.down
private def ok1721_1787C : PLift (certOK3 1721 [1787, 2054, 12545, 87864, 4666, 389, 3541750359, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1787 : certOK3 1721 [1787, 2054, 12545, 87864, 4666, 389, 3541750359, 4662] = true := ok1721_1787C.down
private def ok1721_1789C : PLift (certOK3 1721 [1789, 2053, 12531, 87570, 4668, 389, 3545709825, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1789 : certOK3 1721 [1789, 2053, 12531, 87570, 4668, 389, 3545709825, 4662] = true := ok1721_1789C.down
private def ok1721_1801C : PLift (certOK3 1721 [1801, 2048, 12447, 85833, 4680, 390, 3569466621, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1801 : certOK3 1721 [1801, 2048, 12447, 85833, 4680, 390, 3569466621, 4674] = true := ok1721_1801C.down
private def ok1721_1811C : PLift (certOK3 1721 [1811, 2044, 12379, 84420, 4690, 391, 3589263951, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1811 : certOK3 1721 [1811, 2044, 12379, 84420, 4690, 391, 3589263951, 4686] = true := ok1721_1811C.down
private def ok1721_1823C : PLift (certOK3 1721 [1823, 2039, 12297, 82766, 4702, 392, 3613020747, 4698] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1823 : certOK3 1721 [1823, 2039, 12297, 82766, 4702, 392, 3613020747, 4698] = true := ok1721_1823C.down
private def ok1721_1831C : PLift (certOK3 1721 [1831, 2035, 12244, 81687, 4710, 392, 3628858611] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1831 : certOK3 1721 [1831, 2035, 12244, 81687, 4710, 392, 3628858611] = true := ok1721_1831C.down
private def ok1721_1847C : PLift (certOK3 1721 [1847, 2029, 12138, 79585, 4726, 394, 3660534339, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1847 : certOK3 1721 [1847, 2029, 12138, 79585, 4726, 394, 3660534339, 4722] = true := ok1721_1847C.down
private def ok1721_1861C : PLift (certOK3 1721 [1861, 2023, 12046, 77804, 4740, 395, 3688250601, 4734] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1861 : certOK3 1721 [1861, 2023, 12046, 77804, 4740, 395, 3688250601, 4734] = true := ok1721_1861C.down
private def ok1721_1867C : PLift (certOK3 1721 [1867, 2021, 12008, 77057, 4746, 395, 3700128999] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1867 : certOK3 1721 [1867, 2021, 12008, 77057, 4746, 395, 3700128999] = true := ok1721_1867C.down
private def ok1721_1871C : PLift (certOK3 1721 [1871, 2019, 11982, 76564, 4750, 396, 3708047931, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1871 : certOK3 1721 [1871, 2019, 11982, 76564, 4750, 396, 3708047931, 4746] = true := ok1721_1871C.down
private def ok1721_1873C : PLift (certOK3 1721 [1873, 2019, 11969, 76320, 4752, 396, 3712007397, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1873 : certOK3 1721 [1873, 2019, 11969, 76320, 4752, 396, 3712007397, 4746] = true := ok1721_1873C.down
private def ok1721_1877C : PLift (certOK3 1721 [1877, 2017, 11944, 75833, 4756, 396, 3719926329] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1877 : certOK3 1721 [1877, 2017, 11944, 75833, 4756, 396, 3719926329] = true := ok1721_1877C.down
private def ok1721_1879C : PLift (certOK3 1721 [1879, 2016, 11931, 75592, 4758, 396, 3723885795] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1879 : certOK3 1721 [1879, 2016, 11931, 75592, 4758, 396, 3723885795] = true := ok1721_1879C.down
private def ok1721_1889C : PLift (certOK3 1721 [1889, 2012, 11868, 74399, 4768, 397, 3743683125] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1889 : certOK3 1721 [1889, 2012, 11868, 74399, 4768, 397, 3743683125] = true := ok1721_1889C.down
private def ok1721_1901C : PLift (certOK3 1721 [1901, 2008, 11793, 73000, 4780, 398, 3767439921] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1901 : certOK3 1721 [1901, 2008, 11793, 73000, 4780, 398, 3767439921] = true := ok1721_1901C.down
private def ok1721_1907C : PLift (certOK3 1721 [1907, 2006, 11756, 72314, 4786, 399, 3779318319, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1907 : certOK3 1721 [1907, 2006, 11756, 72314, 4786, 399, 3779318319, 4782] = true := ok1721_1907C.down
private def ok1721_1913C : PLift (certOK3 1721 [1913, 2003, 11719, 71636, 4792, 399, 3791196717] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1913 : certOK3 1721 [1913, 2003, 11719, 71636, 4792, 399, 3791196717] = true := ok1721_1913C.down
private def ok1721_1931C : PLift (certOK3 1721 [1931, 1997, 11610, 69654, 4810, 401, 3826831911, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1931 : certOK3 1721 [1931, 1997, 11610, 69654, 4810, 401, 3826831911, 4806] = true := ok1721_1931C.down
private def ok1721_1933C : PLift (certOK3 1721 [1933, 1996, 11598, 69438, 4812, 401, 3830791377, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1933 : certOK3 1721 [1933, 1996, 11598, 69438, 4812, 401, 3830791377, 4806] = true := ok1721_1933C.down
private def ok1721_1949C : PLift (certOK3 1721 [1949, 1991, 11503, 67744, 4828, 402, 3862467105] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1949 : certOK3 1721 [1949, 1991, 11503, 67744, 4828, 402, 3862467105] = true := ok1721_1949C.down
private def ok1721_1951C : PLift (certOK3 1721 [1951, 1990, 11491, 67536, 4830, 402, 3866426571] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1951 : certOK3 1721 [1951, 1990, 11491, 67536, 4830, 402, 3866426571] = true := ok1721_1951C.down
private def ok1721_1973C : PLift (certOK3 1721 [1973, 1982, 11363, 65304, 4852, 404, 3909980697] = true) := ⟨by decide +kernel⟩
private lemma ok1721_1973 : certOK3 1721 [1973, 1982, 11363, 65304, 4852, 404, 3909980697] = true := ok1721_1973C.down

private def window1721C : PLift (windowOK4 1721 1723 1979 [1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973] = true) := ⟨by decide +kernel⟩

private lemma chain1721 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1721,1,false)] (1721 + 2) 4 (10^21) := by
  refine linkG4 window1721C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1721_1723, boxG3 ok1721_1733, boxG3 ok1721_1741, boxG3 ok1721_1747, boxG3 ok1721_1753, boxG3 ok1721_1759, boxG3 ok1721_1777, boxG3 ok1721_1783, boxG3 ok1721_1787, boxG3 ok1721_1789, boxG3 ok1721_1801, boxG3 ok1721_1811, boxG3 ok1721_1823, boxG3 ok1721_1831, boxG3 ok1721_1847, boxG3 ok1721_1861, boxG3 ok1721_1867, boxG3 ok1721_1871, boxG3 ok1721_1873, boxG3 ok1721_1877, boxG3 ok1721_1879, boxG3 ok1721_1889, boxG3 ok1721_1901, boxG3 ok1721_1907, boxG3 ok1721_1913, boxG3 ok1721_1931, boxG3 ok1721_1933, boxG3 ok1721_1949, boxG3 ok1721_1951, boxG3 ok1721_1973]

private def ok1723_1733C : PLift (certOK3 1723 [1733, 2078, 12928, 96214, 4614, 384, 3438831819] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1733 : certOK3 1723 [1733, 2078, 12928, 96214, 4614, 384, 3438831819] = true := ok1723_1733C.down
private def ok1723_1741C : PLift (certOK3 1723 [1741, 2074, 12869, 94895, 4622, 385, 3454688067, 4614] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1741 : certOK3 1723 [1741, 2074, 12869, 94895, 4622, 385, 3454688067, 4614] = true := ok1723_1741C.down
private def ok1723_1747C : PLift (certOK3 1723 [1747, 2071, 12825, 93922, 4628, 386, 3466580253] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1747 : certOK3 1723 [1747, 2071, 12825, 93922, 4628, 386, 3466580253] = true := ok1723_1747C.down
private def ok1723_1753C : PLift (certOK3 1723 [1753, 2069, 12781, 92962, 4634, 386, 3478472439, 4626] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1753 : certOK3 1723 [1753, 2069, 12781, 92962, 4634, 386, 3478472439, 4626] = true := ok1723_1753C.down
private def ok1723_1759C : PLift (certOK3 1723 [1759, 2066, 12737, 92015, 4640, 387, 3490364625] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1759 : certOK3 1723 [1759, 2066, 12737, 92015, 4640, 387, 3490364625] = true := ok1723_1759C.down
private def ok1723_1777C : PLift (certOK3 1723 [1777, 2058, 12608, 89250, 4658, 388, 3526041183, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1777 : certOK3 1723 [1777, 2058, 12608, 89250, 4658, 388, 3526041183, 4650] = true := ok1723_1777C.down
private def ok1723_1783C : PLift (certOK3 1723 [1783, 2055, 12566, 88353, 4664, 389, 3537933369] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1783 : certOK3 1723 [1783, 2055, 12566, 88353, 4664, 389, 3537933369] = true := ok1723_1783C.down
private def ok1723_1787C : PLift (certOK3 1723 [1787, 2053, 12538, 87762, 4668, 389, 3545861493, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1787 : certOK3 1723 [1787, 2053, 12538, 87762, 4668, 389, 3545861493, 4662] = true := ok1723_1787C.down
private def ok1723_1789C : PLift (certOK3 1723 [1789, 2052, 12524, 87468, 4670, 389, 3549825555, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1789 : certOK3 1723 [1789, 2052, 12524, 87468, 4670, 389, 3549825555, 4662] = true := ok1723_1789C.down
private def ok1723_1801C : PLift (certOK3 1723 [1801, 2047, 12440, 85733, 4682, 390, 3573609927, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1801 : certOK3 1723 [1801, 2047, 12440, 85733, 4682, 390, 3573609927, 4674] = true := ok1723_1801C.down
private def ok1723_1811C : PLift (certOK3 1723 [1811, 2043, 12372, 84322, 4692, 391, 3593430237, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1811 : certOK3 1723 [1811, 2043, 12372, 84322, 4692, 391, 3593430237, 4686] = true := ok1723_1811C.down
private def ok1723_1823C : PLift (certOK3 1723 [1823, 2038, 12290, 82670, 4704, 392, 3617214609, 4698] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1823 : certOK3 1723 [1823, 2038, 12290, 82670, 4704, 392, 3617214609, 4698] = true := ok1723_1823C.down
private def ok1723_1831C : PLift (certOK3 1723 [1831, 2034, 12237, 81592, 4712, 393, 3633070857] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1831 : certOK3 1723 [1831, 2034, 12237, 81592, 4712, 393, 3633070857] = true := ok1723_1831C.down
private def ok1723_1847C : PLift (certOK3 1723 [1847, 2028, 12131, 79492, 4728, 394, 3664783353, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1847 : certOK3 1723 [1847, 2028, 12131, 79492, 4728, 394, 3664783353, 4722] = true := ok1723_1847C.down
private def ok1723_1861C : PLift (certOK3 1723 [1861, 2022, 12039, 77714, 4742, 395, 3692531787, 4734] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1861 : certOK3 1723 [1861, 2022, 12039, 77714, 4742, 395, 3692531787, 4734] = true := ok1723_1861C.down
private def ok1723_1867C : PLift (certOK3 1723 [1867, 2020, 12001, 76968, 4748, 396, 3704423973] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1867 : certOK3 1723 [1867, 2020, 12001, 76968, 4748, 396, 3704423973] = true := ok1723_1867C.down
private def ok1723_1871C : PLift (certOK3 1723 [1871, 2018, 11975, 76476, 4752, 396, 3712352097, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1871 : certOK3 1723 [1871, 2018, 11975, 76476, 4752, 396, 3712352097, 4746] = true := ok1723_1871C.down
private def ok1723_1873C : PLift (certOK3 1723 [1873, 2018, 11962, 76231, 4754, 396, 3716316159, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1873 : certOK3 1723 [1873, 2018, 11962, 76231, 4754, 396, 3716316159, 4746] = true := ok1723_1873C.down
private def ok1723_1877C : PLift (certOK3 1723 [1877, 2016, 11937, 75745, 4758, 396, 3724244283] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1877 : certOK3 1723 [1877, 2016, 11937, 75745, 4758, 396, 3724244283] = true := ok1723_1877C.down
private def ok1723_1879C : PLift (certOK3 1723 [1879, 2015, 11924, 75504, 4760, 397, 3728208345] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1879 : certOK3 1723 [1879, 2015, 11924, 75504, 4760, 397, 3728208345] = true := ok1723_1879C.down
private def ok1723_1889C : PLift (certOK3 1723 [1889, 2011, 11861, 74312, 4770, 397, 3748028655] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1889 : certOK3 1723 [1889, 2011, 11861, 74312, 4770, 397, 3748028655] = true := ok1723_1889C.down
private def ok1723_1901C : PLift (certOK3 1723 [1901, 2007, 11786, 72915, 4782, 398, 3771813027] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1901 : certOK3 1723 [1901, 2007, 11786, 72915, 4782, 398, 3771813027] = true := ok1723_1901C.down
private def ok1723_1907C : PLift (certOK3 1723 [1907, 2005, 11749, 72230, 4788, 399, 3783705213, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1907 : certOK3 1723 [1907, 2005, 11749, 72230, 4788, 399, 3783705213, 4782] = true := ok1723_1907C.down
private def ok1723_1913C : PLift (certOK3 1723 [1913, 2003, 11712, 71553, 4794, 399, 3795597399] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1913 : certOK3 1723 [1913, 2003, 11712, 71553, 4794, 399, 3795597399] = true := ok1723_1913C.down
private def ok1723_1931C : PLift (certOK3 1723 [1931, 1996, 11603, 69573, 4812, 401, 3831273957, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1931 : certOK3 1723 [1931, 1996, 11603, 69573, 4812, 401, 3831273957, 4806] = true := ok1723_1931C.down
private def ok1723_1933C : PLift (certOK3 1723 [1933, 1995, 11591, 69357, 4814, 401, 3835238019, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1933 : certOK3 1723 [1933, 1995, 11591, 69357, 4814, 401, 3835238019, 4806] = true := ok1723_1933C.down
private def ok1723_1949C : PLift (certOK3 1723 [1949, 1990, 11496, 67665, 4830, 402, 3866950515] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1949 : certOK3 1723 [1949, 1990, 11496, 67665, 4830, 402, 3866950515] = true := ok1723_1949C.down
private def ok1723_1951C : PLift (certOK3 1723 [1951, 1989, 11484, 67457, 4832, 403, 3870914577] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1951 : certOK3 1723 [1951, 1989, 11484, 67457, 4832, 403, 3870914577] = true := ok1723_1951C.down
private def ok1723_1973C : PLift (certOK3 1723 [1973, 1981, 11356, 65228, 4854, 404, 3914519259] = true) := ⟨by decide +kernel⟩
private lemma ok1723_1973 : certOK3 1723 [1973, 1981, 11356, 65228, 4854, 404, 3914519259] = true := ok1723_1973C.down

private def window1723C : PLift (windowOK4 1723 1725 1978 [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973] = true) := ⟨by decide +kernel⟩

private lemma chain1723 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1723,1,false)] (1723 + 2) 4 (10^21) := by
  refine linkG4 window1723C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1723_1733, boxG3 ok1723_1741, boxG3 ok1723_1747, boxG3 ok1723_1753, boxG3 ok1723_1759, boxG3 ok1723_1777, boxG3 ok1723_1783, boxG3 ok1723_1787, boxG3 ok1723_1789, boxG3 ok1723_1801, boxG3 ok1723_1811, boxG3 ok1723_1823, boxG3 ok1723_1831, boxG3 ok1723_1847, boxG3 ok1723_1861, boxG3 ok1723_1867, boxG3 ok1723_1871, boxG3 ok1723_1873, boxG3 ok1723_1877, boxG3 ok1723_1879, boxG3 ok1723_1889, boxG3 ok1723_1901, boxG3 ok1723_1907, boxG3 ok1723_1913, boxG3 ok1723_1931, boxG3 ok1723_1933, boxG3 ok1723_1949, boxG3 ok1723_1951, boxG3 ok1723_1973]

private def ok1733_1741C : PLift (certOK3 1733 [1741, 2069, 12832, 94347, 4632, 386, 3474715197, 4626] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1741 : certOK3 1733 [1741, 2069, 12832, 94347, 4632, 386, 3474715197, 4626] = true := ok1733_1741C.down
private def ok1733_1747C : PLift (certOK3 1733 [1747, 2067, 12787, 93380, 4638, 386, 3486676323] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1747 : certOK3 1733 [1747, 2067, 12787, 93380, 4638, 386, 3486676323] = true := ok1733_1747C.down
private def ok1733_1753C : PLift (certOK3 1733 [1753, 2064, 12744, 92425, 4644, 387, 3498637449, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1753 : certOK3 1733 [1753, 2064, 12744, 92425, 4644, 387, 3498637449, 4638] = true := ok1733_1753C.down
private def ok1733_1759C : PLift (certOK3 1733 [1759, 2061, 12700, 91484, 4650, 387, 3510598575] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1759 : certOK3 1733 [1759, 2061, 12700, 91484, 4650, 387, 3510598575] = true := ok1733_1759C.down
private def ok1733_1777C : PLift (certOK3 1733 [1777, 2053, 12572, 88735, 4668, 389, 3546481953, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1777 : certOK3 1733 [1777, 2053, 12572, 88735, 4668, 389, 3546481953, 4662] = true := ok1733_1777C.down
private def ok1733_1783C : PLift (certOK3 1733 [1783, 2050, 12529, 87843, 4674, 389, 3558443079] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1783 : certOK3 1733 [1783, 2050, 12529, 87843, 4674, 389, 3558443079] = true := ok1733_1783C.down
private def ok1733_1787C : PLift (certOK3 1733 [1787, 2048, 12501, 87255, 4678, 390, 3566417163, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1787 : certOK3 1733 [1787, 2048, 12501, 87255, 4678, 390, 3566417163, 4674] = true := ok1733_1787C.down
private def ok1733_1789C : PLift (certOK3 1733 [1789, 2048, 12487, 86963, 4680, 390, 3570404205, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1789 : certOK3 1733 [1789, 2048, 12487, 86963, 4680, 390, 3570404205, 4674] = true := ok1733_1789C.down
private def ok1733_1801C : PLift (certOK3 1733 [1801, 2042, 12404, 85238, 4692, 391, 3594326457, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1801 : certOK3 1733 [1801, 2042, 12404, 85238, 4692, 391, 3594326457, 4686] = true := ok1733_1801C.down
private def ok1733_1811C : PLift (certOK3 1733 [1811, 2038, 12336, 83836, 4702, 392, 3614261667, 4698] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1811 : certOK3 1733 [1811, 2038, 12336, 83836, 4702, 392, 3614261667, 4698] = true := ok1733_1811C.down
private def ok1733_1823C : PLift (certOK3 1733 [1823, 2033, 12255, 82193, 4714, 393, 3638183919, 4710] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1823 : certOK3 1733 [1823, 2033, 12255, 82193, 4714, 393, 3638183919, 4710] = true := ok1733_1823C.down
private def ok1733_1831C : PLift (certOK3 1733 [1831, 2030, 12201, 81121, 4722, 393, 3654132087] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1831 : certOK3 1733 [1831, 2030, 12201, 81121, 4722, 393, 3654132087] = true := ok1733_1831C.down
private def ok1733_1847C : PLift (certOK3 1733 [1847, 2023, 12096, 79034, 4738, 395, 3686028423, 4734] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1847 : certOK3 1733 [1847, 2023, 12096, 79034, 4738, 395, 3686028423, 4734] = true := ok1733_1847C.down
private def ok1733_1861C : PLift (certOK3 1733 [1861, 2018, 12005, 77265, 4752, 396, 3713937717, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1861 : certOK3 1733 [1861, 2018, 12005, 77265, 4752, 396, 3713937717, 4746] = true := ok1733_1861C.down
private def ok1733_1867C : PLift (certOK3 1733 [1867, 2015, 11966, 76524, 4758, 396, 3725898843] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1867 : certOK3 1733 [1867, 2015, 11966, 76524, 4758, 396, 3725898843] = true := ok1733_1867C.down
private def ok1733_1871C : PLift (certOK3 1733 [1871, 2014, 11940, 76034, 4762, 397, 3733872927, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1871 : certOK3 1733 [1871, 2014, 11940, 76034, 4762, 397, 3733872927, 4758] = true := ok1733_1871C.down
private def ok1733_1873C : PLift (certOK3 1733 [1873, 2013, 11928, 75791, 4764, 397, 3737859969, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1873 : certOK3 1733 [1873, 2013, 11928, 75791, 4764, 397, 3737859969, 4758] = true := ok1733_1873C.down
private def ok1733_1877C : PLift (certOK3 1733 [1877, 2012, 11902, 75308, 4768, 397, 3745834053] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1877 : certOK3 1733 [1877, 2012, 11902, 75308, 4768, 397, 3745834053] = true := ok1733_1877C.down
private def ok1733_1879C : PLift (certOK3 1733 [1879, 2011, 11890, 75068, 4770, 397, 3749821095] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1879 : certOK3 1733 [1879, 2011, 11890, 75068, 4770, 397, 3749821095] = true := ok1733_1879C.down
private def ok1733_1889C : PLift (certOK3 1733 [1889, 2007, 11827, 73884, 4780, 398, 3769756305] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1889 : certOK3 1733 [1889, 2007, 11827, 73884, 4780, 398, 3769756305] = true := ok1733_1889C.down
private def ok1733_1901C : PLift (certOK3 1733 [1901, 2002, 11752, 72495, 4792, 399, 3793678557] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1901 : certOK3 1733 [1901, 2002, 11752, 72495, 4792, 399, 3793678557] = true := ok1733_1901C.down
private def ok1733_1907C : PLift (certOK3 1733 [1907, 2000, 11715, 71813, 4798, 400, 3805639683, 4794] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1907 : certOK3 1733 [1907, 2000, 11715, 71813, 4798, 400, 3805639683, 4794] = true := ok1733_1907C.down
private def ok1733_1913C : PLift (certOK3 1733 [1913, 1998, 11678, 71140, 4804, 400, 3817600809] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1913 : certOK3 1733 [1913, 1998, 11678, 71140, 4804, 400, 3817600809] = true := ok1733_1913C.down
private def ok1733_1931C : PLift (certOK3 1733 [1931, 1992, 11570, 69172, 4822, 402, 3853484187, 4818] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1931 : certOK3 1733 [1931, 1992, 11570, 69172, 4822, 402, 3853484187, 4818] = true := ok1733_1931C.down
private def ok1733_1933C : PLift (certOK3 1733 [1933, 1991, 11558, 68957, 4824, 402, 3857471229, 4818] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1933 : certOK3 1733 [1933, 1991, 11558, 68957, 4824, 402, 3857471229, 4818] = true := ok1733_1933C.down
private def ok1733_1949C : PLift (certOK3 1733 [1949, 1985, 11463, 67275, 4840, 403, 3889367565] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1949 : certOK3 1733 [1949, 1985, 11463, 67275, 4840, 403, 3889367565] = true := ok1733_1949C.down
private def ok1733_1951C : PLift (certOK3 1733 [1951, 1985, 11451, 67068, 4842, 403, 3893354607] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1951 : certOK3 1733 [1951, 1985, 11451, 67068, 4842, 403, 3893354607] = true := ok1733_1951C.down
private def ok1733_1973C : PLift (certOK3 1733 [1973, 1977, 11324, 64852, 4864, 405, 3937212069] = true) := ⟨by decide +kernel⟩
private lemma ok1733_1973 : certOK3 1733 [1973, 1977, 11324, 64852, 4864, 405, 3937212069] = true := ok1733_1973C.down

private def window1733C : PLift (windowOK4 1733 1735 1975 [1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973] = true) := ⟨by decide +kernel⟩

private lemma chain1733 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1733,1,false)] (1733 + 2) 4 (10^21) := by
  refine linkG4 window1733C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1733_1741, boxG3 ok1733_1747, boxG3 ok1733_1753, boxG3 ok1733_1759, boxG3 ok1733_1777, boxG3 ok1733_1783, boxG3 ok1733_1787, boxG3 ok1733_1789, boxG3 ok1733_1801, boxG3 ok1733_1811, boxG3 ok1733_1823, boxG3 ok1733_1831, boxG3 ok1733_1847, boxG3 ok1733_1861, boxG3 ok1733_1867, boxG3 ok1733_1871, boxG3 ok1733_1873, boxG3 ok1733_1877, boxG3 ok1733_1879, boxG3 ok1733_1889, boxG3 ok1733_1901, boxG3 ok1733_1907, boxG3 ok1733_1913, boxG3 ok1733_1931, boxG3 ok1733_1933, boxG3 ok1733_1949, boxG3 ok1733_1951, boxG3 ok1733_1973]

private def ok1741_1747C : PLift (certOK3 1741 [1747, 2063, 12758, 92951, 4646, 387, 3502753179, 2898, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1747 : certOK3 1741 [1747, 2063, 12758, 92951, 4646, 387, 3502753179, 2898, 4638] = true := ok1741_1747C.down
private def ok1741_1753C : PLift (certOK3 1741 [1753, 2060, 12714, 92001, 4652, 388, 3514769457] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1753 : certOK3 1741 [1753, 2060, 12714, 92001, 4652, 388, 3514769457] = true := ok1741_1753C.down
private def ok1741_1759C : PLift (certOK3 1741 [1759, 2057, 12671, 91063, 4658, 388, 3526785735, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1759 : certOK3 1741 [1759, 2057, 12671, 91063, 4658, 388, 3526785735, 4650] = true := ok1741_1759C.down
private def ok1741_1777C : PLift (certOK3 1741 [1777, 2049, 12543, 88327, 4676, 390, 3562834569] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1777 : certOK3 1741 [1777, 2049, 12543, 88327, 4676, 390, 3562834569] = true := ok1741_1777C.down
private def ok1741_1783C : PLift (certOK3 1741 [1783, 2046, 12501, 87439, 4682, 390, 3574850847, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1783 : certOK3 1741 [1783, 2046, 12501, 87439, 4682, 390, 3574850847, 4674] = true := ok1741_1783C.down
private def ok1741_1787C : PLift (certOK3 1741 [1787, 2045, 12473, 86854, 4686, 390, 3582861699] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1787 : certOK3 1741 [1787, 2045, 12473, 86854, 4686, 390, 3582861699] = true := ok1741_1787C.down
private def ok1741_1789C : PLift (certOK3 1741 [1789, 2044, 12459, 86564, 4688, 391, 3586867125] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1789 : certOK3 1741 [1789, 2044, 12459, 86564, 4688, 391, 3586867125] = true := ok1741_1789C.down
private def ok1741_1801C : PLift (certOK3 1741 [1801, 2039, 12376, 84847, 4700, 392, 3610899681] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1801 : certOK3 1741 [1801, 2039, 12376, 84847, 4700, 392, 3610899681] = true := ok1741_1801C.down
private def ok1741_1811C : PLift (certOK3 1741 [1811, 2034, 12307, 83451, 4710, 392, 3630926811] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1811 : certOK3 1741 [1811, 2034, 12307, 83451, 4710, 392, 3630926811] = true := ok1741_1811C.down
private def ok1741_1823C : PLift (certOK3 1741 [1823, 2029, 12227, 81815, 4722, 393, 3654959367] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1823 : certOK3 1741 [1823, 2029, 12227, 81815, 4722, 393, 3654959367] = true := ok1741_1823C.down
private def ok1741_1831C : PLift (certOK3 1741 [1831, 2026, 12173, 80749, 4730, 394, 3670981071, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1831 : certOK3 1741 [1831, 2026, 12173, 80749, 4730, 394, 3670981071, 4722] = true := ok1741_1831C.down
private def ok1741_1847C : PLift (certOK3 1741 [1847, 2020, 12068, 78670, 4746, 395, 3703024479] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1847 : certOK3 1741 [1847, 2020, 12068, 78670, 4746, 395, 3703024479] = true := ok1741_1847C.down
private def ok1741_1861C : PLift (certOK3 1741 [1861, 2014, 11977, 76910, 4760, 397, 3731062461] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1861 : certOK3 1741 [1861, 2014, 11977, 76910, 4760, 397, 3731062461] = true := ok1741_1861C.down
private def ok1741_1867C : PLift (certOK3 1741 [1867, 2012, 11939, 76172, 4766, 397, 3743078739, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1867 : certOK3 1741 [1867, 2012, 11939, 76172, 4766, 397, 3743078739, 4758] = true := ok1741_1867C.down
private def ok1741_1871C : PLift (certOK3 1741 [1871, 2010, 11913, 75685, 4770, 397, 3751089591] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1871 : certOK3 1741 [1871, 2010, 11913, 75685, 4770, 397, 3751089591] = true := ok1741_1871C.down
private def ok1741_1873C : PLift (certOK3 1741 [1873, 2009, 11900, 75443, 4772, 398, 3755095017] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1873 : certOK3 1741 [1873, 2009, 11900, 75443, 4772, 398, 3755095017] = true := ok1741_1873C.down
private def ok1741_1877C : PLift (certOK3 1741 [1877, 2008, 11875, 74962, 4776, 398, 3763105869, 4770] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1877 : certOK3 1741 [1877, 2008, 11875, 74962, 4776, 398, 3763105869, 4770] = true := ok1741_1877C.down
private def ok1741_1879C : PLift (certOK3 1741 [1879, 2007, 11862, 74723, 4778, 398, 3767111295, 4770] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1879 : certOK3 1741 [1879, 2007, 11862, 74723, 4778, 398, 3767111295, 4770] = true := ok1741_1879C.down
private def ok1741_1889C : PLift (certOK3 1741 [1889, 2003, 11800, 73544, 4788, 399, 3787138425, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1889 : certOK3 1741 [1889, 2003, 11800, 73544, 4788, 399, 3787138425, 4782] = true := ok1741_1889C.down
private def ok1741_1901C : PLift (certOK3 1741 [1901, 1999, 11725, 72162, 4800, 400, 3811170981, 4794] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1901 : certOK3 1741 [1901, 1999, 11725, 72162, 4800, 400, 3811170981, 4794] = true := ok1741_1901C.down
private def ok1741_1907C : PLift (certOK3 1741 [1907, 1997, 11688, 71483, 4806, 400, 3823187259] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1907 : certOK3 1741 [1907, 1997, 11688, 71483, 4806, 400, 3823187259] = true := ok1741_1907C.down
private def ok1741_1913C : PLift (certOK3 1741 [1913, 1995, 11652, 70814, 4812, 401, 3835203537, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1913 : certOK3 1741 [1913, 1995, 11652, 70814, 4812, 401, 3835203537, 4806] = true := ok1741_1913C.down
private def ok1741_1931C : PLift (certOK3 1741 [1931, 1988, 11543, 68854, 4830, 402, 3871252371] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1931 : certOK3 1741 [1931, 1988, 11543, 68854, 4830, 402, 3871252371] = true := ok1741_1931C.down
private def ok1741_1933C : PLift (certOK3 1741 [1933, 1987, 11531, 68640, 4832, 403, 3875257797] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1933 : certOK3 1741 [1933, 1987, 11531, 68640, 4832, 403, 3875257797] = true := ok1741_1933C.down
private def ok1741_1949C : PLift (certOK3 1741 [1949, 1982, 11437, 66966, 4848, 404, 3907301205, 4842] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1949 : certOK3 1741 [1949, 1982, 11437, 66966, 4848, 404, 3907301205, 4842] = true := ok1741_1949C.down
private def ok1741_1951C : PLift (certOK3 1741 [1951, 1981, 11425, 66760, 4850, 404, 3911306631, 4842] = true) := ⟨by decide +kernel⟩
private lemma ok1741_1951 : certOK3 1741 [1951, 1981, 11425, 66760, 4850, 404, 3911306631, 4842] = true := ok1741_1951C.down

private def window1741C : PLift (windowOK4 1741 1743 1972 [1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951] = true) := ⟨by decide +kernel⟩

private lemma chain1741 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1741,1,false)] (1741 + 2) 4 (10^21) := by
  refine linkG4 window1741C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1741_1747, boxG3 ok1741_1753, boxG3 ok1741_1759, boxG3 ok1741_1777, boxG3 ok1741_1783, boxG3 ok1741_1787, boxG3 ok1741_1789, boxG3 ok1741_1801, boxG3 ok1741_1811, boxG3 ok1741_1823, boxG3 ok1741_1831, boxG3 ok1741_1847, boxG3 ok1741_1861, boxG3 ok1741_1867, boxG3 ok1741_1871, boxG3 ok1741_1873, boxG3 ok1741_1877, boxG3 ok1741_1879, boxG3 ok1741_1889, boxG3 ok1741_1901, boxG3 ok1741_1907, boxG3 ok1741_1913, boxG3 ok1741_1931, boxG3 ok1741_1933, boxG3 ok1741_1949, boxG3 ok1741_1951]

private def ok1747_1753C : PLift (certOK3 1747 [1753, 2057, 12693, 91685, 4658, 388, 3526868463, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1753 : certOK3 1747 [1753, 2057, 12693, 91685, 4658, 388, 3526868463, 4650] = true := ok1747_1753C.down
private def ok1747_1759C : PLift (certOK3 1747 [1759, 2054, 12649, 90751, 4664, 389, 3538926105] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1759 : certOK3 1747 [1759, 2054, 12649, 90751, 4664, 389, 3538926105] = true := ok1747_1759C.down
private def ok1747_1777C : PLift (certOK3 1747 [1777, 2046, 12521, 88024, 4682, 390, 3575099031, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1777 : certOK3 1747 [1777, 2046, 12521, 88024, 4682, 390, 3575099031, 4674] = true := ok1747_1777C.down
private def ok1747_1783C : PLift (certOK3 1747 [1783, 2044, 12479, 87139, 4688, 391, 3587156673] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1783 : certOK3 1747 [1783, 2044, 12479, 87139, 4688, 391, 3587156673] = true := ok1747_1783C.down
private def ok1747_1787C : PLift (certOK3 1747 [1787, 2042, 12451, 86556, 4692, 391, 3595195101, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1787 : certOK3 1747 [1787, 2042, 12451, 86556, 4692, 391, 3595195101, 4686] = true := ok1747_1787C.down
private def ok1747_1789C : PLift (certOK3 1747 [1789, 2041, 12437, 86266, 4694, 391, 3599214315, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1789 : certOK3 1747 [1789, 2041, 12437, 86266, 4694, 391, 3599214315, 4686] = true := ok1747_1789C.down
private def ok1747_1801C : PLift (certOK3 1747 [1801, 2036, 12355, 84555, 4706, 392, 3623329599, 4698] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1801 : certOK3 1747 [1801, 2036, 12355, 84555, 4706, 392, 3623329599, 4698] = true := ok1747_1801C.down
private def ok1747_1811C : PLift (certOK3 1747 [1811, 2032, 12286, 83164, 4716, 393, 3643425669, 4710] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1811 : certOK3 1747 [1811, 2032, 12286, 83164, 4716, 393, 3643425669, 4710] = true := ok1747_1811C.down
private def ok1747_1823C : PLift (certOK3 1747 [1823, 2027, 12206, 81534, 4728, 394, 3667540953, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1823 : certOK3 1747 [1823, 2027, 12206, 81534, 4728, 394, 3667540953, 4722] = true := ok1747_1823C.down
private def ok1747_1831C : PLift (certOK3 1747 [1831, 2023, 12152, 80471, 4736, 395, 3683617809] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1831 : certOK3 1747 [1831, 2023, 12152, 80471, 4736, 395, 3683617809] = true := ok1747_1831C.down
private def ok1747_1847C : PLift (certOK3 1747 [1847, 2017, 12047, 78400, 4752, 396, 3715771521, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1847 : certOK3 1747 [1847, 2017, 12047, 78400, 4752, 396, 3715771521, 4746] = true := ok1747_1847C.down
private def ok1747_1861C : PLift (certOK3 1747 [1861, 2011, 11956, 76646, 4766, 397, 3743906019, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1861 : certOK3 1747 [1861, 2011, 11956, 76646, 4766, 397, 3743906019, 4758] = true := ok1747_1861C.down
private def ok1747_1867C : PLift (certOK3 1747 [1867, 2009, 11918, 75910, 4772, 398, 3755963661] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1867 : certOK3 1747 [1867, 2009, 11918, 75910, 4772, 398, 3755963661] = true := ok1747_1867C.down
private def ok1747_1871C : PLift (certOK3 1747 [1871, 2008, 11893, 75425, 4776, 398, 3764002089, 4770] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1871 : certOK3 1747 [1871, 2008, 11893, 75425, 4776, 398, 3764002089, 4770] = true := ok1747_1871C.down
private def ok1747_1873C : PLift (certOK3 1747 [1873, 2007, 11880, 75184, 4778, 398, 3768021303, 4770] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1873 : certOK3 1747 [1873, 2007, 11880, 75184, 4778, 398, 3768021303, 4770] = true := ok1747_1873C.down
private def ok1747_1877C : PLift (certOK3 1747 [1877, 2005, 11855, 74705, 4782, 398, 3776059731] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1877 : certOK3 1747 [1877, 2005, 11855, 74705, 4782, 398, 3776059731] = true := ok1747_1877C.down
private def ok1747_1879C : PLift (certOK3 1747 [1879, 2005, 11842, 74467, 4784, 399, 3780078945] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1879 : certOK3 1747 [1879, 2005, 11842, 74467, 4784, 399, 3780078945] = true := ok1747_1879C.down
private def ok1747_1889C : PLift (certOK3 1747 [1889, 2001, 11779, 73292, 4794, 399, 3800175015] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1889 : certOK3 1747 [1889, 2001, 11779, 73292, 4794, 399, 3800175015] = true := ok1747_1889C.down
private def ok1747_1901C : PLift (certOK3 1747 [1901, 1996, 11705, 71914, 4806, 400, 3824290299] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1901 : certOK3 1747 [1901, 1996, 11705, 71914, 4806, 400, 3824290299] = true := ok1747_1901C.down
private def ok1747_1907C : PLift (certOK3 1747 [1907, 1994, 11668, 71238, 4812, 401, 3836347941, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1907 : certOK3 1747 [1907, 1994, 11668, 71238, 4812, 401, 3836347941, 4806] = true := ok1747_1907C.down
private def ok1747_1913C : PLift (certOK3 1747 [1913, 1992, 11632, 70570, 4818, 401, 3848405583] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1913 : certOK3 1747 [1913, 1992, 11632, 70570, 4818, 401, 3848405583] = true := ok1747_1913C.down
private def ok1747_1931C : PLift (certOK3 1747 [1931, 1985, 11523, 68617, 4836, 403, 3884578509, 4830] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1931 : certOK3 1747 [1931, 1985, 11523, 68617, 4836, 403, 3884578509, 4830] = true := ok1747_1931C.down
private def ok1747_1933C : PLift (certOK3 1747 [1933, 1985, 11511, 68405, 4838, 403, 3888597723, 4830] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1933 : certOK3 1747 [1933, 1985, 11511, 68405, 4838, 403, 3888597723, 4830] = true := ok1747_1933C.down
private def ok1747_1949C : PLift (certOK3 1747 [1949, 1979, 11417, 66736, 4854, 404, 3920751435] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1949 : certOK3 1747 [1949, 1979, 11417, 66736, 4854, 404, 3920751435] = true := ok1747_1949C.down
private def ok1747_1951C : PLift (certOK3 1747 [1951, 1979, 11405, 66531, 4856, 405, 3924770649] = true) := ⟨by decide +kernel⟩
private lemma ok1747_1951 : certOK3 1747 [1951, 1979, 11405, 66531, 4856, 405, 3924770649] = true := ok1747_1951C.down

private def window1747C : PLift (windowOK4 1747 1749 1970 [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951] = true) := ⟨by decide +kernel⟩

private lemma chain1747 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1747,1,false)] (1747 + 2) 4 (10^21) := by
  refine linkG4 window1747C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1747_1753, boxG3 ok1747_1759, boxG3 ok1747_1777, boxG3 ok1747_1783, boxG3 ok1747_1787, boxG3 ok1747_1789, boxG3 ok1747_1801, boxG3 ok1747_1811, boxG3 ok1747_1823, boxG3 ok1747_1831, boxG3 ok1747_1847, boxG3 ok1747_1861, boxG3 ok1747_1867, boxG3 ok1747_1871, boxG3 ok1747_1873, boxG3 ok1747_1877, boxG3 ok1747_1879, boxG3 ok1747_1889, boxG3 ok1747_1901, boxG3 ok1747_1907, boxG3 ok1747_1913, boxG3 ok1747_1931, boxG3 ok1747_1933, boxG3 ok1747_1949, boxG3 ok1747_1951]

private def ok1753_1759C : PLift (certOK3 1753 [1759, 2052, 12628, 90440, 4670, 389, 3551066475, 2910, 4662] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1759 : certOK3 1753 [1759, 2052, 12628, 90440, 4670, 389, 3551066475, 2910, 4662] = true := ok1753_1759C.down
private def ok1753_1777C : PLift (certOK3 1753 [1777, 2044, 12500, 87723, 4688, 391, 3587363493] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1777 : certOK3 1753 [1777, 2044, 12500, 87723, 4688, 391, 3587363493] = true := ok1753_1777C.down
private def ok1753_1783C : PLift (certOK3 1753 [1783, 2041, 12458, 86841, 4694, 391, 3599462499, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1783 : certOK3 1753 [1783, 2041, 12458, 86841, 4694, 391, 3599462499, 4686] = true := ok1753_1783C.down
private def ok1753_1787C : PLift (certOK3 1753 [1787, 2039, 12430, 86260, 4698, 391, 3607528503] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1787 : certOK3 1753 [1787, 2039, 12430, 86260, 4698, 391, 3607528503] = true := ok1753_1787C.down
private def ok1753_1789C : PLift (certOK3 1753 [1789, 2038, 12416, 85971, 4700, 392, 3611561505] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1789 : certOK3 1753 [1789, 2038, 12416, 85971, 4700, 392, 3611561505] = true := ok1753_1789C.down
private def ok1753_1801C : PLift (certOK3 1753 [1801, 2033, 12333, 84266, 4712, 393, 3635759517] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1801 : certOK3 1753 [1801, 2033, 12333, 84266, 4712, 393, 3635759517] = true := ok1753_1801C.down
private def ok1753_1811C : PLift (certOK3 1753 [1811, 2029, 12265, 82879, 4722, 393, 3655924527] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1811 : certOK3 1753 [1811, 2029, 12265, 82879, 4722, 393, 3655924527] = true := ok1753_1811C.down
private def ok1753_1823C : PLift (certOK3 1753 [1823, 2024, 12185, 81255, 4734, 394, 3680122539] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1823 : certOK3 1753 [1823, 2024, 12185, 81255, 4734, 394, 3680122539] = true := ok1753_1823C.down
private def ok1753_1831C : PLift (certOK3 1753 [1831, 2021, 12131, 80196, 4742, 395, 3696254547, 4734] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1831 : certOK3 1753 [1831, 2021, 12131, 80196, 4742, 395, 3696254547, 4734] = true := ok1753_1831C.down
private def ok1753_1847C : PLift (certOK3 1753 [1847, 2014, 12026, 78132, 4758, 396, 3728518563] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1847 : certOK3 1753 [1847, 2014, 12026, 78132, 4758, 396, 3728518563] = true := ok1753_1847C.down
private def ok1753_1861C : PLift (certOK3 1753 [1861, 2009, 11936, 76384, 4772, 398, 3756749577] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1861 : certOK3 1753 [1861, 2009, 11936, 76384, 4772, 398, 3756749577] = true := ok1753_1861C.down
private def ok1753_1867C : PLift (certOK3 1753 [1867, 2006, 11898, 75650, 4778, 398, 3768848583, 4770] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1867 : certOK3 1753 [1867, 2006, 11898, 75650, 4778, 398, 3768848583, 4770] = true := ok1753_1867C.down
private def ok1753_1871C : PLift (certOK3 1753 [1871, 2005, 11872, 75167, 4782, 398, 3776914587] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1871 : certOK3 1753 [1871, 2005, 11872, 75167, 4782, 398, 3776914587] = true := ok1753_1871C.down
private def ok1753_1873C : PLift (certOK3 1753 [1873, 2004, 11860, 74927, 4784, 399, 3780947589] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1873 : certOK3 1753 [1873, 2004, 11860, 74927, 4784, 399, 3780947589] = true := ok1753_1873C.down
private def ok1753_1877C : PLift (certOK3 1753 [1877, 2003, 11834, 74449, 4788, 399, 3789013593, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1877 : certOK3 1753 [1877, 2003, 11834, 74449, 4788, 399, 3789013593, 4782] = true := ok1753_1877C.down
private def ok1753_1879C : PLift (certOK3 1753 [1879, 2002, 11822, 74212, 4790, 399, 3793046595, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1879 : certOK3 1753 [1879, 2002, 11822, 74212, 4790, 399, 3793046595, 4782] = true := ok1753_1879C.down
private def ok1753_1889C : PLift (certOK3 1753 [1889, 1998, 11759, 73041, 4800, 400, 3813211605, 4794] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1889 : certOK3 1753 [1889, 1998, 11759, 73041, 4800, 400, 3813211605, 4794] = true := ok1753_1889C.down
private def ok1753_1901C : PLift (certOK3 1753 [1901, 1994, 11685, 71668, 4812, 401, 3837409617, 4806] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1901 : certOK3 1753 [1901, 1994, 11685, 71668, 4812, 401, 3837409617, 4806] = true := ok1753_1901C.down
private def ok1753_1907C : PLift (certOK3 1753 [1907, 1992, 11648, 70994, 4818, 401, 3849508623] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1907 : certOK3 1753 [1907, 1992, 11648, 70994, 4818, 401, 3849508623] = true := ok1753_1907C.down
private def ok1753_1913C : PLift (certOK3 1753 [1913, 1989, 11612, 70329, 4824, 402, 3861607629, 4818] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1913 : certOK3 1753 [1913, 1989, 11612, 70329, 4824, 402, 3861607629, 4818] = true := ok1753_1913C.down
private def ok1753_1931C : PLift (certOK3 1753 [1931, 1983, 11503, 68382, 4842, 403, 3897904647] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1931 : certOK3 1753 [1931, 1983, 11503, 68382, 4842, 403, 3897904647] = true := ok1753_1931C.down
private def ok1753_1933C : PLift (certOK3 1753 [1933, 1982, 11492, 68171, 4844, 404, 3901937649] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1933 : certOK3 1753 [1933, 1982, 11492, 68171, 4844, 404, 3901937649] = true := ok1753_1933C.down
private def ok1753_1949C : PLift (certOK3 1753 [1949, 1977, 11397, 66507, 4860, 405, 3934201665, 4854] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1949 : certOK3 1753 [1949, 1977, 11397, 66507, 4860, 405, 3934201665, 4854] = true := ok1753_1949C.down
private def ok1753_1951C : PLift (certOK3 1753 [1951, 1976, 11386, 66303, 4862, 405, 3938234667, 4854] = true) := ⟨by decide +kernel⟩
private lemma ok1753_1951 : certOK3 1753 [1951, 1976, 11386, 66303, 4862, 405, 3938234667, 4854] = true := ok1753_1951C.down

private def window1753C : PLift (windowOK4 1753 1755 1968 [1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951] = true) := ⟨by decide +kernel⟩

private lemma chain1753 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1753,1,false)] (1753 + 2) 4 (10^21) := by
  refine linkG4 window1753C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1753_1759, boxG3 ok1753_1777, boxG3 ok1753_1783, boxG3 ok1753_1787, boxG3 ok1753_1789, boxG3 ok1753_1801, boxG3 ok1753_1811, boxG3 ok1753_1823, boxG3 ok1753_1831, boxG3 ok1753_1847, boxG3 ok1753_1861, boxG3 ok1753_1867, boxG3 ok1753_1871, boxG3 ok1753_1873, boxG3 ok1753_1877, boxG3 ok1753_1879, boxG3 ok1753_1889, boxG3 ok1753_1901, boxG3 ok1753_1907, boxG3 ok1753_1913, boxG3 ok1753_1931, boxG3 ok1753_1933, boxG3 ok1753_1949, boxG3 ok1753_1951]


private def band_okC : PLift (bandOK 1709 1759 [1709, 1721, 1723, 1733, 1741, 1747, 1753] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1709, 1721, 1723, 1733, 1741, 1747, 1753], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chain1709, chain1721, chain1723, chain1733, chain1741, chain1747, chain1753]

end Erdos470Band1709

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := Erdos470Band1709.bandG5 Erdos470Band1709.band_okC.down Erdos470Band1709.chains
