import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1.H3:
-- hypothesis H3 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1619, 1709).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1619 ≤ A < 1709 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n that are 0 mod 9, or not divisible by a prime
q in {5, 7, 11} dividing σ(A)σ(B), cannot occur (q divides both σ(n) and n). Other small values
not covered directly are listed as exceptions; for each, every candidate p2 either adds p2 (or p3)
to a subset, or (size forcing every tail exponent to 1) the equation σ(n) - 2n = t, which is
linear in p4 once p2 and p3 are fixed, is checked to have no whole solution p4 > p3 for every
p3 below the cutoff where p4 ≤ p3 would follow. All box data is checked by kernel computation;
the divisor lists are generated and validated inside it.
-/

namespace Erdos470Band1619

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


/-- One value y of the third tail prime on the equation route: either Q y ≤ P (y + 1), or the
forced fourth prime z = (P (y + 1) - t) / (Q y - P (y + 1)) is not a whole number above y. -/
private def eqY (a b t y : ℕ) : Bool :=
  Nat.ble a b || Nat.ble 1 ((b - t) % (a - b)) || Nat.ble ((b - t) / (a - b)) y

private lemma eqY_spec {P Q t y z : ℕ} (ht : t < P) (heq : P * (y + 1) * (z + 1) = Q * y * z + t)
    (hyz : y < z) (h : eqY (Q * y) (P * (y + 1)) t y = true) : False := by
  have htb : t < P * (y + 1) := lt_of_lt_of_le ht (Nat.le_mul_of_pos_right P (by omega))
  simp only [eqY, Bool.or_eq_true, Nat.ble_eq] at h
  generalize hb : P * (y + 1) = b at heq h htb
  generalize ha : Q * y = a at heq h
  have e1 : b * (z + 1) = b * z + b := by ring
  rcases Nat.lt_or_ge b a with hab | hab
  · obtain ⟨u, rfl⟩ : ∃ u, a = b + u := ⟨a - b, by omega⟩
    have e2 : (b + u) * z = b * z + u * z := by ring
    have hu : 0 < u := by omega
    have hw : b - t = u * z := by omega
    simp only [Nat.add_sub_cancel_left, hw, Nat.mul_mod_right, Nat.mul_div_cancel_left z hu] at h
    omega
  · have e2 : a * z ≤ b * z := Nat.mul_le_mul_right z hab
    omega

private lemma eqBig {P Q t y z : ℕ} (hPQ : P < Q)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) (hyz : y < z) (hy : (P + Q) / (Q - P) + 1 ≤ y) :
    False := by
  have hR : 0 < Q - P := by omega
  have h1 := Nat.lt_mul_div_succ (P + Q) hR
  have h2 : (Q - P) * ((P + Q) / (Q - P) + 1) ≤ (Q - P) * y := Nat.mul_le_mul_left _ hy
  have h3 : P + Q < (Q - P) * y := lt_of_lt_of_le h1 h2
  clear h1 h2 hy
  obtain ⟨R, rfl⟩ : ∃ R, Q = P + R := ⟨Q - P, by omega⟩
  rw [Nat.add_sub_cancel_left] at h3
  have h4 : (P + (P + R)) * z < R * y * z := Nat.mul_lt_mul_of_pos_right h3 (by omega)
  have e1 : P * (y + 1) * (z + 1) = P * y * z + P * y + P * z + P := by ring
  have e2 : (P + R) * y * z = P * y * z + R * y * z := by ring
  have e3 : (P + (P + R)) * z = P * z + P * z + R * z := by ring
  have e4 : P * (y + 1) ≤ P * z := Nat.mul_le_mul_left P (by omega)
  have e5 : P * (y + 1) = P * y + P := by ring
  omega

/-- The equation route for one excepted value t at second tail prime x: with every tail exponent 1,
σ(n) - 2n = t reads P (y + 1) (z + 1) = Q y z + t, and every odd y in [x + 2, cap3) below the
cut-off where z ≤ y is checked. -/
private def eqXPQ (P Q cap3 t x : ℕ) : Bool :=
  Nat.blt P Q && Nat.blt t P &&
  (List.range ((min cap3 ((P + Q) / (Q - P) + 1) - x) / 2)).all (fun k =>
    eqY (Q * (x + 2 + 2 * k)) (P * (x + 2 + 2 * k + 1)) t (x + 2 + 2 * k))

private lemma eqX_spec {P Q cap3 t x y z : ℕ} (h : eqXPQ P Q cap3 t x = true)
    (hx : Odd x) (hy : Odd y) (hxy : x + 2 ≤ y) (hyc : y < cap3) (hyz : y < z)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) : False := by
  simp only [eqXPQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hPQ, htP⟩, hall⟩ := h
  by_cases hbig : (P + Q) / (Q - P) + 1 ≤ y
  · exact eqBig hPQ heq hyz hbig
  · generalize (P + Q) / (Q - P) + 1 = M at hbig hall
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hk : j - i - 1 ∈ List.range ((min cap3 M - (2 * i + 1)) / 2) :=
      List.mem_range.mpr (by omega)
    have hj := List.all_eq_true.mp hall _ hk
    have hy' : 2 * i + 1 + 2 + 2 * (j - i - 1) = 2 * j + 1 := by omega
    rw [hy'] at hj
    exact eqY_spec htP heq hyz hj

private lemma four_le {c X2 X3 X4 : ℕ} (h2 : c ≤ X2) (h3 : c ≤ X3) (h4 : c ≤ X4)
    (hsq : c * c ≤ X2 ∨ c * c ≤ X3 ∨ c * c ≤ X4) : c * c * c * c ≤ X2 * X3 * X4 := by
  rcases hsq with h | h | h
  · exact Nat.mul_le_mul (Nat.mul_le_mul h h3) h4
  · calc c * c * c * c = c * (c * c) * c := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h) h4
  · calc c * c * c * c = c * c * (c * c) := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h

/-- smallF with a fast first test: a common factor with the product of the primes below 64 that is
smaller than m already shows m is not prime. -/
private def smallG (m : ℕ) : Bool :=
  Nat.blt 1 (Nat.gcd m 117288381359406970983270) &&
    (Nat.blt (Nat.gcd m 117288381359406970983270) m || smallF m)

private lemma smallG_spec {m : ℕ} (hp : m.Prime) (h : smallG m = true) : False := by
  simp only [smallG, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2 | h2⟩ := h
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m 117288381359406970983270) with h3 | h3 <;> omega
  · exact smallF_spec hp h2

/-- exOK with a fourth route: for the one value te, the second tail prime is in a listed group whose
equation check (eqXPQ) is proved in its own declaration. -/
private def exOKe (ivs : List (ℕ × ℕ)) (d1 C cap2 cap3 te t : ℕ) (eqss : List (List ℕ)) : Bool :=
  (List.range (cap2 - C)).all (fun i =>
    smallG (C + i) || (decide (C + i ≤ t) && covd ivs (t - (C + i))) ||
    (decide (cap3 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 ≤ t + 1 - cap3) && decide (t - (C + i) - 1 ≤ iv.2))) ||
    (decide (1000000000000000000000 ≤ d1 * C * C * C * C) && decide (t = te) &&
      eqss.any (fun xs => xs.any (fun x => decide (x = C + i)))))

private def checkPairG3 (A B LL K Smin cap2 cap3 te : ℕ) (eqss : List (List ℕ)) (exs : List ℕ)
    (L : List ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A * B
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE A 1 * sigmaPE B 1) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOKe ivs d1 (B + 2) cap2 cap3 te t eqss) &&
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

private def boxOK3 (A B cap2 cap3 cap4 LL K Smin te : ℕ) (eqss : List (List ℕ)) (exs L : List ℕ) : Bool :=
  @decide (boxNum3 A B cap2 cap3 cap4 LL K Smin) (boxNum3D A B cap2 cap3 cap4 LL K Smin) &&
  checkPairG3 A B LL K Smin cap2 cap3 te eqss exs L

private lemma boxG3E {A B cap2 cap3 cap4 LL K Smin te : ℕ} {eqss : List (List ℕ)} {exs L0 : List ℕ}
    (hok : boxOK3 A B cap2 cap3 cap4 LL K Smin te eqss exs L0 = true)
    (hE : ∀ xs ∈ eqss, xs.all (fun x =>
      eqXPQ (2304 * (A + 1) * (B + 1) * (x + 1)) (2 * (1155 * A * B) * x) cap3 te x) = true) :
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
        have hex : exOKe ivs0 d1 (B + 2) cap2 cap3 te t0 eqss = true := List.all_eq_true.mp hexs_all t0 ht0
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
        rcases hexi with ((hsm | ⟨hpt, hcv⟩) | ⟨hc3, hcv3⟩) | ⟨⟨hbig21, hte⟩, hmem⟩
        · exact (smallG_spec hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec hvalid0 (by rw [hD]; exact hcv))
            (by clear * - hpt hD; omega)
        · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcv3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3)
            (by clear * - hcond hc3 hp3_lt hD; omega) (by clear * - hcond hp23 hp3_lt hc3 hD; omega)
          exact hins p3 hp3_p (by omega) hp3_dvd (Δ - p3) ⟨T, hT, hs⟩ (by clear * - hc3 hp3_lt hD; omega)
        · have hsqp : ∀ {p a : ℕ}, p.Prime → B + 2 ≤ p → 2 ≤ a → (B + 2) * (B + 2) ≤ p ^ a :=
            fun hp hc ha => le_trans (Nat.mul_le_mul hc hc)
              (by rw [← sq]; exact Nat.pow_le_pow_right hp.pos ha)
          have hexp : a2 = 1 ∧ a3 = 1 ∧ a4 = 1 := by
            by_contra hne
            have hsq : (B + 2) * (B + 2) ≤ p2 ^ a2 ∨ (B + 2) * (B + 2) ≤ p3 ^ a3 ∨
                (B + 2) * (B + 2) ≤ p4 ^ a4 := by
              by_cases h2 : 2 ≤ a2
              · exact Or.inl (hsqp hp2_p hp2_C h2)
              by_cases h3 : 2 ≤ a3
              · exact Or.inr (Or.inl (hsqp hp3_p (by omega) h3))
              by_cases h4 : 2 ≤ a4
              · exact Or.inr (Or.inr (hsqp hp4_p (by omega) h4))
              exact absurd ⟨by omega, by omega, by omega⟩ hne
            have h4 := four_le (le_trans hp2_C hp2_le_pow) (le_trans (by omega) hp3_le_pow)
              (le_trans (by omega) hp4_le_pow) hsq
            have h5 : d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) ≤ n := by
              rw [hn_d1, hP_def]; exact Nat.mul_le_mul_left d1 h4
            have h6 : d1 * (B + 2) * (B + 2) * (B + 2) * (B + 2) =
                d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) := by ring
            omega
          obtain ⟨rfl, rfl, rfl⟩ := hexp
          have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by
            show sigmaPE p 0 + p ^ (0 + 1) = p + 1
            simp [sigmaPE, add_comm]
          have e1 : ∑ d ∈ n.divisors, d = (S0 + d1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
            rw [hsig_d1', hs1, hs1, hs1]; ring
          have e2 : 2 * n = 2 * d1 * p2 * p3 * p4 := by rw [hn_d1, hP_def]; ring
          have hΔ : Δ = (∑ d ∈ n.divisors, d) - 2 * n := rfl
          have heq : (S0 + d1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * d1 * p2 * p3 * p4 + t0 := by
            have h1 := hAb_div
            omega
          obtain ⟨xs, hxs, hxa⟩ := List.any_eq_true.mp hmem
          obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hxa
          have hxp : x = p2 := by simpa using hxe
          subst hxp
          have heqx := List.all_eq_true.mp (hE xs hxs) x hx
          rw [hsig_d1, hs1, hs1, hd1_def, hte] at heq
          exact (eqX_spec heqx hp2_odd hp3_odd (by omega) hp3_lt (by omega) heq).elim
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

private lemma boxG3 {A B cap2 cap3 cap4 LL K Smin : ℕ} {exs L0 : List ℕ}
    (hok : boxOK3 A B cap2 cap3 cap4 LL K Smin 0 [] exs L0 = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 3 (10^21) :=
  boxG3E hok (by simp)

private def certOK3E (A te : ℕ) (eqss : List (List ℕ)) (c : List ℕ) : Bool :=
  boxOK3 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    te eqss (c.drop 7) (genBase A (c.getD 0 0) 1 1)

private def certOK3 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK3 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    0 [] (c.drop 7) (genBase A (c.getD 0 0) 1 1)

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

private def ok1619_1621C : PLift (certOK3 1619 [1621, 2195, 14258, 125089, 6015, 501, 3022901715] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1621 : certOK3 1619 [1621, 2195, 14258, 125089, 6015, 501, 3022901715] = true := ok1619_1621C.down
private def ok1619_1627C : PLift (certOK3 1619 [1627, 2192, 14205, 123712, 4404, 367, 3034076925] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1627 : certOK3 1619 [1627, 2192, 14205, 123712, 4404, 367, 3034076925] = true := ok1619_1627C.down
private def ok1619_1637C : PLift (certOK3 1619 [1637, 2186, 14118, 121461, 4414, 368, 3052702275] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1637 : certOK3 1619 [1637, 2186, 14118, 121461, 4414, 368, 3052702275] = true := ok1619_1637C.down
private def ok1619_1657C : PLift (certOK3 1619 [1657, 2174, 13948, 117121, 4434, 369, 3089952975] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1657 : certOK3 1619 [1657, 2174, 13948, 117121, 4434, 369, 3089952975] = true := ok1619_1657C.down
private def ok1619_1663C : PLift (certOK3 1619 [1663, 2171, 13898, 115859, 4440, 370, 3101128185] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1663 : certOK3 1619 [1663, 2171, 13898, 115859, 4440, 370, 3101128185] = true := ok1619_1663C.down
private def ok1619_1667C : PLift (certOK3 1619 [1667, 2168, 13865, 115028, 4444, 370, 3108578325] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1667 : certOK3 1619 [1667, 2168, 13865, 115028, 4444, 370, 3108578325] = true := ok1619_1667C.down
private def ok1619_1669C : PLift (certOK3 1619 [1669, 2167, 13848, 114616, 4446, 370, 3112303395] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1669 : certOK3 1619 [1669, 2167, 13848, 114616, 4446, 370, 3112303395] = true := ok1619_1669C.down
private def ok1619_1693C : PLift (certOK3 1619 [1693, 2154, 13652, 109816, 4470, 372, 3157004235] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1693 : certOK3 1619 [1693, 2154, 13652, 109816, 4470, 372, 3157004235] = true := ok1619_1693C.down
private def ok1619_1697C : PLift (certOK3 1619 [1697, 2152, 13620, 109042, 4474, 373, 3164454375, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1697 : certOK3 1619 [1697, 2152, 13620, 109042, 4474, 373, 3164454375, 4470] = true := ok1619_1697C.down
private def ok1619_1699C : PLift (certOK3 1619 [1699, 2151, 13604, 108658, 4476, 373, 3168179445, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1699 : certOK3 1619 [1699, 2151, 13604, 108658, 4476, 373, 3168179445, 4470] = true := ok1619_1699C.down
private def ok1619_1709C : PLift (certOK3 1619 [1709, 2146, 13524, 106764, 4486, 374, 3186804795] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1709 : certOK3 1619 [1709, 2146, 13524, 106764, 4486, 374, 3186804795] = true := ok1619_1709C.down
private def ok1619_1721C : PLift (certOK3 1619 [1721, 2139, 13430, 104549, 4498, 375, 3209155215] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1721 : certOK3 1619 [1721, 2139, 13430, 104549, 4498, 375, 3209155215] = true := ok1619_1721C.down
private def ok1619_1723C : PLift (certOK3 1619 [1723, 2138, 13414, 104185, 4500, 375, 3212880285] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1723 : certOK3 1619 [1723, 2138, 13414, 104185, 4500, 375, 3212880285] = true := ok1619_1723C.down
private def ok1619_1733C : PLift (certOK3 1619 [1733, 2133, 13337, 102394, 4510, 376, 3231505635] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1733 : certOK3 1619 [1733, 2133, 13337, 102394, 4510, 376, 3231505635] = true := ok1619_1733C.down
private def ok1619_1741C : PLift (certOK3 1619 [1741, 2129, 13276, 100991, 4518, 376, 3246405915] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1741 : certOK3 1619 [1741, 2129, 13276, 100991, 4518, 376, 3246405915] = true := ok1619_1741C.down
private def ok1619_1747C : PLift (certOK3 1619 [1747, 2126, 13230, 99955, 4524, 377, 3257581125] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1747 : certOK3 1619 [1747, 2126, 13230, 99955, 4524, 377, 3257581125] = true := ok1619_1747C.down
private def ok1619_1753C : PLift (certOK3 1619 [1753, 2123, 13185, 98933, 4530, 377, 3268756335] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1753 : certOK3 1619 [1753, 2123, 13185, 98933, 4530, 377, 3268756335] = true := ok1619_1753C.down
private def ok1619_1759C : PLift (certOK3 1619 [1759, 2120, 13140, 97926, 4536, 378, 3279931545] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1759 : certOK3 1619 [1759, 2120, 13140, 97926, 4536, 378, 3279931545] = true := ok1619_1759C.down
private def ok1619_1777C : PLift (certOK3 1619 [1777, 2112, 13007, 94983, 4554, 379, 3313457175] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1777 : certOK3 1619 [1777, 2112, 13007, 94983, 4554, 379, 3313457175] = true := ok1619_1777C.down
private def ok1619_1783C : PLift (certOK3 1619 [1783, 2109, 12963, 94028, 4560, 380, 3324632385] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1783 : certOK3 1619 [1783, 2109, 12963, 94028, 4560, 380, 3324632385] = true := ok1619_1783C.down
private def ok1619_1787C : PLift (certOK3 1619 [1787, 2107, 12934, 93399, 4564, 380, 3332082525] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1787 : certOK3 1619 [1787, 2107, 12934, 93399, 4564, 380, 3332082525] = true := ok1619_1787C.down
private def ok1619_1789C : PLift (certOK3 1619 [1789, 2106, 12920, 93087, 4566, 380, 3335807595] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1789 : certOK3 1619 [1789, 2106, 12920, 93087, 4566, 380, 3335807595] = true := ok1619_1789C.down
private def ok1619_1801C : PLift (certOK3 1619 [1801, 2101, 12834, 91240, 4578, 381, 3358158015] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1801 : certOK3 1619 [1801, 2101, 12834, 91240, 4578, 381, 3358158015] = true := ok1619_1801C.down
private def ok1619_1811C : PLift (certOK3 1619 [1811, 2096, 12763, 89739, 4588, 382, 3376783365] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1811 : certOK3 1619 [1811, 2096, 12763, 89739, 4588, 382, 3376783365] = true := ok1619_1811C.down
private def ok1619_1823C : PLift (certOK3 1619 [1823, 2091, 12679, 87980, 4600, 383, 3399133785] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1823 : certOK3 1619 [1823, 2091, 12679, 87980, 4600, 383, 3399133785] = true := ok1619_1823C.down
private def ok1619_1831C : PLift (certOK3 1619 [1831, 2087, 12623, 86833, 4608, 384, 3414034065] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1831 : certOK3 1619 [1831, 2087, 12623, 86833, 4608, 384, 3414034065] = true := ok1619_1831C.down
private def ok1619_1847C : PLift (certOK3 1619 [1847, 2080, 12514, 84599, 4624, 385, 3443834625] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1847 : certOK3 1619 [1847, 2080, 12514, 84599, 4624, 385, 3443834625] = true := ok1619_1847C.down
private def ok1619_1861C : PLift (certOK3 1619 [1861, 2075, 12420, 82706, 4638, 386, 3469910115] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1861 : certOK3 1619 [1861, 2075, 12420, 82706, 4638, 386, 3469910115] = true := ok1619_1861C.down
private def ok1619_1867C : PLift (certOK3 1619 [1867, 2072, 12380, 81912, 4644, 387, 3481085325] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1867 : certOK3 1619 [1867, 2072, 12380, 81912, 4644, 387, 3481085325] = true := ok1619_1867C.down
private def ok1619_1871C : PLift (certOK3 1619 [1871, 2070, 12354, 81388, 4648, 387, 3488535465] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1871 : certOK3 1619 [1871, 2070, 12354, 81388, 4648, 387, 3488535465] = true := ok1619_1871C.down
private def ok1619_1873C : PLift (certOK3 1619 [1873, 2070, 12341, 81128, 4650, 387, 3492260535] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1873 : certOK3 1619 [1873, 2070, 12341, 81128, 4650, 387, 3492260535] = true := ok1619_1873C.down
private def ok1619_1877C : PLift (certOK3 1619 [1877, 2068, 12314, 80611, 4654, 388, 3499710675, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1877 : certOK3 1619 [1877, 2068, 12314, 80611, 4654, 388, 3499710675, 4650] = true := ok1619_1877C.down
private def ok1619_1879C : PLift (certOK3 1619 [1879, 2067, 12301, 80354, 4656, 388, 3503435745, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1879 : certOK3 1619 [1879, 2067, 12301, 80354, 4656, 388, 3503435745, 4650] = true := ok1619_1879C.down
private def ok1619_1889C : PLift (certOK3 1619 [1889, 2063, 12236, 79086, 4666, 389, 3522061095] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1889 : certOK3 1619 [1889, 2063, 12236, 79086, 4666, 389, 3522061095] = true := ok1619_1889C.down
private def ok1619_1901C : PLift (certOK3 1619 [1901, 2058, 12159, 77599, 4678, 390, 3544411515] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1901 : certOK3 1619 [1901, 2058, 12159, 77599, 4678, 390, 3544411515] = true := ok1619_1901C.down
private def ok1619_1907C : PLift (certOK3 1619 [1907, 2056, 12121, 76870, 4684, 390, 3555586725] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1907 : certOK3 1619 [1907, 2056, 12121, 76870, 4684, 390, 3555586725] = true := ok1619_1907C.down
private def ok1619_1913C : PLift (certOK3 1619 [1913, 2054, 12083, 76150, 4690, 391, 3566761935] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1913 : certOK3 1619 [1913, 2054, 12083, 76150, 4690, 391, 3566761935] = true := ok1619_1913C.down
private def ok1619_1931C : PLift (certOK3 1619 [1931, 2047, 11970, 74042, 4708, 392, 3600287565] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1931 : certOK3 1619 [1931, 2047, 11970, 74042, 4708, 392, 3600287565] = true := ok1619_1931C.down
private def ok1619_1933C : PLift (certOK3 1619 [1933, 2046, 11958, 73813, 4710, 392, 3604012635] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1933 : certOK3 1619 [1933, 2046, 11958, 73813, 4710, 392, 3604012635] = true := ok1619_1933C.down
private def ok1619_1949C : PLift (certOK3 1619 [1949, 2040, 11860, 72012, 4726, 394, 3633813195] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1949 : certOK3 1619 [1949, 2040, 11860, 72012, 4726, 394, 3633813195] = true := ok1619_1949C.down
private def ok1619_1951C : PLift (certOK3 1619 [1951, 2039, 11847, 71791, 4728, 394, 3637538265] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1951 : certOK3 1619 [1951, 2039, 11847, 71791, 4728, 394, 3637538265] = true := ok1619_1951C.down
private def ok1619_1973C : PLift (certOK3 1619 [1973, 2032, 11715, 69418, 4750, 396, 3678514035] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1973 : certOK3 1619 [1973, 2032, 11715, 69418, 4750, 396, 3678514035] = true := ok1619_1973C.down
private def ok1619_1979C : PLift (certOK3 1619 [1979, 2029, 11680, 68789, 4756, 396, 3689689245] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1979 : certOK3 1619 [1979, 2029, 11680, 68789, 4756, 396, 3689689245] = true := ok1619_1979C.down
private def ok1619_1987C : PLift (certOK3 1619 [1987, 2027, 11633, 67963, 4764, 397, 3704589525] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1987 : certOK3 1619 [1987, 2027, 11633, 67963, 4764, 397, 3704589525] = true := ok1619_1987C.down
private def ok1619_1993C : PLift (certOK3 1619 [1993, 2025, 11598, 67351, 4770, 397, 3715764735] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1993 : certOK3 1619 [1993, 2025, 11598, 67351, 4770, 397, 3715764735] = true := ok1619_1993C.down
private def ok1619_1997C : PLift (certOK3 1619 [1997, 2023, 11575, 66948, 4774, 398, 3723214875] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1997 : certOK3 1619 [1997, 2023, 11575, 66948, 4774, 398, 3723214875] = true := ok1619_1997C.down
private def ok1619_1999C : PLift (certOK3 1619 [1999, 2023, 11563, 66747, 4776, 398, 3726939945] = true) := ⟨by decide +kernel⟩
private lemma ok1619_1999 : certOK3 1619 [1999, 2023, 11563, 66747, 4776, 398, 3726939945] = true := ok1619_1999C.down
private def ok1619_2003C : PLift (certOK3 1619 [2003, 2021, 11540, 66349, 6012, 501, 3734390085] = true) := ⟨by decide +kernel⟩
private lemma ok1619_2003 : certOK3 1619 [2003, 2021, 11540, 66349, 6012, 501, 3734390085] = true := ok1619_2003C.down
private def ok1619_2011C : PLift (certOK3 1619 [2011, 2018, 11494, 65561, 6015, 501, 3749290365] = true) := ⟨by decide +kernel⟩
private lemma ok1619_2011 : certOK3 1619 [2011, 2018, 11494, 65561, 6015, 501, 3749290365] = true := ok1619_2011C.down

private def window1619C : PLift (windowOK4 1619 1621 2015 [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011] = true) := ⟨by decide +kernel⟩

private lemma chain1619 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1619,1,false)] (1619 + 2) 4 (10^21) := by
  refine linkG4 window1619C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1619_1621, boxG3 ok1619_1627, boxG3 ok1619_1637, boxG3 ok1619_1657, boxG3 ok1619_1663, boxG3 ok1619_1667, boxG3 ok1619_1669, boxG3 ok1619_1693, boxG3 ok1619_1697, boxG3 ok1619_1699, boxG3 ok1619_1709, boxG3 ok1619_1721, boxG3 ok1619_1723, boxG3 ok1619_1733, boxG3 ok1619_1741, boxG3 ok1619_1747, boxG3 ok1619_1753, boxG3 ok1619_1759, boxG3 ok1619_1777, boxG3 ok1619_1783, boxG3 ok1619_1787, boxG3 ok1619_1789, boxG3 ok1619_1801, boxG3 ok1619_1811, boxG3 ok1619_1823, boxG3 ok1619_1831, boxG3 ok1619_1847, boxG3 ok1619_1861, boxG3 ok1619_1867, boxG3 ok1619_1871, boxG3 ok1619_1873, boxG3 ok1619_1877, boxG3 ok1619_1879, boxG3 ok1619_1889, boxG3 ok1619_1901, boxG3 ok1619_1907, boxG3 ok1619_1913, boxG3 ok1619_1931, boxG3 ok1619_1933, boxG3 ok1619_1949, boxG3 ok1619_1951, boxG3 ok1619_1973, boxG3 ok1619_1979, boxG3 ok1619_1987, boxG3 ok1619_1993, boxG3 ok1619_1997, boxG3 ok1619_1999, boxG3 ok1619_2003, boxG3 ok1619_2011]

private def ok1621_1627C : PLift (certOK3 1621 [1627, 2191, 14196, 123559, 4406, 367, 3037820379] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1627 : certOK3 1621 [1627, 2191, 14196, 123559, 4406, 367, 3037820379] = true := ok1621_1627C.down
private def ok1621_1637C : PLift (certOK3 1621 [1637, 2185, 14110, 121311, 4416, 368, 3056468709] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1637 : certOK3 1621 [1637, 2185, 14110, 121311, 4416, 368, 3056468709] = true := ok1621_1637C.down
private def ok1621_1657C : PLift (certOK3 1621 [1657, 2173, 13940, 116976, 4436, 370, 3093765369] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1657 : certOK3 1621 [1657, 2173, 13940, 116976, 4436, 370, 3093765369] = true := ok1621_1657C.down
private def ok1621_1663C : PLift (certOK3 1621 [1663, 2169, 13889, 115716, 4442, 370, 3104954367, 4434] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1663 : certOK3 1621 [1663, 2169, 13889, 115716, 4442, 370, 3104954367, 4434] = true := ok1621_1663C.down
private def ok1621_1667C : PLift (certOK3 1621 [1667, 2167, 13856, 114886, 4446, 370, 3112413699] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1667 : certOK3 1621 [1667, 2167, 13856, 114886, 4446, 370, 3112413699] = true := ok1621_1667C.down
private def ok1621_1669C : PLift (certOK3 1621 [1669, 2166, 13839, 114474, 4448, 371, 3116143365] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1669 : certOK3 1621 [1669, 2166, 13839, 114474, 4448, 371, 3116143365] = true := ok1621_1669C.down
private def ok1621_1693C : PLift (certOK3 1621 [1693, 2153, 13643, 109680, 4472, 373, 3160899357] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1693 : certOK3 1621 [1693, 2153, 13643, 109680, 4472, 373, 3160899357] = true := ok1621_1693C.down
private def ok1621_1697C : PLift (certOK3 1621 [1697, 2151, 13611, 108907, 4476, 373, 3168358689, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1697 : certOK3 1621 [1697, 2151, 13611, 108907, 4476, 373, 3168358689, 4470] = true := ok1621_1697C.down
private def ok1621_1699C : PLift (certOK3 1621 [1699, 2150, 13595, 108524, 4478, 373, 3172088355, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1699 : certOK3 1621 [1699, 2150, 13595, 108524, 4478, 373, 3172088355, 4470] = true := ok1621_1699C.down
private def ok1621_1709C : PLift (certOK3 1621 [1709, 2144, 13516, 106632, 4488, 374, 3190736685] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1709 : certOK3 1621 [1709, 2144, 13516, 106632, 4488, 374, 3190736685] = true := ok1621_1709C.down
private def ok1621_1721C : PLift (certOK3 1621 [1721, 2138, 13421, 104420, 4500, 375, 3213114681, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1721 : certOK3 1621 [1721, 2138, 13421, 104420, 4500, 375, 3213114681, 4494] = true := ok1621_1721C.down
private def ok1621_1723C : PLift (certOK3 1621 [1723, 2137, 13406, 104057, 4502, 375, 3216844347, 4494] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1723 : certOK3 1621 [1723, 2137, 13406, 104057, 4502, 375, 3216844347, 4494] = true := ok1621_1723C.down
private def ok1621_1733C : PLift (certOK3 1621 [1733, 2132, 13329, 102268, 4512, 376, 3235492677, 4506] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1733 : certOK3 1621 [1733, 2132, 13329, 102268, 4512, 376, 3235492677, 4506] = true := ok1621_1733C.down
private def ok1621_1741C : PLift (certOK3 1621 [1741, 2128, 13267, 100866, 4520, 377, 3250411341] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1741 : certOK3 1621 [1741, 2128, 13267, 100866, 4520, 377, 3250411341] = true := ok1621_1741C.down
private def ok1621_1747C : PLift (certOK3 1621 [1747, 2125, 13222, 99832, 4526, 377, 3261600339] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1747 : certOK3 1621 [1747, 2125, 13222, 99832, 4526, 377, 3261600339] = true := ok1621_1747C.down
private def ok1621_1753C : PLift (certOK3 1621 [1753, 2122, 13177, 98811, 4532, 378, 3272789337] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1753 : certOK3 1621 [1753, 2122, 13177, 98811, 4532, 378, 3272789337] = true := ok1621_1753C.down
private def ok1621_1759C : PLift (certOK3 1621 [1759, 2119, 13132, 97805, 4538, 378, 3283978335] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1759 : certOK3 1621 [1759, 2119, 13132, 97805, 4538, 378, 3283978335] = true := ok1621_1759C.down
private def ok1621_1777C : PLift (certOK3 1621 [1777, 2111, 12999, 94866, 4556, 380, 3317545329] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1777 : certOK3 1621 [1777, 2111, 12999, 94866, 4556, 380, 3317545329] = true := ok1621_1777C.down
private def ok1621_1783C : PLift (certOK3 1621 [1783, 2108, 12955, 93912, 4562, 380, 3328734327] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1783 : certOK3 1621 [1783, 2108, 12955, 93912, 4562, 380, 3328734327] = true := ok1621_1783C.down
private def ok1621_1787C : PLift (certOK3 1621 [1787, 2106, 12926, 93284, 4566, 380, 3336193659] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1787 : certOK3 1621 [1787, 2106, 12926, 93284, 4566, 380, 3336193659] = true := ok1621_1787C.down
private def ok1621_1789C : PLift (certOK3 1621 [1789, 2105, 12912, 92972, 4568, 381, 3339923325] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1789 : certOK3 1621 [1789, 2105, 12912, 92972, 4568, 381, 3339923325] = true := ok1621_1789C.down
private def ok1621_1801C : PLift (certOK3 1621 [1801, 2099, 12826, 91128, 4580, 382, 3362301321] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1801 : certOK3 1621 [1801, 2099, 12826, 91128, 4580, 382, 3362301321] = true := ok1621_1801C.down
private def ok1621_1811C : PLift (certOK3 1621 [1811, 2095, 12755, 89628, 4590, 382, 3380949651] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1811 : certOK3 1621 [1811, 2095, 12755, 89628, 4590, 382, 3380949651] = true := ok1621_1811C.down
private def ok1621_1823C : PLift (certOK3 1621 [1823, 2090, 12671, 87872, 4602, 383, 3403327647] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1823 : certOK3 1621 [1823, 2090, 12671, 87872, 4602, 383, 3403327647] = true := ok1621_1823C.down
private def ok1621_1831C : PLift (certOK3 1621 [1831, 2086, 12616, 86726, 4610, 384, 3418246311, 4602] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1831 : certOK3 1621 [1831, 2086, 12616, 86726, 4610, 384, 3418246311, 4602] = true := ok1621_1831C.down
private def ok1621_1847C : PLift (certOK3 1621 [1847, 2079, 12506, 84494, 4626, 385, 3448083639] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1847 : certOK3 1621 [1847, 2079, 12506, 84494, 4626, 385, 3448083639] = true := ok1621_1847C.down
private def ok1621_1861C : PLift (certOK3 1621 [1861, 2073, 12412, 82604, 4640, 387, 3474191301] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1861 : certOK3 1621 [1861, 2073, 12412, 82604, 4640, 387, 3474191301] = true := ok1621_1861C.down
private def ok1621_1867C : PLift (certOK3 1621 [1867, 2071, 12373, 81811, 4646, 387, 3485380299, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1867 : certOK3 1621 [1867, 2071, 12373, 81811, 4646, 387, 3485380299, 4638] = true := ok1621_1867C.down
private def ok1621_1871C : PLift (certOK3 1621 [1871, 2069, 12346, 81288, 4650, 387, 3492839631] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1871 : certOK3 1621 [1871, 2069, 12346, 81288, 4650, 387, 3492839631] = true := ok1621_1871C.down
private def ok1621_1873C : PLift (certOK3 1621 [1873, 2068, 12333, 81028, 4652, 388, 3496569297] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1873 : certOK3 1621 [1873, 2068, 12333, 81028, 4652, 388, 3496569297] = true := ok1621_1873C.down
private def ok1621_1877C : PLift (certOK3 1621 [1877, 2067, 12307, 80511, 4656, 388, 3504028629, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1877 : certOK3 1621 [1877, 2067, 12307, 80511, 4656, 388, 3504028629, 4650] = true := ok1621_1877C.down
private def ok1621_1879C : PLift (certOK3 1621 [1879, 2066, 12294, 80255, 4658, 388, 3507758295, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1879 : certOK3 1621 [1879, 2066, 12294, 80255, 4658, 388, 3507758295, 4650] = true := ok1621_1879C.down
private def ok1621_1889C : PLift (certOK3 1621 [1889, 2062, 12229, 78988, 4668, 389, 3526406625] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1889 : certOK3 1621 [1889, 2062, 12229, 78988, 4668, 389, 3526406625] = true := ok1621_1889C.down
private def ok1621_1901C : PLift (certOK3 1621 [1901, 2057, 12151, 77504, 4680, 390, 3548784621, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1901 : certOK3 1621 [1901, 2057, 12151, 77504, 4680, 390, 3548784621, 4674] = true := ok1621_1901C.down
private def ok1621_1907C : PLift (certOK3 1621 [1907, 2055, 12113, 76775, 4686, 390, 3559973619] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1907 : certOK3 1621 [1907, 2055, 12113, 76775, 4686, 390, 3559973619] = true := ok1621_1907C.down
private def ok1621_1913C : PLift (certOK3 1621 [1913, 2053, 12075, 76056, 4692, 391, 3571162617, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1913 : certOK3 1621 [1913, 2053, 12075, 76056, 4692, 391, 3571162617, 4686] = true := ok1621_1913C.down
private def ok1621_1931C : PLift (certOK3 1621 [1931, 2046, 11963, 73951, 4710, 392, 3604729611] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1931 : certOK3 1621 [1931, 2046, 11963, 73951, 4710, 392, 3604729611] = true := ok1621_1931C.down
private def ok1621_1933C : PLift (certOK3 1621 [1933, 2045, 11950, 73722, 4712, 393, 3608459277] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1933 : certOK3 1621 [1933, 2045, 11950, 73722, 4712, 393, 3608459277] = true := ok1621_1933C.down
private def ok1621_1949C : PLift (certOK3 1621 [1949, 2039, 11852, 71923, 4728, 394, 3638296605] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1949 : certOK3 1621 [1949, 2039, 11852, 71923, 4728, 394, 3638296605] = true := ok1621_1949C.down
private def ok1621_1951C : PLift (certOK3 1621 [1951, 2038, 11840, 71702, 4730, 394, 3642026271, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1951 : certOK3 1621 [1951, 2038, 11840, 71702, 4730, 394, 3642026271, 4722] = true := ok1621_1951C.down
private def ok1621_1973C : PLift (certOK3 1621 [1973, 2031, 11708, 69333, 4752, 396, 3683052597, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1973 : certOK3 1621 [1973, 2031, 11708, 69333, 4752, 396, 3683052597, 4746] = true := ok1621_1973C.down
private def ok1621_1979C : PLift (certOK3 1621 [1979, 2028, 11673, 68704, 4758, 396, 3694241595] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1979 : certOK3 1621 [1979, 2028, 11673, 68704, 4758, 396, 3694241595] = true := ok1621_1979C.down
private def ok1621_1987C : PLift (certOK3 1621 [1987, 2026, 11626, 67879, 4766, 397, 3709160259] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1987 : certOK3 1621 [1987, 2026, 11626, 67879, 4766, 397, 3709160259] = true := ok1621_1987C.down
private def ok1621_1993C : PLift (certOK3 1621 [1993, 2024, 11591, 67268, 4772, 398, 3720349257] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1993 : certOK3 1621 [1993, 2024, 11591, 67268, 4772, 398, 3720349257] = true := ok1621_1993C.down
private def ok1621_1997C : PLift (certOK3 1621 [1997, 2022, 11568, 66865, 4776, 398, 3727808589] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1997 : certOK3 1621 [1997, 2022, 11568, 66865, 4776, 398, 3727808589] = true := ok1621_1997C.down
private def ok1621_1999C : PLift (certOK3 1621 [1999, 2022, 11556, 66665, 4778, 398, 3731538255] = true) := ⟨by decide +kernel⟩
private lemma ok1621_1999 : certOK3 1621 [1999, 2022, 11556, 66665, 4778, 398, 3731538255] = true := ok1621_1999C.down
private def ok1621_2003C : PLift (certOK3 1621 [2003, 2020, 11533, 66267, 4782, 398, 3738997587] = true) := ⟨by decide +kernel⟩
private lemma ok1621_2003 : certOK3 1621 [2003, 2020, 11533, 66267, 4782, 398, 3738997587] = true := ok1621_2003C.down
private def ok1621_2011C : PLift (certOK3 1621 [2011, 2017, 11487, 65480, 6021, 502, 3753916251, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1621_2011 : certOK3 1621 [2011, 2017, 11487, 65480, 6021, 502, 3753916251, 4782] = true := ok1621_2011C.down

private def window1621C : PLift (windowOK4 1621 1623 2014 [1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011] = true) := ⟨by decide +kernel⟩

private lemma chain1621 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1621,1,false)] (1621 + 2) 4 (10^21) := by
  refine linkG4 window1621C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1621_1627, boxG3 ok1621_1637, boxG3 ok1621_1657, boxG3 ok1621_1663, boxG3 ok1621_1667, boxG3 ok1621_1669, boxG3 ok1621_1693, boxG3 ok1621_1697, boxG3 ok1621_1699, boxG3 ok1621_1709, boxG3 ok1621_1721, boxG3 ok1621_1723, boxG3 ok1621_1733, boxG3 ok1621_1741, boxG3 ok1621_1747, boxG3 ok1621_1753, boxG3 ok1621_1759, boxG3 ok1621_1777, boxG3 ok1621_1783, boxG3 ok1621_1787, boxG3 ok1621_1789, boxG3 ok1621_1801, boxG3 ok1621_1811, boxG3 ok1621_1823, boxG3 ok1621_1831, boxG3 ok1621_1847, boxG3 ok1621_1861, boxG3 ok1621_1867, boxG3 ok1621_1871, boxG3 ok1621_1873, boxG3 ok1621_1877, boxG3 ok1621_1879, boxG3 ok1621_1889, boxG3 ok1621_1901, boxG3 ok1621_1907, boxG3 ok1621_1913, boxG3 ok1621_1931, boxG3 ok1621_1933, boxG3 ok1621_1949, boxG3 ok1621_1951, boxG3 ok1621_1973, boxG3 ok1621_1979, boxG3 ok1621_1987, boxG3 ok1621_1993, boxG3 ok1621_1997, boxG3 ok1621_1999, boxG3 ok1621_2003, boxG3 ok1621_2011]

private def ok1627_1637C : PLift (certOK3 1627 [1637, 2181, 14084, 120864, 4422, 368, 3067768011] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1637 : certOK3 1627 [1637, 2181, 14084, 120864, 4422, 368, 3067768011] = true := ok1627_1637C.down
private def ok1627_1657C : PLift (certOK3 1627 [1657, 2169, 13914, 116545, 4442, 370, 3105202551] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1657 : certOK3 1627 [1657, 2169, 13914, 116545, 4442, 370, 3105202551] = true := ok1627_1657C.down
private def ok1627_1663C : PLift (certOK3 1627 [1663, 2166, 13864, 115290, 4448, 371, 3116432913] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1663 : certOK3 1627 [1663, 2166, 13864, 115290, 4448, 371, 3116432913] = true := ok1627_1663C.down
private def ok1627_1667C : PLift (certOK3 1627 [1667, 2164, 13830, 114463, 4452, 371, 3123919821] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1667 : certOK3 1627 [1667, 2164, 13830, 114463, 4452, 371, 3123919821] = true := ok1627_1667C.down
private def ok1627_1669C : PLift (certOK3 1627 [1669, 2163, 13814, 114052, 4454, 371, 3127663275] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1669 : certOK3 1627 [1669, 2163, 13814, 114052, 4454, 371, 3127663275] = true := ok1627_1669C.down
private def ok1627_1693C : PLift (certOK3 1627 [1693, 2149, 13618, 109276, 4478, 373, 3172584723] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1693 : certOK3 1627 [1693, 2149, 13618, 109276, 4478, 373, 3172584723] = true := ok1627_1693C.down
private def ok1627_1697C : PLift (certOK3 1627 [1697, 2147, 13586, 108506, 4482, 373, 3180071631] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1697 : certOK3 1627 [1697, 2147, 13586, 108506, 4482, 373, 3180071631] = true := ok1627_1697C.down
private def ok1627_1699C : PLift (certOK3 1627 [1699, 2146, 13570, 108124, 4484, 374, 3183815085] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1699 : certOK3 1627 [1699, 2146, 13570, 108124, 4484, 374, 3183815085] = true := ok1627_1699C.down
private def ok1627_1709C : PLift (certOK3 1627 [1709, 2141, 13491, 106239, 4494, 374, 3202532355] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1709 : certOK3 1627 [1709, 2141, 13491, 106239, 4494, 374, 3202532355] = true := ok1627_1709C.down
private def ok1627_1721C : PLift (certOK3 1627 [1721, 2135, 13397, 104034, 4506, 375, 3224993079] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1721 : certOK3 1627 [1721, 2135, 13397, 104034, 4506, 375, 3224993079] = true := ok1627_1721C.down
private def ok1627_1723C : PLift (certOK3 1627 [1723, 2134, 13381, 103673, 4508, 376, 3228736533] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1723 : certOK3 1627 [1723, 2134, 13381, 103673, 4508, 376, 3228736533] = true := ok1627_1723C.down
private def ok1627_1733C : PLift (certOK3 1627 [1733, 2129, 13304, 101891, 4518, 376, 3247453803] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1733 : certOK3 1627 [1733, 2129, 13304, 101891, 4518, 376, 3247453803] = true := ok1627_1733C.down
private def ok1627_1741C : PLift (certOK3 1627 [1741, 2125, 13243, 100494, 4526, 377, 3262427619] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1741 : certOK3 1627 [1741, 2125, 13243, 100494, 4526, 377, 3262427619] = true := ok1627_1741C.down
private def ok1627_1747C : PLift (certOK3 1627 [1747, 2122, 13197, 99464, 4532, 378, 3273657981] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1747 : certOK3 1627 [1747, 2122, 13197, 99464, 4532, 378, 3273657981] = true := ok1627_1747C.down
private def ok1627_1753C : PLift (certOK3 1627 [1753, 2119, 13152, 98447, 4538, 378, 3284888343] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1753 : certOK3 1627 [1753, 2119, 13152, 98447, 4538, 378, 3284888343] = true := ok1627_1753C.down
private def ok1627_1759C : PLift (certOK3 1627 [1759, 2116, 13107, 97444, 4544, 379, 3296118705] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1759 : certOK3 1627 [1759, 2116, 13107, 97444, 4544, 379, 3296118705] = true := ok1627_1759C.down
private def ok1627_1777C : PLift (certOK3 1627 [1777, 2107, 12975, 94516, 4562, 380, 3329809791] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1777 : certOK3 1627 [1777, 2107, 12975, 94516, 4562, 380, 3329809791] = true := ok1627_1777C.down
private def ok1627_1783C : PLift (certOK3 1627 [1783, 2104, 12931, 93566, 4568, 381, 3341040153] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1783 : certOK3 1627 [1783, 2104, 12931, 93566, 4568, 381, 3341040153] = true := ok1627_1783C.down
private def ok1627_1787C : PLift (certOK3 1627 [1787, 2102, 12902, 92940, 4572, 381, 3348527061] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1787 : certOK3 1627 [1787, 2102, 12902, 92940, 4572, 381, 3348527061] = true := ok1627_1787C.down
private def ok1627_1789C : PLift (certOK3 1627 [1789, 2102, 12888, 92629, 4574, 381, 3352270515] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1789 : certOK3 1627 [1789, 2102, 12888, 92629, 4574, 381, 3352270515] = true := ok1627_1789C.down
private def ok1627_1801C : PLift (certOK3 1627 [1801, 2096, 12802, 90792, 4586, 382, 3374731239] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1801 : certOK3 1627 [1801, 2096, 12802, 90792, 4586, 382, 3374731239] = true := ok1627_1801C.down
private def ok1627_1811C : PLift (certOK3 1627 [1811, 2092, 12731, 89298, 4596, 383, 3393448509] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1811 : certOK3 1627 [1811, 2092, 12731, 89298, 4596, 383, 3393448509] = true := ok1627_1811C.down
private def ok1627_1823C : PLift (certOK3 1627 [1823, 2086, 12648, 87548, 4608, 384, 3415909233] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1823 : certOK3 1627 [1823, 2086, 12648, 87548, 4608, 384, 3415909233] = true := ok1627_1823C.down
private def ok1627_1831C : PLift (certOK3 1627 [1831, 2083, 12592, 86406, 4616, 385, 3430883049] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1831 : certOK3 1627 [1831, 2083, 12592, 86406, 4616, 385, 3430883049] = true := ok1627_1831C.down
private def ok1627_1847C : PLift (certOK3 1627 [1847, 2076, 12483, 84183, 4632, 386, 3460830681] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1847 : certOK3 1627 [1847, 2076, 12483, 84183, 4632, 386, 3460830681] = true := ok1627_1847C.down
private def ok1627_1861C : PLift (certOK3 1627 [1861, 2070, 12389, 82299, 4646, 387, 3487034859] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1861 : certOK3 1627 [1861, 2070, 12389, 82299, 4646, 387, 3487034859] = true := ok1627_1861C.down
private def ok1627_1867C : PLift (certOK3 1627 [1867, 2068, 12350, 81509, 4652, 388, 3498265221] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1867 : certOK3 1627 [1867, 2068, 12350, 81509, 4652, 388, 3498265221] = true := ok1627_1867C.down
private def ok1627_1871C : PLift (certOK3 1627 [1871, 2066, 12323, 80988, 4656, 388, 3505752129] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1871 : certOK3 1627 [1871, 2066, 12323, 80988, 4656, 388, 3505752129] = true := ok1627_1871C.down
private def ok1627_1873C : PLift (certOK3 1627 [1873, 2065, 12310, 80729, 4658, 388, 3509495583] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1873 : certOK3 1627 [1873, 2065, 12310, 80729, 4658, 388, 3509495583] = true := ok1627_1873C.down
private def ok1627_1877C : PLift (certOK3 1627 [1877, 2064, 12284, 80215, 4662, 388, 3516982491] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1877 : certOK3 1627 [1877, 2064, 12284, 80215, 4662, 388, 3516982491] = true := ok1627_1877C.down
private def ok1627_1879C : PLift (certOK3 1627 [1879, 2063, 12271, 79959, 4664, 389, 3520725945] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1879 : certOK3 1627 [1879, 2063, 12271, 79959, 4664, 389, 3520725945] = true := ok1627_1879C.down
private def ok1627_1889C : PLift (certOK3 1627 [1889, 2059, 12206, 78697, 4674, 389, 3539443215] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1889 : certOK3 1627 [1889, 2059, 12206, 78697, 4674, 389, 3539443215] = true := ok1627_1889C.down
private def ok1627_1901C : PLift (certOK3 1627 [1901, 2054, 12129, 77218, 4686, 390, 3561903939] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1901 : certOK3 1627 [1901, 2054, 12129, 77218, 4686, 390, 3561903939] = true := ok1627_1901C.down
private def ok1627_1907C : PLift (certOK3 1627 [1907, 2052, 12091, 76492, 4692, 391, 3573134301, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1907 : certOK3 1627 [1907, 2052, 12091, 76492, 4692, 391, 3573134301, 4686] = true := ok1627_1907C.down
private def ok1627_1913C : PLift (certOK3 1627 [1913, 2049, 12053, 75775, 4698, 391, 3584364663] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1913 : certOK3 1627 [1913, 2049, 12053, 75775, 4698, 391, 3584364663] = true := ok1627_1913C.down
private def ok1627_1931C : PLift (certOK3 1627 [1931, 2043, 11941, 73678, 4716, 393, 3618055749] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1931 : certOK3 1627 [1931, 2043, 11941, 73678, 4716, 393, 3618055749] = true := ok1627_1931C.down
private def ok1627_1933C : PLift (certOK3 1627 [1933, 2042, 11928, 73450, 4718, 393, 3621799203] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1933 : certOK3 1627 [1933, 2042, 11928, 73450, 4718, 393, 3621799203] = true := ok1627_1933C.down
private def ok1627_1949C : PLift (certOK3 1627 [1949, 2036, 11830, 71658, 4734, 394, 3651746835] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1949 : certOK3 1627 [1949, 2036, 11830, 71658, 4734, 394, 3651746835] = true := ok1627_1949C.down
private def ok1627_1951C : PLift (certOK3 1627 [1951, 2035, 11818, 71438, 4736, 395, 3655490289] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1951 : certOK3 1627 [1951, 2035, 11818, 71438, 4736, 395, 3655490289] = true := ok1627_1951C.down
private def ok1627_1973C : PLift (certOK3 1627 [1973, 2027, 11687, 69077, 4758, 396, 3696668283] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1973 : certOK3 1627 [1973, 2027, 11687, 69077, 4758, 396, 3696668283] = true := ok1627_1973C.down
private def ok1627_1979C : PLift (certOK3 1627 [1979, 2025, 11651, 68451, 4764, 397, 3707898645] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1979 : certOK3 1627 [1979, 2025, 11651, 68451, 4764, 397, 3707898645] = true := ok1627_1979C.down
private def ok1627_1987C : PLift (certOK3 1627 [1987, 2023, 11604, 67629, 4772, 398, 3722872461] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1987 : certOK3 1627 [1987, 2023, 11604, 67629, 4772, 398, 3722872461] = true := ok1627_1987C.down
private def ok1627_1993C : PLift (certOK3 1627 [1993, 2020, 11569, 67020, 4778, 398, 3734102823] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1993 : certOK3 1627 [1993, 2020, 11569, 67020, 4778, 398, 3734102823] = true := ok1627_1993C.down
private def ok1627_1997C : PLift (certOK3 1627 [1997, 2019, 11546, 66619, 4782, 398, 3741589731] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1997 : certOK3 1627 [1997, 2019, 11546, 66619, 4782, 398, 3741589731] = true := ok1627_1997C.down
private def ok1627_1999C : PLift (certOK3 1627 [1999, 2018, 11535, 66419, 4784, 399, 3745333185] = true) := ⟨by decide +kernel⟩
private lemma ok1627_1999 : certOK3 1627 [1999, 2018, 11535, 66419, 4784, 399, 3745333185] = true := ok1627_1999C.down
private def ok1627_2003C : PLift (certOK3 1627 [2003, 2017, 11512, 66022, 4788, 399, 3752820093] = true) := ⟨by decide +kernel⟩
private lemma ok1627_2003 : certOK3 1627 [2003, 2017, 11512, 66022, 4788, 399, 3752820093] = true := ok1627_2003C.down
private def ok1627_2011C : PLift (certOK3 1627 [2011, 2014, 11466, 65238, 6036, 503, 3767793909] = true) := ⟨by decide +kernel⟩
private lemma ok1627_2011 : certOK3 1627 [2011, 2014, 11466, 65238, 6036, 503, 3767793909] = true := ok1627_2011C.down

private def window1627C : PLift (windowOK4 1627 1629 2012 [1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011] = true) := ⟨by decide +kernel⟩

private lemma chain1627 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1627,1,false)] (1627 + 2) 4 (10^21) := by
  refine linkG4 window1627C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1627_1637, boxG3 ok1627_1657, boxG3 ok1627_1663, boxG3 ok1627_1667, boxG3 ok1627_1669, boxG3 ok1627_1693, boxG3 ok1627_1697, boxG3 ok1627_1699, boxG3 ok1627_1709, boxG3 ok1627_1721, boxG3 ok1627_1723, boxG3 ok1627_1733, boxG3 ok1627_1741, boxG3 ok1627_1747, boxG3 ok1627_1753, boxG3 ok1627_1759, boxG3 ok1627_1777, boxG3 ok1627_1783, boxG3 ok1627_1787, boxG3 ok1627_1789, boxG3 ok1627_1801, boxG3 ok1627_1811, boxG3 ok1627_1823, boxG3 ok1627_1831, boxG3 ok1627_1847, boxG3 ok1627_1861, boxG3 ok1627_1867, boxG3 ok1627_1871, boxG3 ok1627_1873, boxG3 ok1627_1877, boxG3 ok1627_1879, boxG3 ok1627_1889, boxG3 ok1627_1901, boxG3 ok1627_1907, boxG3 ok1627_1913, boxG3 ok1627_1931, boxG3 ok1627_1933, boxG3 ok1627_1949, boxG3 ok1627_1951, boxG3 ok1627_1973, boxG3 ok1627_1979, boxG3 ok1627_1987, boxG3 ok1627_1993, boxG3 ok1627_1997, boxG3 ok1627_1999, boxG3 ok1627_2003, boxG3 ok1627_2011]

private def ok1637_1657C : PLift (certOK3 1637 [1657, 2163, 13871, 115833, 4452, 371, 3124264521] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1657 : certOK3 1637 [1657, 2163, 13871, 115833, 4452, 371, 3124264521] = true := ok1637_1657C.down
private def ok1637_1663C : PLift (certOK3 1637 [1663, 2160, 13821, 114585, 4458, 371, 3135563823] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1663 : certOK3 1637 [1663, 2160, 13821, 114585, 4458, 371, 3135563823] = true := ok1637_1663C.down
private def ok1637_1667C : PLift (certOK3 1637 [1667, 2158, 13788, 113763, 4462, 372, 3143096691] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1667 : certOK3 1637 [1667, 2158, 13788, 113763, 4462, 372, 3143096691] = true := ok1637_1667C.down
private def ok1637_1669C : PLift (certOK3 1637 [1669, 2157, 13772, 113355, 4464, 372, 3146863125] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1669 : certOK3 1637 [1669, 2157, 13772, 113355, 4464, 372, 3146863125] = true := ok1637_1669C.down
private def ok1637_1693C : PLift (certOK3 1637 [1693, 2144, 13576, 108608, 4488, 374, 3192060333] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1693 : certOK3 1637 [1693, 2144, 13576, 108608, 4488, 374, 3192060333] = true := ok1637_1693C.down
private def ok1637_1697C : PLift (certOK3 1637 [1697, 2141, 13545, 107843, 4492, 374, 3199593201] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1697 : certOK3 1637 [1697, 2141, 13545, 107843, 4492, 374, 3199593201] = true := ok1637_1697C.down
private def ok1637_1699C : PLift (certOK3 1637 [1699, 2140, 13529, 107463, 4494, 374, 3203359635] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1699 : certOK3 1637 [1699, 2140, 13529, 107463, 4494, 374, 3203359635] = true := ok1637_1699C.down
private def ok1637_1709C : PLift (certOK3 1637 [1709, 2135, 13449, 105590, 4504, 375, 3222191805] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1709 : certOK3 1637 [1709, 2135, 13449, 105590, 4504, 375, 3222191805] = true := ok1637_1709C.down
private def ok1637_1721C : PLift (certOK3 1637 [1721, 2129, 13356, 103399, 4516, 376, 3244790409] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1721 : certOK3 1637 [1721, 2129, 13356, 103399, 4516, 376, 3244790409] = true := ok1637_1721C.down
private def ok1637_1723C : PLift (certOK3 1637 [1723, 2128, 13340, 103040, 4518, 376, 3248556843] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1723 : certOK3 1637 [1723, 2128, 13340, 103040, 4518, 376, 3248556843] = true := ok1637_1723C.down
private def ok1637_1733C : PLift (certOK3 1637 [1733, 2123, 13263, 101268, 4528, 377, 3267389013] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1733 : certOK3 1637 [1733, 2123, 13263, 101268, 4528, 377, 3267389013] = true := ok1637_1733C.down
private def ok1637_1741C : PLift (certOK3 1637 [1741, 2119, 13202, 99880, 4536, 378, 3282454749] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1741 : certOK3 1637 [1741, 2119, 13202, 99880, 4536, 378, 3282454749] = true := ok1637_1741C.down
private def ok1637_1747C : PLift (certOK3 1637 [1747, 2116, 13157, 98856, 4542, 378, 3293754051] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1747 : certOK3 1637 [1747, 2116, 13157, 98856, 4542, 378, 3293754051] = true := ok1637_1747C.down
private def ok1637_1753C : PLift (certOK3 1637 [1753, 2113, 13112, 97845, 4548, 379, 3305053353] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1753 : certOK3 1637 [1753, 2113, 13112, 97845, 4548, 379, 3305053353] = true := ok1637_1753C.down
private def ok1637_1759C : PLift (certOK3 1637 [1759, 2110, 13067, 96849, 4554, 379, 3316352655] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1759 : certOK3 1637 [1759, 2110, 13067, 96849, 4554, 379, 3316352655] = true := ok1637_1759C.down
private def ok1637_1777C : PLift (certOK3 1637 [1777, 2102, 12935, 93939, 4572, 381, 3350250561] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1777 : certOK3 1637 [1777, 2102, 12935, 93939, 4572, 381, 3350250561] = true := ok1637_1777C.down
private def ok1637_1783C : PLift (certOK3 1637 [1783, 2099, 12892, 92995, 4578, 381, 3361549863] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1783 : certOK3 1637 [1783, 2099, 12892, 92995, 4578, 381, 3361549863] = true := ok1637_1783C.down
private def ok1637_1787C : PLift (certOK3 1637 [1787, 2097, 12863, 92372, 4582, 382, 3369082731, 4578] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1787 : certOK3 1637 [1787, 2097, 12863, 92372, 4582, 382, 3369082731, 4578] = true := ok1637_1787C.down
private def ok1637_1789C : PLift (certOK3 1637 [1789, 2096, 12848, 92063, 4584, 382, 3372849165] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1789 : certOK3 1637 [1789, 2096, 12848, 92063, 4584, 382, 3372849165] = true := ok1637_1789C.down
private def ok1637_1801C : PLift (certOK3 1637 [1801, 2091, 12763, 90237, 4596, 383, 3395447769] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1801 : certOK3 1637 [1801, 2091, 12763, 90237, 4596, 383, 3395447769] = true := ok1637_1801C.down
private def ok1637_1811C : PLift (certOK3 1637 [1811, 2086, 12692, 88752, 4606, 384, 3414279939] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1811 : certOK3 1637 [1811, 2086, 12692, 88752, 4606, 384, 3414279939] = true := ok1637_1811C.down
private def ok1637_1823C : PLift (certOK3 1637 [1823, 2081, 12609, 87013, 4618, 385, 3436878543] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1823 : certOK3 1637 [1823, 2081, 12609, 87013, 4618, 385, 3436878543] = true := ok1637_1823C.down
private def ok1637_1831C : PLift (certOK3 1637 [1831, 2077, 12554, 85879, 4626, 385, 3451944279] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1831 : certOK3 1637 [1831, 2077, 12554, 85879, 4626, 385, 3451944279] = true := ok1637_1831C.down
private def ok1637_1847C : PLift (certOK3 1637 [1847, 2071, 12445, 83668, 4642, 387, 3482075751] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1847 : certOK3 1637 [1847, 2071, 12445, 83668, 4642, 387, 3482075751] = true := ok1637_1847C.down
private def ok1637_1861C : PLift (certOK3 1637 [1861, 2065, 12352, 81796, 4656, 388, 3508440789] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1861 : certOK3 1637 [1861, 2065, 12352, 81796, 4656, 388, 3508440789] = true := ok1637_1861C.down
private def ok1637_1867C : PLift (certOK3 1637 [1867, 2062, 12312, 81011, 4662, 388, 3519740091] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1867 : certOK3 1637 [1867, 2062, 12312, 81011, 4662, 388, 3519740091] = true := ok1637_1867C.down
private def ok1637_1871C : PLift (certOK3 1637 [1871, 2061, 12286, 80493, 4666, 389, 3527272959] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1871 : certOK3 1637 [1871, 2061, 12286, 80493, 4666, 389, 3527272959] = true := ok1637_1871C.down
private def ok1637_1873C : PLift (certOK3 1637 [1873, 2060, 12272, 80236, 4668, 389, 3531039393] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1873 : certOK3 1637 [1873, 2060, 12272, 80236, 4668, 389, 3531039393] = true := ok1637_1873C.down
private def ok1637_1877C : PLift (certOK3 1637 [1877, 2058, 12246, 79725, 4672, 389, 3538572261] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1877 : certOK3 1637 [1877, 2058, 12246, 79725, 4672, 389, 3538572261] = true := ok1637_1877C.down
private def ok1637_1879C : PLift (certOK3 1637 [1879, 2057, 12233, 79471, 4674, 389, 3542338695] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1879 : certOK3 1637 [1879, 2057, 12233, 79471, 4674, 389, 3542338695] = true := ok1637_1879C.down
private def ok1637_1889C : PLift (certOK3 1637 [1889, 2054, 12169, 78216, 4684, 390, 3561170865] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1889 : certOK3 1637 [1889, 2054, 12169, 78216, 4684, 390, 3561170865] = true := ok1637_1889C.down
private def ok1637_1901C : PLift (certOK3 1637 [1901, 2049, 12092, 76746, 4696, 391, 3583769469] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1901 : certOK3 1637 [1901, 2049, 12092, 76746, 4696, 391, 3583769469] = true := ok1637_1901C.down
private def ok1637_1907C : PLift (certOK3 1637 [1907, 2047, 12054, 76025, 4702, 392, 3595068771] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1907 : certOK3 1637 [1907, 2047, 12054, 76025, 4702, 392, 3595068771] = true := ok1637_1907C.down
private def ok1637_1913C : PLift (certOK3 1637 [1913, 2044, 12016, 75312, 4708, 392, 3606368073] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1913 : certOK3 1637 [1913, 2044, 12016, 75312, 4708, 392, 3606368073] = true := ok1637_1913C.down
private def ok1637_1931C : PLift (certOK3 1637 [1931, 2037, 11904, 73228, 4726, 394, 3640265979] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1931 : certOK3 1637 [1931, 2037, 11904, 73228, 4726, 394, 3640265979] = true := ok1637_1931C.down
private def ok1637_1933C : PLift (certOK3 1637 [1933, 2037, 11892, 73001, 4728, 394, 3644032413] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1933 : certOK3 1637 [1933, 2037, 11892, 73001, 4728, 394, 3644032413] = true := ok1637_1933C.down
private def ok1637_1949C : PLift (certOK3 1637 [1949, 2031, 11794, 71220, 4744, 395, 3674163885] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1949 : certOK3 1637 [1949, 2031, 11794, 71220, 4744, 395, 3674163885] = true := ok1637_1949C.down
private def ok1637_1951C : PLift (certOK3 1637 [1951, 2030, 11782, 71001, 4746, 395, 3677930319] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1951 : certOK3 1637 [1951, 2030, 11782, 71001, 4746, 395, 3677930319] = true := ok1637_1951C.down
private def ok1637_1973C : PLift (certOK3 1637 [1973, 2022, 11651, 68655, 4768, 397, 3719361093] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1973 : certOK3 1637 [1973, 2022, 11651, 68655, 4768, 397, 3719361093] = true := ok1637_1973C.down
private def ok1637_1979C : PLift (certOK3 1637 [1979, 2020, 11616, 68033, 4774, 398, 3730660395] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1979 : certOK3 1637 [1979, 2020, 11616, 68033, 4774, 398, 3730660395] = true := ok1637_1979C.down
private def ok1637_1987C : PLift (certOK3 1637 [1987, 2017, 11569, 67215, 4782, 398, 3745726131] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1987 : certOK3 1637 [1987, 2017, 11569, 67215, 4782, 398, 3745726131] = true := ok1637_1987C.down
private def ok1637_1993C : PLift (certOK3 1637 [1993, 2015, 11534, 66611, 4788, 399, 3757025433] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1993 : certOK3 1637 [1993, 2015, 11534, 66611, 4788, 399, 3757025433] = true := ok1637_1993C.down
private def ok1637_1997C : PLift (certOK3 1637 [1997, 2014, 11511, 66212, 4792, 399, 3764558301] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1997 : certOK3 1637 [1997, 2014, 11511, 66212, 4792, 399, 3764558301] = true := ok1637_1997C.down
private def ok1637_1999C : PLift (certOK3 1637 [1999, 2013, 11499, 66013, 4794, 399, 3768324735] = true) := ⟨by decide +kernel⟩
private lemma ok1637_1999 : certOK3 1637 [1999, 2013, 11499, 66013, 4794, 399, 3768324735] = true := ok1637_1999C.down
private def ok1637_2003C : PLift (certOK3 1637 [2003, 2012, 11476, 65619, 4798, 400, 3775857603] = true) := ⟨by decide +kernel⟩
private lemma ok1637_2003 : certOK3 1637 [2003, 2012, 11476, 65619, 4798, 400, 3775857603] = true := ok1637_2003C.down

private def window1637C : PLift (windowOK4 1637 1639 2008 [1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003] = true) := ⟨by decide +kernel⟩

private lemma chain1637 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1637,1,false)] (1637 + 2) 4 (10^21) := by
  refine linkG4 window1637C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1637_1657, boxG3 ok1637_1663, boxG3 ok1637_1667, boxG3 ok1637_1669, boxG3 ok1637_1693, boxG3 ok1637_1697, boxG3 ok1637_1699, boxG3 ok1637_1709, boxG3 ok1637_1721, boxG3 ok1637_1723, boxG3 ok1637_1733, boxG3 ok1637_1741, boxG3 ok1637_1747, boxG3 ok1637_1753, boxG3 ok1637_1759, boxG3 ok1637_1777, boxG3 ok1637_1783, boxG3 ok1637_1787, boxG3 ok1637_1789, boxG3 ok1637_1801, boxG3 ok1637_1811, boxG3 ok1637_1823, boxG3 ok1637_1831, boxG3 ok1637_1847, boxG3 ok1637_1861, boxG3 ok1637_1867, boxG3 ok1637_1871, boxG3 ok1637_1873, boxG3 ok1637_1877, boxG3 ok1637_1879, boxG3 ok1637_1889, boxG3 ok1637_1901, boxG3 ok1637_1907, boxG3 ok1637_1913, boxG3 ok1637_1931, boxG3 ok1637_1933, boxG3 ok1637_1949, boxG3 ok1637_1951, boxG3 ok1637_1973, boxG3 ok1637_1979, boxG3 ok1637_1987, boxG3 ok1637_1993, boxG3 ok1637_1997, boxG3 ok1637_1999, boxG3 ok1637_2003]

private def eq1657_1663_0C : PLift ([1667].all (fun x =>
    eqXPQ (2304 * (1657 + 1) * (1663 + 1) * (x + 1)) (2 * (1155 * 1657 * 1663) * x) 13738 2814 x) = true) := ⟨by decide +kernel⟩
private lemma eq1657_1663 : ∀ xs ∈ [[1667]], xs.all (fun x =>
    eqXPQ (2304 * (1657 + 1) * (1663 + 1) * (x + 1)) (2 * (1155 * 1657 * 1663) * x) 13738 2814 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1657_1663_0C.down]
private def ok1657_1663C : PLift (certOK3E 1657 2814 [[1667]] [1663, 2149, 13738, 113202, 4478, 373, 3173825643, 2814, 4470] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1663 : certOK3E 1657 2814 [[1667]] [1663, 2149, 13738, 113202, 4478, 373, 3173825643, 2814, 4470] = true := ok1657_1663C.down
private def ok1657_1667C : PLift (certOK3 1657 [1667, 2146, 13705, 112390, 4482, 373, 3181450431, 2814] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1667 : certOK3 1657 [1667, 2146, 13705, 112390, 4482, 373, 3181450431, 2814] = true := ok1657_1667C.down
private def ok1657_1669C : PLift (certOK3 1657 [1669, 2145, 13688, 111987, 4484, 374, 3185262825] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1669 : certOK3 1657 [1669, 2145, 13688, 111987, 4484, 374, 3185262825] = true := ok1657_1669C.down
private def ok1657_1693C : PLift (certOK3 1657 [1693, 2132, 13494, 107297, 4508, 376, 3231011553] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1693 : certOK3 1657 [1693, 2132, 13494, 107297, 4508, 376, 3231011553] = true := ok1657_1693C.down
private def ok1657_1697C : PLift (certOK3 1657 [1697, 2130, 13463, 106541, 4512, 376, 3238636341, 4506] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1697 : certOK3 1657 [1697, 2130, 13463, 106541, 4512, 376, 3238636341, 4506] = true := ok1657_1697C.down
private def ok1657_1699C : PLift (certOK3 1657 [1699, 2129, 13447, 106166, 4514, 376, 3242448735] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1699 : certOK3 1657 [1699, 2129, 13447, 106166, 4514, 376, 3242448735] = true := ok1657_1699C.down
private def ok1657_1709C : PLift (certOK3 1657 [1709, 2124, 13368, 104315, 4524, 377, 3261510705] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1709 : certOK3 1657 [1709, 2124, 13368, 104315, 4524, 377, 3261510705] = true := ok1657_1709C.down
private def ok1657_1721C : PLift (certOK3 1657 [1721, 2118, 13275, 102151, 4536, 378, 3284385069] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1721 : certOK3 1657 [1721, 2118, 13275, 102151, 4536, 378, 3284385069] = true := ok1657_1721C.down
private def ok1657_1723C : PLift (certOK3 1657 [1723, 2117, 13259, 101796, 4538, 378, 3288197463, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1723 : certOK3 1657 [1723, 2117, 13259, 101796, 4538, 378, 3288197463, 4530] = true := ok1657_1723C.down
private def ok1657_1733C : PLift (certOK3 1657 [1733, 2112, 13183, 100046, 4548, 379, 3307259433, 4542] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1733 : certOK3 1657 [1733, 2112, 13183, 100046, 4548, 379, 3307259433, 4542] = true := ok1657_1733C.down
private def ok1657_1741C : PLift (certOK3 1657 [1741, 2108, 13122, 98675, 4556, 380, 3322509009] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1741 : certOK3 1657 [1741, 2108, 13122, 98675, 4556, 380, 3322509009] = true := ok1657_1741C.down
private def ok1657_1747C : PLift (certOK3 1657 [1747, 2105, 13077, 97663, 4562, 380, 3333946191] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1747 : certOK3 1657 [1747, 2105, 13077, 97663, 4562, 380, 3333946191] = true := ok1657_1747C.down
private def ok1657_1753C : PLift (certOK3 1657 [1753, 2102, 13033, 96664, 4568, 381, 3345383373] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1753 : certOK3 1657 [1753, 2102, 13033, 96664, 4568, 381, 3345383373] = true := ok1657_1753C.down
private def ok1657_1759C : PLift (certOK3 1657 [1759, 2099, 12988, 95680, 4574, 381, 3356820555] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1759 : certOK3 1657 [1759, 2099, 12988, 95680, 4574, 381, 3356820555] = true := ok1657_1759C.down
private def ok1657_1777C : PLift (certOK3 1657 [1777, 2091, 12857, 92805, 4592, 383, 3391132101] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1777 : certOK3 1657 [1777, 2091, 12857, 92805, 4592, 383, 3391132101] = true := ok1657_1777C.down
private def ok1657_1783C : PLift (certOK3 1657 [1783, 2088, 12814, 91872, 4598, 383, 3402569283] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1783 : certOK3 1657 [1783, 2088, 12814, 91872, 4598, 383, 3402569283] = true := ok1657_1783C.down
private def ok1657_1787C : PLift (certOK3 1657 [1787, 2086, 12785, 91257, 4602, 383, 3410194071] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1787 : certOK3 1657 [1787, 2086, 12785, 91257, 4602, 383, 3410194071] = true := ok1657_1787C.down
private def ok1657_1789C : PLift (certOK3 1657 [1789, 2085, 12771, 90952, 4604, 384, 3414006465] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1789 : certOK3 1657 [1789, 2085, 12771, 90952, 4604, 384, 3414006465] = true := ok1657_1789C.down
private def ok1657_1801C : PLift (certOK3 1657 [1801, 2080, 12686, 89148, 4616, 385, 3436880829] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1801 : certOK3 1657 [1801, 2080, 12686, 89148, 4616, 385, 3436880829] = true := ok1657_1801C.down
private def ok1657_1811C : PLift (certOK3 1657 [1811, 2075, 12616, 87681, 4626, 385, 3455942799] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1811 : certOK3 1657 [1811, 2075, 12616, 87681, 4626, 385, 3455942799] = true := ok1657_1811C.down
private def ok1657_1823C : PLift (certOK3 1657 [1823, 2070, 12533, 85963, 4638, 386, 3478817163] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1823 : certOK3 1657 [1823, 2070, 12533, 85963, 4638, 386, 3478817163] = true := ok1657_1823C.down
private def ok1657_1831C : PLift (certOK3 1657 [1831, 2067, 12478, 84842, 4646, 387, 3494066739, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1831 : certOK3 1657 [1831, 2067, 12478, 84842, 4646, 387, 3494066739, 4638] = true := ok1657_1831C.down
private def ok1657_1847C : PLift (certOK3 1657 [1847, 2060, 12370, 82659, 4662, 388, 3524565891] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1847 : certOK3 1657 [1847, 2060, 12370, 82659, 4662, 388, 3524565891] = true := ok1657_1847C.down
private def ok1657_1861C : PLift (certOK3 1657 [1861, 2054, 12277, 80809, 4676, 390, 3551252649] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1861 : certOK3 1657 [1861, 2054, 12277, 80809, 4676, 390, 3551252649] = true := ok1657_1861C.down
private def ok1657_1867C : PLift (certOK3 1657 [1867, 2052, 12237, 80033, 4682, 390, 3562689831, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1867 : certOK3 1657 [1867, 2052, 12237, 80033, 4682, 390, 3562689831, 4674] = true := ok1657_1867C.down
private def ok1657_1871C : PLift (certOK3 1657 [1871, 2050, 12211, 79522, 4686, 390, 3570314619] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1871 : certOK3 1657 [1871, 2050, 12211, 79522, 4686, 390, 3570314619] = true := ok1657_1871C.down
private def ok1657_1873C : PLift (certOK3 1657 [1873, 2050, 12198, 79267, 4688, 391, 3574127013] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1873 : certOK3 1657 [1873, 2050, 12198, 79267, 4688, 391, 3574127013] = true := ok1657_1873C.down
private def ok1657_1877C : PLift (certOK3 1657 [1877, 2048, 12172, 78762, 4692, 391, 3581751801, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1877 : certOK3 1657 [1877, 2048, 12172, 78762, 4692, 391, 3581751801, 4686] = true := ok1657_1877C.down
private def ok1657_1879C : PLift (certOK3 1657 [1879, 2047, 12159, 78511, 4694, 391, 3585564195] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1879 : certOK3 1657 [1879, 2047, 12159, 78511, 4694, 391, 3585564195] = true := ok1657_1879C.down
private def ok1657_1889C : PLift (certOK3 1657 [1889, 2043, 12095, 77272, 4704, 392, 3604626165] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1889 : certOK3 1657 [1889, 2043, 12095, 77272, 4704, 392, 3604626165] = true := ok1657_1889C.down
private def ok1657_1901C : PLift (certOK3 1657 [1901, 2039, 12019, 75820, 4716, 393, 3627500529, 4710] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1901 : certOK3 1657 [1901, 2039, 12019, 75820, 4716, 393, 3627500529, 4710] = true := ok1657_1901C.down
private def ok1657_1907C : PLift (certOK3 1657 [1907, 2036, 11981, 75107, 4722, 393, 3638937711] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1907 : certOK3 1657 [1907, 2036, 11981, 75107, 4722, 393, 3638937711] = true := ok1657_1907C.down
private def ok1657_1913C : PLift (certOK3 1657 [1913, 2034, 11943, 74403, 4728, 394, 3650374893] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1913 : certOK3 1657 [1913, 2034, 11943, 74403, 4728, 394, 3650374893] = true := ok1657_1913C.down
private def ok1657_1931C : PLift (certOK3 1657 [1931, 2027, 11832, 72344, 4746, 395, 3684686439] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1931 : certOK3 1657 [1931, 2027, 11832, 72344, 4746, 395, 3684686439] = true := ok1657_1931C.down
private def ok1657_1933C : PLift (certOK3 1657 [1933, 2027, 11820, 72120, 4748, 396, 3688498833] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1933 : certOK3 1657 [1933, 2027, 11820, 72120, 4748, 396, 3688498833] = true := ok1657_1933C.down
private def ok1657_1949C : PLift (certOK3 1657 [1949, 2021, 11723, 70360, 4764, 397, 3718997985] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1949 : certOK3 1657 [1949, 2021, 11723, 70360, 4764, 397, 3718997985] = true := ok1657_1949C.down
private def ok1657_1951C : PLift (certOK3 1657 [1951, 2020, 11711, 70144, 4766, 397, 3722810379, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1951 : certOK3 1657 [1951, 2020, 11711, 70144, 4766, 397, 3722810379, 4758] = true := ok1657_1951C.down
private def ok1657_1973C : PLift (certOK3 1657 [1973, 2012, 11580, 67826, 4788, 399, 3764746713] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1973 : certOK3 1657 [1973, 2012, 11580, 67826, 4788, 399, 3764746713] = true := ok1657_1973C.down
private def ok1657_1979C : PLift (certOK3 1657 [1979, 2010, 11545, 67212, 4794, 399, 3776183895] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1979 : certOK3 1657 [1979, 2010, 11545, 67212, 4794, 399, 3776183895] = true := ok1657_1979C.down
private def ok1657_1987C : PLift (certOK3 1657 [1987, 2007, 11499, 66404, 4802, 400, 3791433471] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1987 : certOK3 1657 [1987, 2007, 11499, 66404, 4802, 400, 3791433471] = true := ok1657_1987C.down
private def ok1657_1993C : PLift (certOK3 1657 [1993, 2005, 11464, 65807, 4808, 401, 3802870653] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1993 : certOK3 1657 [1993, 2005, 11464, 65807, 4808, 401, 3802870653] = true := ok1657_1993C.down
private def ok1657_1997C : PLift (certOK3 1657 [1997, 2004, 11441, 65413, 4812, 401, 3810495441] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1997 : certOK3 1657 [1997, 2004, 11441, 65413, 4812, 401, 3810495441] = true := ok1657_1997C.down
private def ok1657_1999C : PLift (certOK3 1657 [1999, 2003, 11430, 65217, 4814, 401, 3814307835] = true) := ⟨by decide +kernel⟩
private lemma ok1657_1999 : certOK3 1657 [1999, 2003, 11430, 65217, 4814, 401, 3814307835] = true := ok1657_1999C.down

private def window1657C : PLift (windowOK4 1657 1659 2001 [1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999] = true) := ⟨by decide +kernel⟩

private lemma chain1657 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1657,1,false)] (1657 + 2) 4 (10^21) := by
  refine linkG4 window1657C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3E ok1657_1663 eq1657_1663, boxG3 ok1657_1667, boxG3 ok1657_1669, boxG3 ok1657_1693, boxG3 ok1657_1697, boxG3 ok1657_1699, boxG3 ok1657_1709, boxG3 ok1657_1721, boxG3 ok1657_1723, boxG3 ok1657_1733, boxG3 ok1657_1741, boxG3 ok1657_1747, boxG3 ok1657_1753, boxG3 ok1657_1759, boxG3 ok1657_1777, boxG3 ok1657_1783, boxG3 ok1657_1787, boxG3 ok1657_1789, boxG3 ok1657_1801, boxG3 ok1657_1811, boxG3 ok1657_1823, boxG3 ok1657_1831, boxG3 ok1657_1847, boxG3 ok1657_1861, boxG3 ok1657_1867, boxG3 ok1657_1871, boxG3 ok1657_1873, boxG3 ok1657_1877, boxG3 ok1657_1879, boxG3 ok1657_1889, boxG3 ok1657_1901, boxG3 ok1657_1907, boxG3 ok1657_1913, boxG3 ok1657_1931, boxG3 ok1657_1933, boxG3 ok1657_1949, boxG3 ok1657_1951, boxG3 ok1657_1973, boxG3 ok1657_1979, boxG3 ok1657_1987, boxG3 ok1657_1993, boxG3 ok1657_1997, boxG3 ok1657_1999]

private def ok1663_1667C : PLift (certOK3 1663 [1667, 2143, 13680, 111985, 4488, 374, 3192956553, 2814] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1667 : certOK3 1663 [1667, 2143, 13680, 111985, 4488, 374, 3192956553, 2814] = true := ok1663_1667C.down
private def ok1663_1669C : PLift (certOK3 1663 [1669, 2142, 13664, 111583, 4490, 374, 3196782735] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1669 : certOK3 1663 [1669, 2142, 13664, 111583, 4490, 374, 3196782735] = true := ok1663_1669C.down
private def ok1663_1693C : PLift (certOK3 1663 [1693, 2129, 13470, 106910, 4514, 376, 3242696919] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1693 : certOK3 1663 [1693, 2129, 13470, 106910, 4514, 376, 3242696919] = true := ok1663_1693C.down
private def ok1663_1697C : PLift (certOK3 1663 [1697, 2127, 13438, 106157, 4518, 376, 3250349283] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1697 : certOK3 1663 [1697, 2127, 13438, 106157, 4518, 376, 3250349283] = true := ok1663_1697C.down
private def ok1663_1699C : PLift (certOK3 1663 [1699, 2126, 13422, 105783, 4520, 377, 3254175465] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1699 : certOK3 1663 [1699, 2126, 13422, 105783, 4520, 377, 3254175465] = true := ok1663_1699C.down
private def ok1663_1709C : PLift (certOK3 1663 [1709, 2121, 13344, 103939, 4530, 377, 3273306375] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1709 : certOK3 1663 [1709, 2121, 13344, 103939, 4530, 377, 3273306375] = true := ok1663_1709C.down
private def ok1663_1721C : PLift (certOK3 1663 [1721, 2115, 13251, 101782, 4542, 378, 3296263467] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1721 : certOK3 1663 [1721, 2115, 13251, 101782, 4542, 378, 3296263467] = true := ok1663_1721C.down
private def ok1663_1723C : PLift (certOK3 1663 [1723, 2114, 13236, 101429, 4544, 379, 3300089649] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1723 : certOK3 1663 [1723, 2114, 13236, 101429, 4544, 379, 3300089649] = true := ok1663_1723C.down
private def ok1663_1733C : PLift (certOK3 1663 [1733, 2109, 13159, 99685, 4554, 379, 3319220559] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1733 : certOK3 1663 [1733, 2109, 13159, 99685, 4554, 379, 3319220559] = true := ok1663_1733C.down
private def ok1663_1741C : PLift (certOK3 1663 [1741, 2105, 13099, 98319, 4562, 380, 3334525287] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1741 : certOK3 1663 [1741, 2105, 13099, 98319, 4562, 380, 3334525287] = true := ok1663_1741C.down
private def ok1663_1747C : PLift (certOK3 1663 [1747, 2102, 13054, 97310, 4568, 381, 3346003833] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1747 : certOK3 1663 [1747, 2102, 13054, 97310, 4568, 381, 3346003833] = true := ok1663_1747C.down
private def ok1663_1753C : PLift (certOK3 1663 [1753, 2099, 13009, 96316, 4574, 381, 3357482379, 4566] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1753 : certOK3 1663 [1753, 2099, 13009, 96316, 4574, 381, 3357482379, 4566] = true := ok1663_1753C.down
private def ok1663_1759C : PLift (certOK3 1663 [1759, 2096, 12965, 95335, 4580, 382, 3368960925] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1759 : certOK3 1663 [1759, 2096, 12965, 95335, 4580, 382, 3368960925] = true := ok1663_1759C.down
private def ok1663_1777C : PLift (certOK3 1663 [1777, 2088, 12834, 92470, 4598, 383, 3403396563] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1777 : certOK3 1663 [1777, 2088, 12834, 92470, 4598, 383, 3403396563] = true := ok1663_1777C.down
private def ok1663_1783C : PLift (certOK3 1663 [1783, 2085, 12790, 91541, 4604, 384, 3414875109] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1783 : certOK3 1663 [1783, 2085, 12790, 91541, 4604, 384, 3414875109] = true := ok1663_1783C.down
private def ok1663_1787C : PLift (certOK3 1663 [1787, 2083, 12762, 90928, 4608, 384, 3422527473, 4602] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1787 : certOK3 1663 [1787, 2083, 12762, 90928, 4608, 384, 3422527473, 4602] = true := ok1663_1787C.down
private def ok1663_1789C : PLift (certOK3 1663 [1789, 2082, 12748, 90624, 4610, 384, 3426353655] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1789 : certOK3 1663 [1789, 2082, 12748, 90624, 4610, 384, 3426353655] = true := ok1663_1789C.down
private def ok1663_1801C : PLift (certOK3 1663 [1801, 2077, 12663, 88826, 4622, 385, 3449310747, 4614] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1801 : certOK3 1663 [1801, 2077, 12663, 88826, 4622, 385, 3449310747, 4614] = true := ok1663_1801C.down
private def ok1663_1811C : PLift (certOK3 1663 [1811, 2072, 12593, 87365, 4632, 386, 3468441657] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1811 : certOK3 1663 [1811, 2072, 12593, 87365, 4632, 386, 3468441657] = true := ok1663_1811C.down
private def ok1663_1823C : PLift (certOK3 1663 [1823, 2067, 12510, 85653, 4644, 387, 3491398749, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1823 : certOK3 1663 [1823, 2067, 12510, 85653, 4644, 387, 3491398749, 4638] = true := ok1663_1823C.down
private def ok1663_1831C : PLift (certOK3 1663 [1831, 2064, 12455, 84536, 4652, 388, 3506703477] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1831 : certOK3 1663 [1831, 2064, 12455, 84536, 4652, 388, 3506703477] = true := ok1663_1831C.down
private def ok1663_1847C : PLift (certOK3 1663 [1847, 2057, 12347, 82360, 4668, 389, 3537312933] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1847 : certOK3 1663 [1847, 2057, 12347, 82360, 4668, 389, 3537312933] = true := ok1663_1847C.down
private def ok1663_1861C : PLift (certOK3 1663 [1861, 2051, 12255, 80518, 4682, 390, 3564096207] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1861 : certOK3 1663 [1861, 2051, 12255, 80518, 4682, 390, 3564096207] = true := ok1663_1861C.down
private def ok1663_1867C : PLift (certOK3 1663 [1867, 2049, 12215, 79745, 4688, 391, 3575574753] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1867 : certOK3 1663 [1867, 2049, 12215, 79745, 4688, 391, 3575574753] = true := ok1663_1867C.down
private def ok1663_1871C : PLift (certOK3 1663 [1871, 2047, 12189, 79235, 4692, 391, 3583227117, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1871 : certOK3 1663 [1871, 2047, 12189, 79235, 4692, 391, 3583227117, 4686] = true := ok1663_1871C.down
private def ok1663_1873C : PLift (certOK3 1663 [1873, 2046, 12176, 78981, 4694, 391, 3587053299, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1873 : certOK3 1663 [1873, 2046, 12176, 78981, 4694, 391, 3587053299, 4686] = true := ok1663_1873C.down
private def ok1663_1877C : PLift (certOK3 1663 [1877, 2045, 12150, 78478, 4698, 391, 3594705663] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1877 : certOK3 1663 [1877, 2045, 12150, 78478, 4698, 391, 3594705663] = true := ok1663_1877C.down
private def ok1663_1879C : PLift (certOK3 1663 [1879, 2044, 12137, 78228, 4700, 392, 3598531845] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1879 : certOK3 1663 [1879, 2044, 12137, 78228, 4700, 392, 3598531845] = true := ok1663_1879C.down
private def ok1663_1889C : PLift (certOK3 1663 [1889, 2040, 12073, 76994, 4710, 392, 3617662755] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1889 : certOK3 1663 [1889, 2040, 12073, 76994, 4710, 392, 3617662755] = true := ok1663_1889C.down
private def ok1663_1901C : PLift (certOK3 1663 [1901, 2036, 11997, 75546, 4722, 393, 3640619847] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1901 : certOK3 1663 [1901, 2036, 11997, 75546, 4722, 393, 3640619847] = true := ok1663_1901C.down
private def ok1663_1907C : PLift (certOK3 1663 [1907, 2033, 11959, 74836, 4728, 394, 3652098393, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1907 : certOK3 1663 [1907, 2033, 11959, 74836, 4728, 394, 3652098393, 4722] = true := ok1663_1907C.down
private def ok1663_1913C : PLift (certOK3 1663 [1913, 2031, 11922, 74135, 4734, 394, 3663576939] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1913 : certOK3 1663 [1913, 2031, 11922, 74135, 4734, 394, 3663576939] = true := ok1663_1913C.down
private def ok1663_1931C : PLift (certOK3 1663 [1931, 2024, 11811, 72083, 4752, 396, 3698012577, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1931 : certOK3 1663 [1931, 2024, 11811, 72083, 4752, 396, 3698012577, 4746] = true := ok1663_1931C.down
private def ok1663_1933C : PLift (certOK3 1663 [1933, 2024, 11798, 71860, 4754, 396, 3701838759, 4746] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1933 : certOK3 1663 [1933, 2024, 11798, 71860, 4754, 396, 3701838759, 4746] = true := ok1663_1933C.down
private def ok1663_1949C : PLift (certOK3 1663 [1949, 2018, 11702, 70106, 4770, 397, 3732448215] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1949 : certOK3 1663 [1949, 2018, 11702, 70106, 4770, 397, 3732448215] = true := ok1663_1949C.down
private def ok1663_1951C : PLift (certOK3 1663 [1951, 2017, 11690, 69891, 4772, 398, 3736274397] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1951 : certOK3 1663 [1951, 2017, 11690, 69891, 4772, 398, 3736274397] = true := ok1663_1951C.down
private def ok1663_1973C : PLift (certOK3 1663 [1973, 2009, 11559, 67582, 4794, 399, 3778362399] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1973 : certOK3 1663 [1973, 2009, 11559, 67582, 4794, 399, 3778362399] = true := ok1663_1973C.down
private def ok1663_1979C : PLift (certOK3 1663 [1979, 2007, 11524, 66969, 4800, 400, 3789840945] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1979 : certOK3 1663 [1979, 2007, 11524, 66969, 4800, 400, 3789840945] = true := ok1663_1979C.down
private def ok1663_1987C : PLift (certOK3 1663 [1987, 2005, 11478, 66165, 4808, 401, 3805145673] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1987 : certOK3 1663 [1987, 2005, 11478, 66165, 4808, 401, 3805145673] = true := ok1663_1987C.down
private def ok1663_1993C : PLift (certOK3 1663 [1993, 2002, 11443, 65569, 4814, 401, 3816624219] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1993 : certOK3 1663 [1993, 2002, 11443, 65569, 4814, 401, 3816624219] = true := ok1663_1993C.down
private def ok1663_1997C : PLift (certOK3 1663 [1997, 2001, 11421, 65177, 4818, 401, 3824276583] = true) := ⟨by decide +kernel⟩
private lemma ok1663_1997 : certOK3 1663 [1997, 2001, 11421, 65177, 4818, 401, 3824276583] = true := ok1663_1997C.down

private def window1663C : PLift (windowOK4 1663 1665 1999 [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997] = true) := ⟨by decide +kernel⟩

private lemma chain1663 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1663,1,false)] (1663 + 2) 4 (10^21) := by
  refine linkG4 window1663C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1663_1667, boxG3 ok1663_1669, boxG3 ok1663_1693, boxG3 ok1663_1697, boxG3 ok1663_1699, boxG3 ok1663_1709, boxG3 ok1663_1721, boxG3 ok1663_1723, boxG3 ok1663_1733, boxG3 ok1663_1741, boxG3 ok1663_1747, boxG3 ok1663_1753, boxG3 ok1663_1759, boxG3 ok1663_1777, boxG3 ok1663_1783, boxG3 ok1663_1787, boxG3 ok1663_1789, boxG3 ok1663_1801, boxG3 ok1663_1811, boxG3 ok1663_1823, boxG3 ok1663_1831, boxG3 ok1663_1847, boxG3 ok1663_1861, boxG3 ok1663_1867, boxG3 ok1663_1871, boxG3 ok1663_1873, boxG3 ok1663_1877, boxG3 ok1663_1879, boxG3 ok1663_1889, boxG3 ok1663_1901, boxG3 ok1663_1907, boxG3 ok1663_1913, boxG3 ok1663_1931, boxG3 ok1663_1933, boxG3 ok1663_1949, boxG3 ok1663_1951, boxG3 ok1663_1973, boxG3 ok1663_1979, boxG3 ok1663_1987, boxG3 ok1663_1993, boxG3 ok1663_1997]

private def ok1667_1669C : PLift (certOK3 1667 [1669, 2140, 13647, 111315, 6159, 513, 3204462675] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1669 : certOK3 1667 [1669, 2140, 13647, 111315, 6159, 513, 3204462675] = true := ok1667_1669C.down
private def ok1667_1693C : PLift (certOK3 1667 [1693, 2127, 13454, 106654, 4518, 376, 3250487163] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1693 : certOK3 1667 [1693, 2127, 13454, 106654, 4518, 376, 3250487163] = true := ok1667_1693C.down
private def ok1667_1697C : PLift (certOK3 1667 [1697, 2125, 13422, 105902, 4522, 377, 3258157911] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1697 : certOK3 1667 [1697, 2125, 13422, 105902, 4522, 377, 3258157911] = true := ok1667_1697C.down
private def ok1667_1699C : PLift (certOK3 1667 [1699, 2124, 13406, 105529, 4524, 377, 3261993285] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1699 : certOK3 1667 [1699, 2124, 13406, 105529, 4524, 377, 3261993285] = true := ok1667_1699C.down
private def ok1667_1709C : PLift (certOK3 1667 [1709, 2119, 13328, 103690, 4534, 378, 3281170155, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1709 : certOK3 1667 [1709, 2119, 13328, 103690, 4534, 378, 3281170155, 4530] = true := ok1667_1709C.down
private def ok1667_1721C : PLift (certOK3 1667 [1721, 2112, 13235, 101538, 4546, 379, 3304182399] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1721 : certOK3 1667 [1721, 2112, 13235, 101538, 4546, 379, 3304182399] = true := ok1667_1721C.down
private def ok1667_1723C : PLift (certOK3 1667 [1723, 2111, 13220, 101185, 4548, 379, 3308017773, 4542] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1723 : certOK3 1667 [1723, 2111, 13220, 101185, 4548, 379, 3308017773, 4542] = true := ok1667_1723C.down
private def ok1667_1733C : PLift (certOK3 1667 [1733, 2106, 13143, 99446, 4558, 380, 3327194643] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1733 : certOK3 1667 [1733, 2106, 13143, 99446, 4558, 380, 3327194643] = true := ok1667_1733C.down
private def ok1667_1741C : PLift (certOK3 1667 [1741, 2103, 13083, 98083, 4566, 380, 3342536139] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1741 : certOK3 1667 [1741, 2103, 13083, 98083, 4566, 380, 3342536139] = true := ok1667_1741C.down
private def ok1667_1747C : PLift (certOK3 1667 [1747, 2100, 13038, 97077, 4572, 381, 3354042261, 4566] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1747 : certOK3 1667 [1747, 2100, 13038, 97077, 4572, 381, 3354042261, 4566] = true := ok1667_1747C.down
private def ok1667_1753C : PLift (certOK3 1667 [1753, 2097, 12994, 96085, 4578, 381, 3365548383] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1753 : certOK3 1667 [1753, 2097, 12994, 96085, 4578, 381, 3365548383] = true := ok1667_1753C.down
private def ok1667_1759C : PLift (certOK3 1667 [1759, 2094, 12949, 95106, 4584, 382, 3377054505] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1759 : certOK3 1667 [1759, 2094, 12949, 95106, 4584, 382, 3377054505] = true := ok1667_1759C.down
private def ok1667_1777C : PLift (certOK3 1667 [1777, 2085, 12818, 92248, 4602, 383, 3411572871] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1777 : certOK3 1667 [1777, 2085, 12818, 92248, 4602, 383, 3411572871] = true := ok1667_1777C.down
private def ok1667_1783C : PLift (certOK3 1667 [1783, 2083, 12775, 91321, 4608, 384, 3423078993, 4602] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1783 : certOK3 1667 [1783, 2083, 12775, 91321, 4608, 384, 3423078993, 4602] = true := ok1667_1783C.down
private def ok1667_1787C : PLift (certOK3 1667 [1787, 2081, 12746, 90710, 4612, 384, 3430749741] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1787 : certOK3 1667 [1787, 2081, 12746, 90710, 4612, 384, 3430749741] = true := ok1667_1787C.down
private def ok1667_1789C : PLift (certOK3 1667 [1789, 2080, 12732, 90406, 4614, 384, 3434585115] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1789 : certOK3 1667 [1789, 2080, 12732, 90406, 4614, 384, 3434585115] = true := ok1667_1789C.down
private def ok1667_1801C : PLift (certOK3 1667 [1801, 2075, 12647, 88613, 4626, 385, 3457597359] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1801 : certOK3 1667 [1801, 2075, 12647, 88613, 4626, 385, 3457597359] = true := ok1667_1801C.down
private def ok1667_1811C : PLift (certOK3 1667 [1811, 2070, 12578, 87155, 4636, 386, 3476774229] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1811 : certOK3 1667 [1811, 2070, 12578, 87155, 4636, 386, 3476774229] = true := ok1667_1811C.down
private def ok1667_1823C : PLift (certOK3 1667 [1823, 2065, 12495, 85447, 4648, 387, 3499786473] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1823 : certOK3 1667 [1823, 2065, 12495, 85447, 4648, 387, 3499786473] = true := ok1667_1823C.down
private def ok1667_1831C : PLift (certOK3 1667 [1831, 2062, 12440, 84333, 4656, 388, 3515127969, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1831 : certOK3 1667 [1831, 2062, 12440, 84333, 4656, 388, 3515127969, 4650] = true := ok1667_1831C.down
private def ok1667_1847C : PLift (certOK3 1667 [1847, 2055, 12333, 82163, 4672, 389, 3545810961] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1847 : certOK3 1667 [1847, 2055, 12333, 82163, 4672, 389, 3545810961] = true := ok1667_1847C.down
private def ok1667_1861C : PLift (certOK3 1667 [1861, 2049, 12240, 80324, 4686, 390, 3572658579] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1861 : certOK3 1667 [1861, 2049, 12240, 80324, 4686, 390, 3572658579] = true := ok1667_1861C.down
private def ok1667_1867C : PLift (certOK3 1667 [1867, 2047, 12201, 79553, 4692, 391, 3584164701, 4686] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1867 : certOK3 1667 [1867, 2047, 12201, 79553, 4692, 391, 3584164701, 4686] = true := ok1667_1867C.down
private def ok1667_1871C : PLift (certOK3 1667 [1871, 2045, 12175, 79045, 4696, 391, 3591835449] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1871 : certOK3 1667 [1871, 2045, 12175, 79045, 4696, 391, 3591835449] = true := ok1667_1871C.down
private def ok1667_1873C : PLift (certOK3 1667 [1873, 2044, 12162, 78792, 4698, 391, 3595670823] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1873 : certOK3 1667 [1873, 2044, 12162, 78792, 4698, 391, 3595670823] = true := ok1667_1873C.down
private def ok1667_1877C : PLift (certOK3 1667 [1877, 2043, 12136, 78290, 4702, 392, 3603341571] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1877 : certOK3 1667 [1877, 2043, 12136, 78290, 4702, 392, 3603341571] = true := ok1667_1877C.down
private def ok1667_1879C : PLift (certOK3 1667 [1879, 2042, 12123, 78040, 4704, 392, 3607176945] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1879 : certOK3 1667 [1879, 2042, 12123, 78040, 4704, 392, 3607176945] = true := ok1667_1879C.down
private def ok1667_1889C : PLift (certOK3 1667 [1889, 2038, 12059, 76809, 4714, 393, 3626353815] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1889 : certOK3 1667 [1889, 2038, 12059, 76809, 4714, 393, 3626353815] = true := ok1667_1889C.down
private def ok1667_1901C : PLift (certOK3 1667 [1901, 2034, 11983, 75365, 4726, 394, 3649366059, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1901 : certOK3 1667 [1901, 2034, 11983, 75365, 4726, 394, 3649366059, 4722] = true := ok1667_1901C.down
private def ok1667_1907C : PLift (certOK3 1667 [1907, 2031, 11945, 74657, 4732, 394, 3660872181] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1907 : certOK3 1667 [1907, 2031, 11945, 74657, 4732, 394, 3660872181] = true := ok1667_1907C.down
private def ok1667_1913C : PLift (certOK3 1667 [1913, 2029, 11907, 73957, 4738, 395, 3672378303] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1913 : certOK3 1667 [1913, 2029, 11907, 73957, 4738, 395, 3672378303] = true := ok1667_1913C.down
private def ok1667_1931C : PLift (certOK3 1667 [1931, 2022, 11796, 71910, 4756, 396, 3706896669] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1931 : certOK3 1667 [1931, 2022, 11796, 71910, 4756, 396, 3706896669] = true := ok1667_1931C.down
private def ok1667_1933C : PLift (certOK3 1667 [1933, 2022, 11784, 71687, 4758, 396, 3710732043] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1933 : certOK3 1667 [1933, 2022, 11784, 71687, 4758, 396, 3710732043] = true := ok1667_1933C.down
private def ok1667_1949C : PLift (certOK3 1667 [1949, 2016, 11688, 69938, 4774, 398, 3741415035] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1949 : certOK3 1667 [1949, 2016, 11688, 69938, 4774, 398, 3741415035] = true := ok1667_1949C.down
private def ok1667_1951C : PLift (certOK3 1667 [1951, 2015, 11676, 69724, 4776, 398, 3745250409] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1951 : certOK3 1667 [1951, 2015, 11676, 69724, 4776, 398, 3745250409] = true := ok1667_1951C.down
private def ok1667_1973C : PLift (certOK3 1667 [1973, 2007, 11546, 67419, 4798, 400, 3787439523] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1973 : certOK3 1667 [1973, 2007, 11546, 67419, 4798, 400, 3787439523] = true := ok1667_1973C.down
private def ok1667_1979C : PLift (certOK3 1667 [1979, 2005, 11511, 66809, 4804, 400, 3798945645] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1979 : certOK3 1667 [1979, 2005, 11511, 66809, 4804, 400, 3798945645] = true := ok1667_1979C.down
private def ok1667_1987C : PLift (certOK3 1667 [1987, 2003, 11464, 66006, 4812, 401, 3814287141] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1987 : certOK3 1667 [1987, 2003, 11464, 66006, 4812, 401, 3814287141] = true := ok1667_1987C.down
private def ok1667_1993C : PLift (certOK3 1667 [1993, 2001, 11430, 65412, 4818, 401, 3825793263] = true) := ⟨by decide +kernel⟩
private lemma ok1667_1993 : certOK3 1667 [1993, 2001, 11430, 65412, 4818, 401, 3825793263] = true := ok1667_1993C.down

private def window1667C : PLift (windowOK4 1667 1669 1997 [1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993] = true) := ⟨by decide +kernel⟩

private lemma chain1667 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1667,1,false)] (1667 + 2) 4 (10^21) := by
  refine linkG4 window1667C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1667_1669, boxG3 ok1667_1693, boxG3 ok1667_1697, boxG3 ok1667_1699, boxG3 ok1667_1709, boxG3 ok1667_1721, boxG3 ok1667_1723, boxG3 ok1667_1733, boxG3 ok1667_1741, boxG3 ok1667_1747, boxG3 ok1667_1753, boxG3 ok1667_1759, boxG3 ok1667_1777, boxG3 ok1667_1783, boxG3 ok1667_1787, boxG3 ok1667_1789, boxG3 ok1667_1801, boxG3 ok1667_1811, boxG3 ok1667_1823, boxG3 ok1667_1831, boxG3 ok1667_1847, boxG3 ok1667_1861, boxG3 ok1667_1867, boxG3 ok1667_1871, boxG3 ok1667_1873, boxG3 ok1667_1877, boxG3 ok1667_1879, boxG3 ok1667_1889, boxG3 ok1667_1901, boxG3 ok1667_1907, boxG3 ok1667_1913, boxG3 ok1667_1931, boxG3 ok1667_1933, boxG3 ok1667_1949, boxG3 ok1667_1951, boxG3 ok1667_1973, boxG3 ok1667_1979, boxG3 ok1667_1987, boxG3 ok1667_1993]

private def ok1669_1693C : PLift (certOK3 1669 [1693, 2126, 13446, 106526, 4520, 377, 3254382285] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1693 : certOK3 1669 [1693, 2126, 13446, 106526, 4520, 377, 3254382285] = true := ok1669_1693C.down
private def ok1669_1697C : PLift (certOK3 1669 [1697, 2124, 13414, 105775, 4524, 377, 3262062225] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1697 : certOK3 1669 [1697, 2124, 13414, 105775, 4524, 377, 3262062225] = true := ok1669_1697C.down
private def ok1669_1699C : PLift (certOK3 1669 [1699, 2123, 13398, 105403, 4526, 377, 3265902195] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1699 : certOK3 1669 [1699, 2123, 13398, 105403, 4526, 377, 3265902195] = true := ok1669_1699C.down
private def ok1669_1709C : PLift (certOK3 1669 [1709, 2117, 13320, 103565, 4536, 378, 3285102045, 4530] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1709 : certOK3 1669 [1709, 2117, 13320, 103565, 4536, 378, 3285102045, 4530] = true := ok1669_1709C.down
private def ok1669_1721C : PLift (certOK3 1669 [1721, 2111, 13227, 101416, 4548, 379, 3308141865] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1721 : certOK3 1669 [1721, 2111, 13227, 101416, 4548, 379, 3308141865] = true := ok1669_1721C.down
private def ok1669_1723C : PLift (certOK3 1669 [1723, 2110, 13212, 101064, 4550, 379, 3311981835] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1723 : certOK3 1669 [1723, 2110, 13212, 101064, 4550, 379, 3311981835] = true := ok1669_1723C.down
private def ok1669_1733C : PLift (certOK3 1669 [1733, 2105, 13136, 99327, 4560, 380, 3331181685] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1733 : certOK3 1669 [1733, 2105, 13136, 99327, 4560, 380, 3331181685] = true := ok1669_1733C.down
private def ok1669_1741C : PLift (certOK3 1669 [1741, 2101, 13075, 97965, 4568, 381, 3346541565] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1741 : certOK3 1669 [1741, 2101, 13075, 97965, 4568, 381, 3346541565] = true := ok1669_1741C.down
private def ok1669_1747C : PLift (certOK3 1669 [1747, 2099, 13030, 96961, 4574, 381, 3358061475] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1747 : certOK3 1669 [1747, 2099, 13030, 96961, 4574, 381, 3358061475] = true := ok1669_1747C.down
private def ok1669_1753C : PLift (certOK3 1669 [1753, 2096, 12986, 95969, 4580, 382, 3369581385] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1753 : certOK3 1669 [1753, 2096, 12986, 95969, 4580, 382, 3369581385] = true := ok1669_1753C.down
private def ok1669_1759C : PLift (certOK3 1669 [1759, 2093, 12942, 94992, 4586, 382, 3381101295] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1759 : certOK3 1669 [1759, 2093, 12942, 94992, 4586, 382, 3381101295] = true := ok1669_1759C.down
private def ok1669_1777C : PLift (certOK3 1669 [1777, 2084, 12811, 92138, 4604, 384, 3415661025] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1777 : certOK3 1669 [1777, 2084, 12811, 92138, 4604, 384, 3415661025] = true := ok1669_1777C.down
private def ok1669_1783C : PLift (certOK3 1669 [1783, 2082, 12767, 91212, 4610, 384, 3427180935] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1783 : certOK3 1669 [1783, 2082, 12767, 91212, 4610, 384, 3427180935] = true := ok1669_1783C.down
private def ok1669_1787C : PLift (certOK3 1669 [1787, 2080, 12739, 90601, 4614, 384, 3434860875] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1787 : certOK3 1669 [1787, 2080, 12739, 90601, 4614, 384, 3434860875] = true := ok1669_1787C.down
private def ok1669_1789C : PLift (certOK3 1669 [1789, 2079, 12725, 90298, 4616, 385, 3438700845] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1789 : certOK3 1669 [1789, 2079, 12725, 90298, 4616, 385, 3438700845] = true := ok1669_1789C.down
private def ok1669_1801C : PLift (certOK3 1669 [1801, 2074, 12640, 88507, 4628, 386, 3461740665] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1801 : certOK3 1669 [1801, 2074, 12640, 88507, 4628, 386, 3461740665] = true := ok1669_1801C.down
private def ok1669_1811C : PLift (certOK3 1669 [1811, 2069, 12570, 87051, 4638, 386, 3480940515] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1811 : certOK3 1669 [1811, 2069, 12570, 87051, 4638, 386, 3480940515] = true := ok1669_1811C.down
private def ok1669_1823C : PLift (certOK3 1669 [1823, 2064, 12487, 85345, 4650, 387, 3503980335] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1823 : certOK3 1669 [1823, 2064, 12487, 85345, 4650, 387, 3503980335] = true := ok1669_1823C.down
private def ok1669_1831C : PLift (certOK3 1669 [1831, 2061, 12433, 84232, 4658, 388, 3519340215, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1831 : certOK3 1669 [1831, 2061, 12433, 84232, 4658, 388, 3519340215, 4650] = true := ok1669_1831C.down
private def ok1669_1847C : PLift (certOK3 1669 [1847, 2054, 12325, 82064, 4674, 389, 3550059975] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1847 : certOK3 1669 [1847, 2054, 12325, 82064, 4674, 389, 3550059975] = true := ok1669_1847C.down
private def ok1669_1861C : PLift (certOK3 1669 [1861, 2048, 12233, 80228, 4688, 391, 3576939765] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1861 : certOK3 1669 [1861, 2048, 12233, 80228, 4688, 391, 3576939765] = true := ok1669_1861C.down
private def ok1669_1867C : PLift (certOK3 1669 [1867, 2046, 12193, 79458, 4694, 391, 3588459675] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1867 : certOK3 1669 [1867, 2046, 12193, 79458, 4694, 391, 3588459675] = true := ok1669_1867C.down
private def ok1669_1871C : PLift (certOK3 1669 [1871, 2044, 12167, 78950, 4698, 391, 3596139615] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1871 : certOK3 1669 [1871, 2044, 12167, 78950, 4698, 391, 3596139615] = true := ok1669_1871C.down
private def ok1669_1873C : PLift (certOK3 1669 [1873, 2043, 12154, 78698, 4700, 392, 3599979585] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1873 : certOK3 1669 [1873, 2043, 12154, 78698, 4700, 392, 3599979585] = true := ok1669_1873C.down
private def ok1669_1877C : PLift (certOK3 1669 [1877, 2042, 12128, 78196, 4704, 392, 3607659525] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1877 : certOK3 1669 [1877, 2042, 12128, 78196, 4704, 392, 3607659525] = true := ok1669_1877C.down
private def ok1669_1879C : PLift (certOK3 1669 [1879, 2041, 12115, 77947, 4706, 392, 3611499495] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1879 : certOK3 1669 [1879, 2041, 12115, 77947, 4706, 392, 3611499495] = true := ok1669_1879C.down
private def ok1669_1889C : PLift (certOK3 1669 [1889, 2037, 12051, 76717, 4716, 393, 3630699345] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1889 : certOK3 1669 [1889, 2037, 12051, 76717, 4716, 393, 3630699345] = true := ok1669_1889C.down
private def ok1669_1901C : PLift (certOK3 1669 [1901, 2033, 11975, 75275, 4728, 394, 3653739165] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1901 : certOK3 1669 [1901, 2033, 11975, 75275, 4728, 394, 3653739165] = true := ok1669_1901C.down
private def ok1669_1907C : PLift (certOK3 1669 [1907, 2030, 11938, 74567, 4734, 394, 3665259075] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1907 : certOK3 1669 [1907, 2030, 11938, 74567, 4734, 394, 3665259075] = true := ok1669_1907C.down
private def ok1669_1913C : PLift (certOK3 1669 [1913, 2028, 11900, 73868, 4740, 395, 3676778985] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1913 : certOK3 1669 [1913, 2028, 11900, 73868, 4740, 395, 3676778985] = true := ok1669_1913C.down
private def ok1669_1931C : PLift (certOK3 1669 [1931, 2021, 11789, 71824, 4758, 396, 3711338715] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1931 : certOK3 1669 [1931, 2021, 11789, 71824, 4758, 396, 3711338715] = true := ok1669_1931C.down
private def ok1669_1933C : PLift (certOK3 1669 [1933, 2021, 11777, 71602, 4760, 397, 3715178685] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1933 : certOK3 1669 [1933, 2021, 11777, 71602, 4760, 397, 3715178685] = true := ok1669_1933C.down
private def ok1669_1949C : PLift (certOK3 1669 [1949, 2015, 11681, 69854, 4776, 398, 3745898445] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1949 : certOK3 1669 [1949, 2015, 11681, 69854, 4776, 398, 3745898445] = true := ok1669_1949C.down
private def ok1669_1951C : PLift (certOK3 1669 [1951, 2014, 11669, 69640, 4778, 398, 3749738415] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1951 : certOK3 1669 [1951, 2014, 11669, 69640, 4778, 398, 3749738415] = true := ok1669_1951C.down
private def ok1669_1973C : PLift (certOK3 1669 [1973, 2006, 11539, 67339, 4800, 400, 3791978085] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1973 : certOK3 1669 [1973, 2006, 11539, 67339, 4800, 400, 3791978085] = true := ok1669_1973C.down
private def ok1669_1979C : PLift (certOK3 1669 [1979, 2004, 11504, 66729, 4806, 400, 3803497995] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1979 : certOK3 1669 [1979, 2004, 11504, 66729, 4806, 400, 3803497995] = true := ok1669_1979C.down
private def ok1669_1987C : PLift (certOK3 1669 [1987, 2002, 11457, 65927, 4814, 401, 3818857875] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1987 : certOK3 1669 [1987, 2002, 11457, 65927, 4814, 401, 3818857875] = true := ok1669_1987C.down
private def ok1669_1993C : PLift (certOK3 1669 [1993, 2000, 11423, 65334, 4820, 402, 3830377785] = true) := ⟨by decide +kernel⟩
private lemma ok1669_1993 : certOK3 1669 [1993, 2000, 11423, 65334, 4820, 402, 3830377785] = true := ok1669_1993C.down

private def window1669C : PLift (windowOK4 1669 1671 1997 [1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993] = true) := ⟨by decide +kernel⟩

private lemma chain1669 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1669,1,false)] (1669 + 2) 4 (10^21) := by
  refine linkG4 window1669C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1669_1693, boxG3 ok1669_1697, boxG3 ok1669_1699, boxG3 ok1669_1709, boxG3 ok1669_1721, boxG3 ok1669_1723, boxG3 ok1669_1733, boxG3 ok1669_1741, boxG3 ok1669_1747, boxG3 ok1669_1753, boxG3 ok1669_1759, boxG3 ok1669_1777, boxG3 ok1669_1783, boxG3 ok1669_1787, boxG3 ok1669_1789, boxG3 ok1669_1801, boxG3 ok1669_1811, boxG3 ok1669_1823, boxG3 ok1669_1831, boxG3 ok1669_1847, boxG3 ok1669_1861, boxG3 ok1669_1867, boxG3 ok1669_1871, boxG3 ok1669_1873, boxG3 ok1669_1877, boxG3 ok1669_1879, boxG3 ok1669_1889, boxG3 ok1669_1901, boxG3 ok1669_1907, boxG3 ok1669_1913, boxG3 ok1669_1931, boxG3 ok1669_1933, boxG3 ok1669_1949, boxG3 ok1669_1951, boxG3 ok1669_1973, boxG3 ok1669_1979, boxG3 ok1669_1987, boxG3 ok1669_1993]

private def ok1693_1697C : PLift (certOK3 1693 [1697, 2111, 13319, 104276, 4548, 379, 3308913993] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1697 : certOK3 1693 [1697, 2111, 13319, 104276, 4548, 379, 3308913993] = true := ok1693_1697C.down
private def ok1693_1699C : PLift (certOK3 1693 [1699, 2110, 13303, 103908, 4550, 379, 3312809115] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1699 : certOK3 1693 [1699, 2110, 13303, 103908, 4550, 379, 3312809115] = true := ok1693_1699C.down
private def ok1693_1709C : PLift (certOK3 1693 [1709, 2105, 13225, 102097, 4560, 380, 3332284725] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1709 : certOK3 1693 [1709, 2105, 13225, 102097, 4560, 380, 3332284725] = true := ok1693_1709C.down
private def ok1693_1721C : PLift (certOK3 1693 [1721, 2099, 13133, 99979, 4572, 381, 3355655457] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1721 : certOK3 1693 [1721, 2099, 13133, 99979, 4572, 381, 3355655457] = true := ok1693_1721C.down
private def ok1693_1723C : PLift (certOK3 1693 [1723, 2098, 13118, 99631, 4574, 381, 3359550579] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1723 : certOK3 1693 [1723, 2098, 13118, 99631, 4574, 381, 3359550579] = true := ok1693_1723C.down
private def ok1693_1733C : PLift (certOK3 1693 [1733, 2093, 13042, 97919, 4584, 382, 3379026189] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1733 : certOK3 1693 [1733, 2093, 13042, 97919, 4584, 382, 3379026189] = true := ok1693_1733C.down
private def ok1693_1741C : PLift (certOK3 1693 [1741, 2089, 12982, 96577, 4592, 383, 3394606677] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1741 : certOK3 1693 [1741, 2089, 12982, 96577, 4592, 383, 3394606677] = true := ok1693_1741C.down
private def ok1693_1747C : PLift (certOK3 1693 [1747, 2086, 12938, 95586, 4598, 383, 3406292043] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1747 : certOK3 1693 [1747, 2086, 12938, 95586, 4598, 383, 3406292043] = true := ok1693_1747C.down
private def ok1693_1753C : PLift (certOK3 1693 [1753, 2083, 12893, 94609, 4604, 384, 3417977409] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1753 : certOK3 1693 [1753, 2083, 12893, 94609, 4604, 384, 3417977409] = true := ok1693_1753C.down
private def ok1693_1759C : PLift (certOK3 1693 [1759, 2080, 12849, 93645, 4610, 384, 3429662775] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1759 : certOK3 1693 [1759, 2080, 12849, 93645, 4610, 384, 3429662775] = true := ok1693_1759C.down
private def ok1693_1777C : PLift (certOK3 1693 [1777, 2072, 12719, 90831, 4628, 386, 3464718873] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1777 : certOK3 1693 [1777, 2072, 12719, 90831, 4628, 386, 3464718873] = true := ok1693_1777C.down
private def ok1693_1783C : PLift (certOK3 1693 [1783, 2069, 12677, 89919, 4634, 386, 3476404239] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1783 : certOK3 1693 [1783, 2069, 12677, 89919, 4634, 386, 3476404239] = true := ok1693_1783C.down
private def ok1693_1787C : PLift (certOK3 1693 [1787, 2068, 12648, 89317, 4638, 386, 3484194483] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1787 : certOK3 1693 [1787, 2068, 12648, 89317, 4638, 386, 3484194483] = true := ok1693_1787C.down
private def ok1693_1789C : PLift (certOK3 1693 [1789, 2067, 12634, 89018, 4640, 387, 3488089605] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1789 : certOK3 1693 [1789, 2067, 12634, 89018, 4640, 387, 3488089605] = true := ok1693_1789C.down
private def ok1693_1801C : PLift (certOK3 1693 [1801, 2062, 12550, 87252, 4652, 388, 3511460337] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1801 : certOK3 1693 [1801, 2062, 12550, 87252, 4652, 388, 3511460337] = true := ok1693_1801C.down
private def ok1693_1811C : PLift (certOK3 1693 [1811, 2057, 12481, 85816, 4662, 388, 3530935947] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1811 : certOK3 1693 [1811, 2057, 12481, 85816, 4662, 388, 3530935947] = true := ok1693_1811C.down
private def ok1693_1823C : PLift (certOK3 1693 [1823, 2052, 12399, 84135, 4674, 389, 3554306679] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1823 : certOK3 1693 [1823, 2052, 12399, 84135, 4674, 389, 3554306679] = true := ok1693_1823C.down
private def ok1693_1831C : PLift (certOK3 1693 [1831, 2049, 12344, 83038, 4682, 390, 3569887167] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1831 : certOK3 1693 [1831, 2049, 12344, 83038, 4682, 390, 3569887167] = true := ok1693_1831C.down
private def ok1693_1847C : PLift (certOK3 1693 [1847, 2042, 12238, 80901, 4698, 391, 3601048143] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1847 : certOK3 1693 [1847, 2042, 12238, 80901, 4698, 391, 3601048143] = true := ok1693_1847C.down
private def ok1693_1861C : PLift (certOK3 1693 [1861, 2036, 12146, 79091, 4712, 393, 3628313997] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1861 : certOK3 1693 [1861, 2036, 12146, 79091, 4712, 393, 3628313997] = true := ok1693_1861C.down
private def ok1693_1867C : PLift (certOK3 1693 [1867, 2034, 12107, 78331, 4718, 393, 3639999363] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1867 : certOK3 1693 [1867, 2034, 12107, 78331, 4718, 393, 3639999363] = true := ok1693_1867C.down
private def ok1693_1871C : PLift (certOK3 1693 [1871, 2032, 12081, 77831, 4722, 393, 3647789607] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1871 : certOK3 1693 [1871, 2032, 12081, 77831, 4722, 393, 3647789607] = true := ok1693_1871C.down
private def ok1693_1873C : PLift (certOK3 1693 [1873, 2032, 12068, 77582, 4724, 394, 3651684729] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1873 : certOK3 1693 [1873, 2032, 12068, 77582, 4724, 394, 3651684729] = true := ok1693_1873C.down
private def ok1693_1877C : PLift (certOK3 1693 [1877, 2030, 12042, 77088, 4728, 394, 3659474973] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1877 : certOK3 1693 [1877, 2030, 12042, 77088, 4728, 394, 3659474973] = true := ok1693_1877C.down
private def ok1693_1879C : PLift (certOK3 1693 [1879, 2029, 12029, 76842, 4730, 394, 3663370095] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1879 : certOK3 1693 [1879, 2029, 12029, 76842, 4730, 394, 3663370095] = true := ok1693_1879C.down
private def ok1693_1889C : PLift (certOK3 1693 [1889, 2025, 11966, 75629, 4740, 395, 3682845705] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1889 : certOK3 1693 [1889, 2025, 11966, 75629, 4740, 395, 3682845705] = true := ok1693_1889C.down
private def ok1693_1901C : PLift (certOK3 1693 [1901, 2021, 11890, 74208, 4752, 396, 3706216437] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1901 : certOK3 1693 [1901, 2021, 11890, 74208, 4752, 396, 3706216437] = true := ok1693_1901C.down
private def ok1693_1907C : PLift (certOK3 1693 [1907, 2019, 11853, 73510, 4758, 396, 3717901803] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1907 : certOK3 1693 [1907, 2019, 11853, 73510, 4758, 396, 3717901803] = true := ok1693_1907C.down
private def ok1693_1913C : PLift (certOK3 1693 [1913, 2016, 11816, 72821, 4764, 397, 3729587169] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1913 : certOK3 1693 [1913, 2016, 11816, 72821, 4764, 397, 3729587169] = true := ok1693_1913C.down
private def ok1693_1931C : PLift (certOK3 1693 [1931, 2010, 11706, 70806, 4782, 398, 3764643267] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1931 : certOK3 1693 [1931, 2010, 11706, 70806, 4782, 398, 3764643267] = true := ok1693_1931C.down
private def ok1693_1933C : PLift (certOK3 1693 [1933, 2009, 11693, 70587, 4784, 399, 3768538389] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1933 : certOK3 1693 [1933, 2009, 11693, 70587, 4784, 399, 3768538389] = true := ok1693_1933C.down
private def ok1693_1949C : PLift (certOK3 1693 [1949, 2003, 11598, 68864, 4800, 400, 3799699365] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1949 : certOK3 1693 [1949, 2003, 11598, 68864, 4800, 400, 3799699365] = true := ok1693_1949C.down
private def ok1693_1951C : PLift (certOK3 1693 [1951, 2003, 11586, 68653, 4802, 400, 3803594487] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1951 : certOK3 1693 [1951, 2003, 11586, 68653, 4802, 400, 3803594487] = true := ok1693_1951C.down
private def ok1693_1973C : PLift (certOK3 1693 [1973, 1995, 11457, 66384, 4824, 402, 3846440829] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1973 : certOK3 1693 [1973, 1995, 11457, 66384, 4824, 402, 3846440829] = true := ok1693_1973C.down
private def ok1693_1979C : PLift (certOK3 1693 [1979, 1993, 11422, 65783, 4830, 402, 3858126195] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1979 : certOK3 1693 [1979, 1993, 11422, 65783, 4830, 402, 3858126195] = true := ok1693_1979C.down
private def ok1693_1987C : PLift (certOK3 1693 [1987, 1990, 11376, 64992, 4838, 403, 3873706683] = true) := ⟨by decide +kernel⟩
private lemma ok1693_1987 : certOK3 1693 [1987, 1990, 11376, 64992, 4838, 403, 3873706683] = true := ok1693_1987C.down

private def window1693C : PLift (windowOK4 1693 1695 1988 [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987] = true) := ⟨by decide +kernel⟩

private lemma chain1693 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1693,1,false)] (1693 + 2) 4 (10^21) := by
  refine linkG4 window1693C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1693_1697, boxG3 ok1693_1699, boxG3 ok1693_1709, boxG3 ok1693_1721, boxG3 ok1693_1723, boxG3 ok1693_1733, boxG3 ok1693_1741, boxG3 ok1693_1747, boxG3 ok1693_1753, boxG3 ok1693_1759, boxG3 ok1693_1777, boxG3 ok1693_1783, boxG3 ok1693_1787, boxG3 ok1693_1789, boxG3 ok1693_1801, boxG3 ok1693_1811, boxG3 ok1693_1823, boxG3 ok1693_1831, boxG3 ok1693_1847, boxG3 ok1693_1861, boxG3 ok1693_1867, boxG3 ok1693_1871, boxG3 ok1693_1873, boxG3 ok1693_1877, boxG3 ok1693_1879, boxG3 ok1693_1889, boxG3 ok1693_1901, boxG3 ok1693_1907, boxG3 ok1693_1913, boxG3 ok1693_1931, boxG3 ok1693_1933, boxG3 ok1693_1949, boxG3 ok1693_1951, boxG3 ok1693_1973, boxG3 ok1693_1979, boxG3 ok1693_1987]

private def ok1697_1699C : PLift (certOK3 1697 [1699, 2108, 13287, 103664, 6249, 521, 3320626935, 2850] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1699 : certOK3 1697 [1699, 2108, 13287, 103664, 6249, 521, 3320626935, 2850] = true := ok1697_1699C.down
private def ok1697_1709C : PLift (certOK3 1697 [1709, 2103, 13210, 101857, 4564, 380, 3340148505] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1709 : certOK3 1697 [1709, 2103, 13210, 101857, 4564, 380, 3340148505] = true := ok1697_1709C.down
private def ok1697_1721C : PLift (certOK3 1697 [1721, 2097, 13118, 99743, 4576, 381, 3363574389] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1721 : certOK3 1697 [1721, 2097, 13118, 99743, 4576, 381, 3363574389] = true := ok1697_1721C.down
private def ok1697_1723C : PLift (certOK3 1697 [1723, 2096, 13102, 99397, 4578, 381, 3367478703] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1723 : certOK3 1697 [1723, 2096, 13102, 99397, 4578, 381, 3367478703] = true := ok1697_1723C.down
private def ok1697_1733C : PLift (certOK3 1697 [1733, 2091, 13027, 97688, 4588, 382, 3387000273] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1733 : certOK3 1697 [1733, 2091, 13027, 97688, 4588, 382, 3387000273] = true := ok1697_1733C.down
private def ok1697_1741C : PLift (certOK3 1697 [1741, 2087, 12967, 96349, 4596, 383, 3402617529] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1741 : certOK3 1697 [1741, 2087, 12967, 96349, 4596, 383, 3402617529] = true := ok1697_1741C.down
private def ok1697_1747C : PLift (certOK3 1697 [1747, 2084, 12922, 95361, 4602, 383, 3414330471] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1747 : certOK3 1697 [1747, 2084, 12922, 95361, 4602, 383, 3414330471] = true := ok1697_1747C.down
private def ok1697_1753C : PLift (certOK3 1697 [1753, 2081, 12878, 94386, 4608, 384, 3426043413, 4602] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1753 : certOK3 1697 [1753, 2081, 12878, 94386, 4608, 384, 3426043413, 4602] = true := ok1697_1753C.down
private def ok1697_1759C : PLift (certOK3 1697 [1759, 2078, 12834, 93425, 4614, 384, 3437756355] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1759 : certOK3 1697 [1759, 2078, 12834, 93425, 4614, 384, 3437756355] = true := ok1697_1759C.down
private def ok1697_1777C : PLift (certOK3 1697 [1777, 2070, 12704, 90617, 4632, 386, 3472895181] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1777 : certOK3 1697 [1777, 2070, 12704, 90617, 4632, 386, 3472895181] = true := ok1697_1777C.down
private def ok1697_1783C : PLift (certOK3 1697 [1783, 2068, 12662, 89707, 4638, 386, 3484608123] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1783 : certOK3 1697 [1783, 2068, 12662, 89707, 4638, 386, 3484608123] = true := ok1697_1783C.down
private def ok1697_1787C : PLift (certOK3 1697 [1787, 2066, 12633, 89106, 4642, 387, 3492416751, 4638] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1787 : certOK3 1697 [1787, 2066, 12633, 89106, 4642, 387, 3492416751, 4638] = true := ok1697_1787C.down
private def ok1697_1789C : PLift (certOK3 1697 [1789, 2065, 12619, 88808, 4644, 387, 3496321065] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1789 : certOK3 1697 [1789, 2065, 12619, 88808, 4644, 387, 3496321065] = true := ok1697_1789C.down
private def ok1697_1801C : PLift (certOK3 1697 [1801, 2060, 12535, 87047, 4656, 388, 3519746949, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1801 : certOK3 1697 [1801, 2060, 12535, 87047, 4656, 388, 3519746949, 4650] = true := ok1697_1801C.down
private def ok1697_1811C : PLift (certOK3 1697 [1811, 2055, 12466, 85614, 4666, 389, 3539268519] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1811 : certOK3 1697 [1811, 2055, 12466, 85614, 4666, 389, 3539268519] = true := ok1697_1811C.down
private def ok1697_1823C : PLift (certOK3 1697 [1823, 2050, 12384, 83936, 4678, 390, 3562694403, 4674] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1823 : certOK3 1697 [1823, 2050, 12384, 83936, 4678, 390, 3562694403, 4674] = true := ok1697_1823C.down
private def ok1697_1831C : PLift (certOK3 1697 [1831, 2047, 12330, 82842, 4686, 390, 3578311659] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1831 : certOK3 1697 [1831, 2047, 12330, 82842, 4686, 390, 3578311659] = true := ok1697_1831C.down
private def ok1697_1847C : PLift (certOK3 1697 [1847, 2040, 12223, 80710, 4702, 392, 3609546171] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1847 : certOK3 1697 [1847, 2040, 12223, 80710, 4702, 392, 3609546171] = true := ok1697_1847C.down
private def ok1697_1861C : PLift (certOK3 1697 [1861, 2034, 12131, 78904, 4716, 393, 3636876369] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1861 : certOK3 1697 [1861, 2034, 12131, 78904, 4716, 393, 3636876369] = true := ok1697_1861C.down
private def ok1697_1867C : PLift (certOK3 1697 [1867, 2032, 12092, 78147, 4722, 393, 3648589311] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1867 : certOK3 1697 [1867, 2032, 12092, 78147, 4722, 393, 3648589311] = true := ok1697_1867C.down
private def ok1697_1871C : PLift (certOK3 1697 [1871, 2031, 12066, 77647, 4726, 394, 3656397939, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1871 : certOK3 1697 [1871, 2031, 12066, 77647, 4726, 394, 3656397939, 4722] = true := ok1697_1871C.down
private def ok1697_1873C : PLift (certOK3 1697 [1873, 2030, 12054, 77399, 4728, 394, 3660302253, 4722] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1873 : certOK3 1697 [1873, 2030, 12054, 77399, 4728, 394, 3660302253, 4722] = true := ok1697_1873C.down
private def ok1697_1877C : PLift (certOK3 1697 [1877, 2028, 12028, 76906, 4732, 394, 3668110881] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1877 : certOK3 1697 [1877, 2028, 12028, 76906, 4732, 394, 3668110881] = true := ok1697_1877C.down
private def ok1697_1879C : PLift (certOK3 1697 [1879, 2027, 12015, 76661, 4734, 394, 3672015195] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1879 : certOK3 1697 [1879, 2027, 12015, 76661, 4734, 394, 3672015195] = true := ok1697_1879C.down
private def ok1697_1889C : PLift (certOK3 1697 [1889, 2024, 11952, 75451, 4744, 395, 3691536765] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1889 : certOK3 1697 [1889, 2024, 11952, 75451, 4744, 395, 3691536765] = true := ok1697_1889C.down
private def ok1697_1901C : PLift (certOK3 1697 [1901, 2019, 11876, 74033, 4756, 396, 3714962649] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1901 : certOK3 1697 [1901, 2019, 11876, 74033, 4756, 396, 3714962649] = true := ok1697_1901C.down
private def ok1697_1907C : PLift (certOK3 1697 [1907, 2017, 11839, 73337, 4762, 397, 3726675591, 4758] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1907 : certOK3 1697 [1907, 2017, 11839, 73337, 4762, 397, 3726675591, 4758] = true := ok1697_1907C.down
private def ok1697_1913C : PLift (certOK3 1697 [1913, 2015, 11802, 72650, 4768, 397, 3738388533] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1913 : certOK3 1697 [1913, 2015, 11802, 72650, 4768, 397, 3738388533] = true := ok1697_1913C.down
private def ok1697_1931C : PLift (certOK3 1697 [1931, 2008, 11692, 70639, 4786, 399, 3773527359] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1931 : certOK3 1697 [1931, 2008, 11692, 70639, 4786, 399, 3773527359] = true := ok1697_1931C.down
private def ok1697_1933C : PLift (certOK3 1697 [1933, 2007, 11680, 70420, 4788, 399, 3777431673, 4782] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1933 : certOK3 1697 [1933, 2007, 11680, 70420, 4788, 399, 3777431673, 4782] = true := ok1697_1933C.down
private def ok1697_1949C : PLift (certOK3 1697 [1949, 2002, 11584, 68702, 4804, 400, 3808666185] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1949 : certOK3 1697 [1949, 2002, 11584, 68702, 4804, 400, 3808666185] = true := ok1697_1949C.down
private def ok1697_1951C : PLift (certOK3 1697 [1951, 2001, 11572, 68491, 4806, 400, 3812570499] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1951 : certOK3 1697 [1951, 2001, 11572, 68491, 4806, 400, 3812570499] = true := ok1697_1951C.down
private def ok1697_1973C : PLift (certOK3 1697 [1973, 1993, 11443, 66228, 4828, 402, 3855517953] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1973 : certOK3 1697 [1973, 1993, 11443, 66228, 4828, 402, 3855517953] = true := ok1697_1973C.down
private def ok1697_1979C : PLift (certOK3 1697 [1979, 1991, 11408, 65628, 4834, 403, 3867230895] = true) := ⟨by decide +kernel⟩
private lemma ok1697_1979 : certOK3 1697 [1979, 1991, 11408, 65628, 4834, 403, 3867230895] = true := ok1697_1979C.down

private def window1697C : PLift (windowOK4 1697 1699 1987 [1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979] = true) := ⟨by decide +kernel⟩

private lemma chain1697 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1697,1,false)] (1697 + 2) 4 (10^21) := by
  refine linkG4 window1697C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1697_1699, boxG3 ok1697_1709, boxG3 ok1697_1721, boxG3 ok1697_1723, boxG3 ok1697_1733, boxG3 ok1697_1741, boxG3 ok1697_1747, boxG3 ok1697_1753, boxG3 ok1697_1759, boxG3 ok1697_1777, boxG3 ok1697_1783, boxG3 ok1697_1787, boxG3 ok1697_1789, boxG3 ok1697_1801, boxG3 ok1697_1811, boxG3 ok1697_1823, boxG3 ok1697_1831, boxG3 ok1697_1847, boxG3 ok1697_1861, boxG3 ok1697_1867, boxG3 ok1697_1871, boxG3 ok1697_1873, boxG3 ok1697_1877, boxG3 ok1697_1879, boxG3 ok1697_1889, boxG3 ok1697_1901, boxG3 ok1697_1907, boxG3 ok1697_1913, boxG3 ok1697_1931, boxG3 ok1697_1933, boxG3 ok1697_1949, boxG3 ok1697_1951, boxG3 ok1697_1973, boxG3 ok1697_1979]

private def ok1699_1709C : PLift (certOK3 1699 [1709, 2102, 13202, 101737, 4566, 380, 3344080395] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1709 : certOK3 1699 [1709, 2102, 13202, 101737, 4566, 380, 3344080395] = true := ok1699_1709C.down
private def ok1699_1721C : PLift (certOK3 1699 [1721, 2096, 13110, 99626, 4578, 381, 3367533855] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1721 : certOK3 1699 [1721, 2096, 13110, 99626, 4578, 381, 3367533855] = true := ok1699_1721C.down
private def ok1699_1723C : PLift (certOK3 1699 [1723, 2095, 13095, 99280, 4580, 382, 3371442765] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1723 : certOK3 1699 [1723, 2095, 13095, 99280, 4580, 382, 3371442765] = true := ok1699_1723C.down
private def ok1699_1733C : PLift (certOK3 1699 [1733, 2090, 13019, 97573, 4590, 382, 3390987315] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1733 : certOK3 1699 [1733, 2090, 13019, 97573, 4590, 382, 3390987315] = true := ok1699_1733C.down
private def ok1699_1741C : PLift (certOK3 1699 [1741, 2086, 12959, 96235, 4598, 383, 3406622955] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1741 : certOK3 1699 [1741, 2086, 12959, 96235, 4598, 383, 3406622955] = true := ok1699_1741C.down
private def ok1699_1747C : PLift (certOK3 1699 [1747, 2083, 12915, 95248, 4604, 384, 3418349685] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1747 : certOK3 1699 [1747, 2083, 12915, 95248, 4604, 384, 3418349685] = true := ok1699_1747C.down
private def ok1699_1753C : PLift (certOK3 1699 [1753, 2080, 12871, 94275, 4610, 384, 3430076415] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1753 : certOK3 1699 [1753, 2080, 12871, 94275, 4610, 384, 3430076415] = true := ok1699_1753C.down
private def ok1699_1759C : PLift (certOK3 1699 [1759, 2077, 12827, 93315, 4616, 385, 3441803145] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1759 : certOK3 1699 [1759, 2077, 12827, 93315, 4616, 385, 3441803145] = true := ok1699_1759C.down
private def ok1699_1777C : PLift (certOK3 1699 [1777, 2069, 12697, 90511, 4634, 386, 3476983335] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1777 : certOK3 1699 [1777, 2069, 12697, 90511, 4634, 386, 3476983335] = true := ok1699_1777C.down
private def ok1699_1783C : PLift (certOK3 1699 [1783, 2067, 12654, 89601, 4640, 387, 3488710065] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1783 : certOK3 1699 [1783, 2067, 12654, 89601, 4640, 387, 3488710065] = true := ok1699_1783C.down
private def ok1699_1787C : PLift (certOK3 1699 [1787, 2065, 12626, 89001, 4644, 387, 3496527885] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1787 : certOK3 1699 [1787, 2065, 12626, 89001, 4644, 387, 3496527885] = true := ok1699_1787C.down
private def ok1699_1789C : PLift (certOK3 1699 [1789, 2064, 12612, 88704, 4646, 387, 3500436795] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1789 : certOK3 1699 [1789, 2064, 12612, 88704, 4646, 387, 3500436795] = true := ok1699_1789C.down
private def ok1699_1801C : PLift (certOK3 1699 [1801, 2059, 12528, 86944, 4658, 388, 3523890255, 4650] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1801 : certOK3 1699 [1801, 2059, 12528, 86944, 4658, 388, 3523890255, 4650] = true := ok1699_1801C.down
private def ok1699_1811C : PLift (certOK3 1699 [1811, 2054, 12459, 85513, 4668, 389, 3543434805] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1811 : certOK3 1699 [1811, 2054, 12459, 85513, 4668, 389, 3543434805] = true := ok1699_1811C.down
private def ok1699_1823C : PLift (certOK3 1699 [1823, 2049, 12377, 83838, 4680, 390, 3566888265] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1823 : certOK3 1699 [1823, 2049, 12377, 83838, 4680, 390, 3566888265] = true := ok1699_1823C.down
private def ok1699_1831C : PLift (certOK3 1699 [1831, 2046, 12323, 82745, 4688, 391, 3582523905] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1831 : certOK3 1699 [1831, 2046, 12323, 82745, 4688, 391, 3582523905] = true := ok1699_1831C.down
private def ok1699_1847C : PLift (certOK3 1699 [1847, 2039, 12216, 80615, 4704, 392, 3613795185] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1847 : certOK3 1699 [1847, 2039, 12216, 80615, 4704, 392, 3613795185] = true := ok1699_1847C.down
private def ok1699_1861C : PLift (certOK3 1699 [1861, 2034, 12124, 78811, 4718, 393, 3641157555] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1861 : certOK3 1699 [1861, 2034, 12124, 78811, 4718, 393, 3641157555] = true := ok1699_1861C.down
private def ok1699_1867C : PLift (certOK3 1699 [1867, 2031, 12085, 78055, 4724, 394, 3652884285] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1867 : certOK3 1699 [1867, 2031, 12085, 78055, 4724, 394, 3652884285] = true := ok1699_1867C.down
private def ok1699_1871C : PLift (certOK3 1699 [1871, 2030, 12059, 77556, 4728, 394, 3660702105] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1871 : certOK3 1699 [1871, 2030, 12059, 77556, 4728, 394, 3660702105] = true := ok1699_1871C.down
private def ok1699_1873C : PLift (certOK3 1699 [1873, 2029, 12046, 77308, 4730, 394, 3664611015] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1873 : certOK3 1699 [1873, 2029, 12046, 77308, 4730, 394, 3664611015] = true := ok1699_1873C.down
private def ok1699_1877C : PLift (certOK3 1699 [1877, 2027, 12021, 76815, 4734, 394, 3672428835] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1877 : certOK3 1699 [1877, 2027, 12021, 76815, 4734, 394, 3672428835] = true := ok1699_1877C.down
private def ok1699_1879C : PLift (certOK3 1699 [1879, 2026, 12008, 76571, 4736, 395, 3676337745] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1879 : certOK3 1699 [1879, 2026, 12008, 76571, 4736, 395, 3676337745] = true := ok1699_1879C.down
private def ok1699_1889C : PLift (certOK3 1699 [1889, 2023, 11945, 75362, 4746, 395, 3695882295] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1889 : certOK3 1699 [1889, 2023, 11945, 75362, 4746, 395, 3695882295] = true := ok1699_1889C.down
private def ok1699_1901C : PLift (certOK3 1699 [1901, 2018, 11869, 73945, 4758, 396, 3719335755] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1901 : certOK3 1699 [1901, 2018, 11869, 73945, 4758, 396, 3719335755] = true := ok1699_1901C.down
private def ok1699_1907C : PLift (certOK3 1699 [1907, 2016, 11832, 73250, 4764, 397, 3731062485] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1907 : certOK3 1699 [1907, 2016, 11832, 73250, 4764, 397, 3731062485] = true := ok1699_1907C.down
private def ok1699_1913C : PLift (certOK3 1699 [1913, 2014, 11795, 72564, 4770, 397, 3742789215] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1913 : certOK3 1699 [1913, 2014, 11795, 72564, 4770, 397, 3742789215] = true := ok1699_1913C.down
private def ok1699_1931C : PLift (certOK3 1699 [1931, 2007, 11685, 70556, 4788, 399, 3777969405] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1931 : certOK3 1699 [1931, 2007, 11685, 70556, 4788, 399, 3777969405] = true := ok1699_1931C.down
private def ok1699_1933C : PLift (certOK3 1699 [1933, 2006, 11673, 70337, 4790, 399, 3781878315] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1933 : certOK3 1699 [1933, 2006, 11673, 70337, 4790, 399, 3781878315] = true := ok1699_1933C.down
private def ok1699_1949C : PLift (certOK3 1699 [1949, 2001, 11577, 68621, 4806, 400, 3813149595] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1949 : certOK3 1699 [1949, 2001, 11577, 68621, 4806, 400, 3813149595] = true := ok1699_1949C.down
private def ok1699_1951C : PLift (certOK3 1699 [1951, 2000, 11565, 68410, 4808, 401, 3817058505] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1951 : certOK3 1699 [1951, 2000, 11565, 68410, 4808, 401, 3817058505] = true := ok1699_1951C.down
private def ok1699_1973C : PLift (certOK3 1699 [1973, 1992, 11436, 66150, 4830, 402, 3860056515] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1973 : certOK3 1699 [1973, 1992, 11436, 66150, 4830, 402, 3860056515] = true := ok1699_1973C.down
private def ok1699_1979C : PLift (certOK3 1699 [1979, 1990, 11402, 65550, 4836, 403, 3871783245] = true) := ⟨by decide +kernel⟩
private lemma ok1699_1979 : certOK3 1699 [1979, 1990, 11402, 65550, 4836, 403, 3871783245] = true := ok1699_1979C.down

private def window1699C : PLift (windowOK4 1699 1701 1986 [1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979] = true) := ⟨by decide +kernel⟩

private lemma chain1699 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1699,1,false)] (1699 + 2) 4 (10^21) := by
  refine linkG4 window1699C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1699_1709, boxG3 ok1699_1721, boxG3 ok1699_1723, boxG3 ok1699_1733, boxG3 ok1699_1741, boxG3 ok1699_1747, boxG3 ok1699_1753, boxG3 ok1699_1759, boxG3 ok1699_1777, boxG3 ok1699_1783, boxG3 ok1699_1787, boxG3 ok1699_1789, boxG3 ok1699_1801, boxG3 ok1699_1811, boxG3 ok1699_1823, boxG3 ok1699_1831, boxG3 ok1699_1847, boxG3 ok1699_1861, boxG3 ok1699_1867, boxG3 ok1699_1871, boxG3 ok1699_1873, boxG3 ok1699_1877, boxG3 ok1699_1879, boxG3 ok1699_1889, boxG3 ok1699_1901, boxG3 ok1699_1907, boxG3 ok1699_1913, boxG3 ok1699_1931, boxG3 ok1699_1933, boxG3 ok1699_1949, boxG3 ok1699_1951, boxG3 ok1699_1973, boxG3 ok1699_1979]


private def band_okC : PLift (bandOK 1619 1709 [1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chain1619, chain1621, chain1627, chain1637, chain1657, chain1663, chain1667, chain1669, chain1693, chain1697, chain1699]

end Erdos470Band1619

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := Erdos470Band1619.bandG5 Erdos470Band1619.band_okC.down Erdos470Band1619.chains
