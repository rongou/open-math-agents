import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1153, 1163).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1153 ≤ A < 1163 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1153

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

private def eq1153_1163_0C : PLift ([2311, 2333].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_1C : PLift ([2339, 2341].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_2C : PLift ([2347, 2351].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_3C : PLift ([2357, 2371].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_4C : PLift ([2377, 2381].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_5C : PLift ([2383, 2389, 2393].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_6C : PLift ([2399, 2411, 2417].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_7C : PLift ([2423, 2437, 2441].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_8C : PLift ([2447, 2459, 2467].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_9C : PLift ([2473, 2477, 2503].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_10C : PLift ([2521, 2531, 2539].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_11C : PLift ([2543, 2549, 2551].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_12C : PLift ([2557, 2579, 2591].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_13C : PLift ([2593, 2609, 2617, 2621].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_14C : PLift ([2633, 2647, 2657, 2659].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_15C : PLift ([2663, 2671, 2677, 2683].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_16C : PLift ([2687, 2689, 2693, 2699].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_17C : PLift ([2707, 2711, 2713, 2719].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_18C : PLift ([2729, 2731, 2741, 2749, 2753].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_19C : PLift ([2767, 2777, 2789, 2791, 2797].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_20C : PLift ([2801, 2803, 2819, 2833, 2837].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_21C : PLift ([2843, 2851, 2857, 2861, 2879, 2887].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_22C : PLift ([2897, 2903, 2909, 2917, 2927, 2939, 2953].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_23C : PLift ([2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_24C : PLift ([3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_25C : PLift ([3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private def eq1153_1163_26C : PLift ([3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433].all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true) := ⟨by decide +kernel⟩
private lemma eq1153_1163 : ∀ xs ∈ [[2311, 2333], [2339, 2341], [2347, 2351], [2357, 2371], [2377, 2381], [2383, 2389, 2393], [2399, 2411, 2417], [2423, 2437, 2441], [2447, 2459, 2467], [2473, 2477, 2503], [2521, 2531, 2539], [2543, 2549, 2551], [2557, 2579, 2591], [2593, 2609, 2617, 2621], [2633, 2647, 2657, 2659], [2663, 2671, 2677, 2683], [2687, 2689, 2693, 2699], [2707, 2711, 2713, 2719], [2729, 2731, 2741, 2749, 2753], [2767, 2777, 2789, 2791, 2797], [2801, 2803, 2819, 2833, 2837], [2843, 2851, 2857, 2861, 2879, 2887], [2897, 2903, 2909, 2917, 2927, 2939, 2953], [2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019], [3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109], [3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251], [3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433]], xs.all (fun x =>
    eqXPQ (2304 * (1153 + 1) * (1163 + 1) * (x + 1)) (2 * (1155 * 1153 * 1163) * x) 23542 2310 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [eq1153_1163_0C.down, eq1153_1163_1C.down, eq1153_1163_2C.down, eq1153_1163_3C.down, eq1153_1163_4C.down, eq1153_1163_5C.down, eq1153_1163_6C.down, eq1153_1163_7C.down, eq1153_1163_8C.down, eq1153_1163_9C.down, eq1153_1163_10C.down, eq1153_1163_11C.down, eq1153_1163_12C.down, eq1153_1163_13C.down, eq1153_1163_14C.down, eq1153_1163_15C.down, eq1153_1163_16C.down, eq1153_1163_17C.down, eq1153_1163_18C.down, eq1153_1163_19C.down, eq1153_1163_20C.down, eq1153_1163_21C.down, eq1153_1163_22C.down, eq1153_1163_23C.down, eq1153_1163_24C.down, eq1153_1163_25C.down, eq1153_1163_26C.down]
private def ok1153_1163C : PLift (certOK3E 1153 2310 [[2311, 2333], [2339, 2341], [2347, 2351], [2357, 2371], [2377, 2381], [2383, 2389, 2393], [2399, 2411, 2417], [2423, 2437, 2441], [2447, 2459, 2467], [2473, 2477, 2503], [2521, 2531, 2539], [2543, 2549, 2551], [2557, 2579, 2591], [2593, 2609, 2617, 2621], [2633, 2647, 2657, 2659], [2663, 2671, 2677, 2683], [2687, 2689, 2693, 2699], [2707, 2711, 2713, 2719], [2729, 2731, 2741, 2749, 2753], [2767, 2777, 2789, 2791, 2797], [2801, 2803, 2819, 2833, 2837], [2843, 2851, 2857, 2861, 2879, 2887], [2897, 2903, 2909, 2917, 2927, 2939, 2953], [2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019], [3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109], [3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251], [3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433]] [1163, 3436, 23542, 474911, 2311, 193, 1546077279, 2310] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1163 : certOK3E 1153 2310 [[2311, 2333], [2339, 2341], [2347, 2351], [2357, 2371], [2377, 2381], [2383, 2389, 2393], [2399, 2411, 2417], [2423, 2437, 2441], [2447, 2459, 2467], [2473, 2477, 2503], [2521, 2531, 2539], [2543, 2549, 2551], [2557, 2579, 2591], [2593, 2609, 2617, 2621], [2633, 2647, 2657, 2659], [2663, 2671, 2677, 2683], [2687, 2689, 2693, 2699], [2707, 2711, 2713, 2719], [2729, 2731, 2741, 2749, 2753], [2767, 2777, 2789, 2791, 2797], [2801, 2803, 2819, 2833, 2837], [2843, 2851, 2857, 2861, 2879, 2887], [2897, 2903, 2909, 2917, 2927, 2939, 2953], [2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019], [3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109], [3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251], [3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433]] [1163, 3436, 23542, 474911, 2311, 193, 1546077279, 2310] = true := ok1153_1163C.down
private def ok1153_1171C : PLift (certOK3 1153 [1171, 3413, 23382, 465261, 1153, 96, 1556694087] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1171 : certOK3 1153 [1171, 3413, 23382, 465261, 1153, 96, 1556694087] = true := ok1153_1171C.down
private def ok1153_1181C : PLift (certOK3 1153 [1181, 3385, 23184, 453562, 1153, 96, 1569965097] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1181 : certOK3 1153 [1181, 3385, 23184, 453562, 1153, 96, 1569965097] = true := ok1153_1181C.down
private def ok1153_1187C : PLift (certOK3 1153 [1187, 3369, 23067, 446730, 1153, 96, 1577927703] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1187 : certOK3 1153 [1187, 3369, 23067, 446730, 1153, 96, 1577927703] = true := ok1153_1187C.down
private def ok1153_1193C : PLift (certOK3 1153 [1193, 3353, 22951, 440034, 1153, 96, 1585890309] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1193 : certOK3 1153 [1193, 3353, 22951, 440034, 1153, 96, 1585890309] = true := ok1153_1193C.down
private def ok1153_1201C : PLift (certOK3 1153 [1201, 3332, 22798, 431314, 1153, 96, 1596507117] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1201 : certOK3 1153 [1201, 3332, 22798, 431314, 1153, 96, 1596507117] = true := ok1153_1201C.down
private def ok1153_1213C : PLift (certOK3 1153 [1213, 3302, 22573, 418660, 1153, 96, 1612432329] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1213 : certOK3 1153 [1213, 3302, 22573, 418660, 1153, 96, 1612432329] = true := ok1153_1213C.down
private def ok1153_1217C : PLift (certOK3 1153 [1217, 3292, 22499, 414552, 1153, 96, 1617740733] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1217 : certOK3 1153 [1217, 3292, 22499, 414552, 1153, 96, 1617740733] = true := ok1153_1217C.down
private def ok1153_1223C : PLift (certOK3 1153 [1223, 3277, 22388, 408491, 1153, 96, 1625703339] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1223 : certOK3 1153 [1223, 3277, 22388, 408491, 1153, 96, 1625703339] = true := ok1153_1223C.down
private def ok1153_1229C : PLift (certOK3 1153 [1229, 3263, 22279, 402547, 1153, 96, 1633665945] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1229 : certOK3 1153 [1229, 3263, 22279, 402547, 1153, 96, 1633665945] = true := ok1153_1229C.down
private def ok1153_1231C : PLift (certOK3 1153 [1231, 3258, 22243, 400591, 1153, 96, 1636320147] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1231 : certOK3 1153 [1231, 3258, 22243, 400591, 1153, 96, 1636320147] = true := ok1153_1231C.down
private def ok1153_1237C : PLift (certOK3 1153 [1237, 3244, 22135, 394799, 1153, 96, 1644282753] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1237 : certOK3 1153 [1237, 3244, 22135, 394799, 1153, 96, 1644282753] = true := ok1153_1237C.down
private def ok1153_1249C : PLift (certOK3 1153 [1249, 3217, 21923, 383547, 1153, 96, 1660207965] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1249 : certOK3 1153 [1249, 3217, 21923, 383547, 1153, 96, 1660207965] = true := ok1153_1249C.down
private def ok1153_1259C : PLift (certOK3 1153 [1259, 3196, 21749, 374494, 1153, 96, 1673478975] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1259 : certOK3 1153 [1259, 3196, 21749, 374494, 1153, 96, 1673478975] = true := ok1153_1259C.down
private def ok1153_1277C : PLift (certOK3 1153 [1277, 3158, 21442, 358904, 1153, 96, 1697366793] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1277 : certOK3 1153 [1277, 3158, 21442, 358904, 1153, 96, 1697366793] = true := ok1153_1277C.down
private def ok1153_1279C : PLift (certOK3 1153 [1279, 3154, 21409, 357226, 1153, 96, 1700020995] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1279 : certOK3 1153 [1279, 3154, 21409, 357226, 1153, 96, 1700020995] = true := ok1153_1279C.down
private def ok1153_1283C : PLift (certOK3 1153 [1283, 3146, 21342, 353900, 1153, 96, 1705329399] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1283 : certOK3 1153 [1283, 3146, 21342, 353900, 1153, 96, 1705329399] = true := ok1153_1283C.down
private def ok1153_1289C : PLift (certOK3 1153 [1289, 3134, 21243, 348989, 1153, 96, 1713292005] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1289 : certOK3 1153 [1289, 3134, 21243, 348989, 1153, 96, 1713292005] = true := ok1153_1289C.down
private def ok1153_1291C : PLift (certOK3 1153 [1291, 3130, 21210, 347372, 1153, 96, 1715946207] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1291 : certOK3 1153 [1291, 3130, 21210, 347372, 1153, 96, 1715946207] = true := ok1153_1291C.down
private def ok1153_1297C : PLift (certOK3 1153 [1297, 3118, 21112, 342581, 1153, 96, 1723908813] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1297 : certOK3 1153 [1297, 3118, 21112, 342581, 1153, 96, 1723908813] = true := ok1153_1297C.down
private def ok1153_1301C : PLift (certOK3 1153 [1301, 3110, 21047, 339435, 1153, 96, 1729217217] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1301 : certOK3 1153 [1301, 3110, 21047, 339435, 1153, 96, 1729217217] = true := ok1153_1301C.down
private def ok1153_1303C : PLift (certOK3 1153 [1303, 3107, 21015, 337877, 1153, 96, 1731871419] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1303 : certOK3 1153 [1303, 3107, 21015, 337877, 1153, 96, 1731871419] = true := ok1153_1303C.down
private def ok1153_1307C : PLift (certOK3 1153 [1307, 3099, 20951, 334789, 1153, 96, 1737179823] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1307 : certOK3 1153 [1307, 3099, 20951, 334789, 1153, 96, 1737179823] = true := ok1153_1307C.down
private def ok1153_1319C : PLift (certOK3 1153 [1319, 3077, 20760, 325748, 1153, 96, 1753105035] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1319 : certOK3 1153 [1319, 3077, 20760, 325748, 1153, 96, 1753105035] = true := ok1153_1319C.down
private def ok1153_1321C : PLift (certOK3 1153 [1321, 3073, 20729, 324273, 1153, 96, 1755759237] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1321 : certOK3 1153 [1321, 3073, 20729, 324273, 1153, 96, 1755759237] = true := ok1153_1321C.down
private def ok1153_1327C : PLift (certOK3 1153 [1327, 3063, 20635, 319901, 1153, 96, 1763721843] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1327 : certOK3 1153 [1327, 3063, 20635, 319901, 1153, 96, 1763721843] = true := ok1153_1327C.down
private def ok1153_1361C : PLift (certOK3 1153 [1361, 3005, 20120, 296553, 1153, 96, 1808843277] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1361 : certOK3 1153 [1361, 3005, 20120, 296553, 1153, 96, 1808843277] = true := ok1153_1361C.down
private def ok1153_1367C : PLift (certOK3 1153 [1367, 2995, 20032, 292671, 1153, 96, 1816805883] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1367 : certOK3 1153 [1367, 2995, 20032, 292671, 1153, 96, 1816805883] = true := ok1153_1367C.down
private def ok1153_1373C : PLift (certOK3 1153 [1373, 2986, 19944, 288857, 1153, 96, 1824768489] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1373 : certOK3 1153 [1373, 2986, 19944, 288857, 1153, 96, 1824768489] = true := ok1153_1373C.down
private def ok1153_1381C : PLift (certOK3 1153 [1381, 2973, 19829, 283873, 1153, 96, 1835385297] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1381 : certOK3 1153 [1381, 2973, 19829, 283873, 1153, 96, 1835385297] = true := ok1153_1381C.down
private def ok1153_1399C : PLift (certOK3 1153 [1399, 2946, 19574, 273071, 1153, 96, 1859273115] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1399 : certOK3 1153 [1399, 2946, 19574, 273071, 1153, 96, 1859273115] = true := ok1153_1399C.down
private def ok1153_1409C : PLift (certOK3 1153 [1409, 2931, 19435, 267306, 1153, 96, 1872544125] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1409 : certOK3 1153 [1409, 2931, 19435, 267306, 1153, 96, 1872544125] = true := ok1153_1409C.down
private def ok1153_1423C : PLift (certOK3 1153 [1423, 2911, 19244, 259505, 1153, 96, 1891123539] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1423 : certOK3 1153 [1423, 2911, 19244, 259505, 1153, 96, 1891123539] = true := ok1153_1423C.down
private def ok1153_1427C : PLift (certOK3 1153 [1427, 2906, 19190, 257332, 1153, 96, 1896431943] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1427 : certOK3 1153 [1427, 2906, 19190, 257332, 1153, 96, 1896431943] = true := ok1153_1427C.down
private def ok1153_1429C : PLift (certOK3 1153 [1429, 2903, 19163, 256255, 1153, 96, 1899086145] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1429 : certOK3 1153 [1429, 2903, 19163, 256255, 1153, 96, 1899086145] = true := ok1153_1429C.down
private def ok1153_1433C : PLift (certOK3 1153 [1433, 2897, 19110, 254118, 1153, 96, 1904394549] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1433 : certOK3 1153 [1433, 2897, 19110, 254118, 1153, 96, 1904394549] = true := ok1153_1433C.down
private def ok1153_1439C : PLift (certOK3 1153 [1439, 2889, 19030, 250957, 1153, 96, 1912357155] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1439 : certOK3 1153 [1439, 2889, 19030, 250957, 1153, 96, 1912357155] = true := ok1153_1439C.down
private def ok1153_1447C : PLift (certOK3 1153 [1447, 2879, 18925, 246823, 1153, 96, 1922973963] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1447 : certOK3 1153 [1447, 2879, 18925, 246823, 1153, 96, 1922973963] = true := ok1153_1447C.down
private def ok1153_1451C : PLift (certOK3 1153 [1451, 2873, 18873, 244790, 1153, 96, 1928282367] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1451 : certOK3 1153 [1451, 2873, 18873, 244790, 1153, 96, 1928282367] = true := ok1153_1451C.down
private def ok1153_1453C : PLift (certOK3 1153 [1453, 2871, 18847, 243782, 1153, 96, 1930936569] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1453 : certOK3 1153 [1453, 2871, 18847, 243782, 1153, 96, 1930936569] = true := ok1153_1453C.down
private def ok1153_1459C : PLift (certOK3 1153 [1459, 2863, 18770, 240791, 1153, 96, 1938899175] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1459 : certOK3 1153 [1459, 2863, 18770, 240791, 1153, 96, 1938899175] = true := ok1153_1459C.down
private def ok1153_1471C : PLift (certOK3 1153 [1471, 2848, 18617, 234954, 1153, 96, 1954824387] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1471 : certOK3 1153 [1471, 2848, 18617, 234954, 1153, 96, 1954824387] = true := ok1153_1471C.down
private def ok1153_1481C : PLift (certOK3 1153 [1481, 2835, 18491, 230233, 1153, 96, 1968095397] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1481 : certOK3 1153 [1481, 2835, 18491, 230233, 1153, 96, 1968095397] = true := ok1153_1481C.down
private def ok1153_1483C : PLift (certOK3 1153 [1483, 2833, 18466, 229304, 1153, 96, 1970749599] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1483 : certOK3 1153 [1483, 2833, 18466, 229304, 1153, 96, 1970749599] = true := ok1153_1483C.down
private def ok1153_1487C : PLift (certOK3 1153 [1487, 2828, 18416, 227461, 1153, 96, 1976058003] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1487 : certOK3 1153 [1487, 2828, 18416, 227461, 1153, 96, 1976058003] = true := ok1153_1487C.down
private def ok1153_1489C : PLift (certOK3 1153 [1489, 2826, 18392, 226547, 1153, 96, 1978712205] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1489 : certOK3 1153 [1489, 2826, 18392, 226547, 1153, 96, 1978712205] = true := ok1153_1489C.down
private def ok1153_1493C : PLift (certOK3 1153 [1493, 2821, 18342, 224733, 1153, 96, 1984020609] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1493 : certOK3 1153 [1493, 2821, 18342, 224733, 1153, 96, 1984020609] = true := ok1153_1493C.down
private def ok1153_1499C : PLift (certOK3 1153 [1499, 2814, 18269, 222049, 1153, 96, 1991983215] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1499 : certOK3 1153 [1499, 2814, 18269, 222049, 1153, 96, 1991983215] = true := ok1153_1499C.down
private def ok1153_1511C : PLift (certOK3 1153 [1511, 2800, 18124, 216807, 1153, 96, 2007908427] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1511 : certOK3 1153 [1511, 2800, 18124, 216807, 1153, 96, 2007908427] = true := ok1153_1511C.down
private def ok1153_1523C : PLift (certOK3 1153 [1523, 2786, 17981, 211729, 1153, 96, 2023833639] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1523 : certOK3 1153 [1523, 2786, 17981, 211729, 1153, 96, 2023833639] = true := ok1153_1523C.down
private def ok1153_1531C : PLift (certOK3 1153 [1531, 2777, 17887, 208432, 1153, 96, 2034450447] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1531 : certOK3 1153 [1531, 2777, 17887, 208432, 1153, 96, 2034450447] = true := ok1153_1531C.down
private def ok1153_1543C : PLift (certOK3 1153 [1543, 2764, 17748, 203613, 1153, 96, 2050375659] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1543 : certOK3 1153 [1543, 2764, 17748, 203613, 1153, 96, 2050375659] = true := ok1153_1543C.down
private def ok1153_1549C : PLift (certOK3 1153 [1549, 2758, 17680, 201259, 1153, 96, 2058338265] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1549 : certOK3 1153 [1549, 2758, 17680, 201259, 1153, 96, 2058338265] = true := ok1153_1549C.down
private def ok1153_1553C : PLift (certOK3 1153 [1553, 2754, 17634, 199710, 1153, 96, 2063646669] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1553 : certOK3 1153 [1553, 2754, 17634, 199710, 1153, 96, 2063646669] = true := ok1153_1553C.down
private def ok1153_1559C : PLift (certOK3 1153 [1559, 2748, 17566, 197416, 1153, 96, 2071609275] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1559 : certOK3 1153 [1559, 2748, 17566, 197416, 1153, 96, 2071609275] = true := ok1153_1559C.down
private def ok1153_1567C : PLift (certOK3 1153 [1567, 2739, 17477, 194411, 1153, 96, 2082226083] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1567 : certOK3 1153 [1567, 2739, 17477, 194411, 1153, 96, 2082226083] = true := ok1153_1567C.down
private def ok1153_1571C : PLift (certOK3 1153 [1571, 2735, 17432, 192932, 1153, 96, 2087534487] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1571 : certOK3 1153 [1571, 2735, 17432, 192932, 1153, 96, 2087534487] = true := ok1153_1571C.down
private def ok1153_1579C : PLift (certOK3 1153 [1579, 2727, 17344, 190018, 1153, 96, 2098151295] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1579 : certOK3 1153 [1579, 2727, 17344, 190018, 1153, 96, 2098151295] = true := ok1153_1579C.down
private def ok1153_1583C : PLift (certOK3 1153 [1583, 2723, 17300, 188583, 1153, 96, 2103459699] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1583 : certOK3 1153 [1583, 2723, 17300, 188583, 1153, 96, 2103459699] = true := ok1153_1583C.down
private def ok1153_1597C : PLift (certOK3 1153 [1597, 2710, 17149, 183673, 1153, 96, 2122039113] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1597 : certOK3 1153 [1597, 2710, 17149, 183673, 1153, 96, 2122039113] = true := ok1153_1597C.down
private def ok1153_1601C : PLift (certOK3 1153 [1601, 2706, 17106, 182301, 1153, 96, 2127347517] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1601 : certOK3 1153 [1601, 2706, 17106, 182301, 1153, 96, 2127347517] = true := ok1153_1601C.down
private def ok1153_1607C : PLift (certOK3 1153 [1607, 2700, 17042, 180270, 1153, 96, 2135310123] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1607 : certOK3 1153 [1607, 2700, 17042, 180270, 1153, 96, 2135310123] = true := ok1153_1607C.down
private def ok1153_1609C : PLift (certOK3 1153 [1609, 2698, 17021, 179599, 1153, 96, 2137964325] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1609 : certOK3 1153 [1609, 2698, 17021, 179599, 1153, 96, 2137964325] = true := ok1153_1609C.down
private def ok1153_1613C : PLift (certOK3 1153 [1613, 2695, 16979, 178268, 1153, 96, 2143272729] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1613 : certOK3 1153 [1613, 2695, 16979, 178268, 1153, 96, 2143272729] = true := ok1153_1613C.down
private def ok1153_1619C : PLift (certOK3 1153 [1619, 2689, 16916, 176296, 1153, 96, 2151235335] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1619 : certOK3 1153 [1619, 2689, 16916, 176296, 1153, 96, 2151235335] = true := ok1153_1619C.down
private def ok1153_1621C : PLift (certOK3 1153 [1621, 2687, 16895, 175645, 1153, 96, 2153889537] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1621 : certOK3 1153 [1621, 2687, 16895, 175645, 1153, 96, 2153889537] = true := ok1153_1621C.down
private def ok1153_1627C : PLift (certOK3 1153 [1627, 2682, 16833, 173711, 1153, 96, 2161852143] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1627 : certOK3 1153 [1627, 2682, 16833, 173711, 1153, 96, 2161852143] = true := ok1153_1627C.down
private def ok1153_1637C : PLift (certOK3 1153 [1637, 2673, 16730, 170551, 1153, 96, 2175123153] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1637 : certOK3 1153 [1637, 2673, 16730, 170551, 1153, 96, 2175123153] = true := ok1153_1637C.down
private def ok1153_1657C : PLift (certOK3 1153 [1657, 2655, 16528, 164457, 1153, 96, 2201665173] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1657 : certOK3 1153 [1657, 2655, 16528, 164457, 1153, 96, 2201665173] = true := ok1153_1657C.down
private def ok1153_1663C : PLift (certOK3 1153 [1663, 2650, 16469, 162685, 1153, 96, 2209627779] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1663 : certOK3 1153 [1663, 2650, 16469, 162685, 1153, 96, 2209627779] = true := ok1153_1663C.down
private def ok1153_1667C : PLift (certOK3 1153 [1667, 2647, 16429, 161518, 1153, 96, 2214936183] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1667 : certOK3 1153 [1667, 2647, 16429, 161518, 1153, 96, 2214936183] = true := ok1153_1667C.down
private def ok1153_1669C : PLift (certOK3 1153 [1669, 2645, 16409, 160939, 1153, 96, 2217590385] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1669 : certOK3 1153 [1669, 2645, 16409, 160939, 1153, 96, 2217590385] = true := ok1153_1669C.down
private def ok1153_1693C : PLift (certOK3 1153 [1693, 2625, 16177, 154199, 1153, 96, 2249440809] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1693 : certOK3 1153 [1693, 2625, 16177, 154199, 1153, 96, 2249440809] = true := ok1153_1693C.down
private def ok1153_1697C : PLift (certOK3 1153 [1697, 2622, 16139, 153112, 1153, 96, 2254749213] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1697 : certOK3 1153 [1697, 2622, 16139, 153112, 1153, 96, 2254749213] = true := ok1153_1697C.down
private def ok1153_1699C : PLift (certOK3 1153 [1699, 2621, 16120, 152573, 1153, 96, 2257403415] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1699 : certOK3 1153 [1699, 2621, 16120, 152573, 1153, 96, 2257403415] = true := ok1153_1699C.down
private def ok1153_1709C : PLift (certOK3 1153 [1709, 2613, 16026, 149913, 1153, 96, 2270674425] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1709 : certOK3 1153 [1709, 2613, 16026, 149913, 1153, 96, 2270674425] = true := ok1153_1709C.down
private def ok1153_1721C : PLift (certOK3 1153 [1721, 2603, 15914, 146803, 1153, 96, 2286599637] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1721 : certOK3 1153 [1721, 2603, 15914, 146803, 1153, 96, 2286599637] = true := ok1153_1721C.down
private def ok1153_1723C : PLift (certOK3 1153 [1723, 2602, 15895, 146293, 1153, 96, 2289253839] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1723 : certOK3 1153 [1723, 2602, 15895, 146293, 1153, 96, 2289253839] = true := ok1153_1723C.down
private def ok1153_1733C : PLift (certOK3 1153 [1733, 2594, 15804, 143778, 1153, 96, 2302524849] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1733 : certOK3 1153 [1733, 2594, 15804, 143778, 1153, 96, 2302524849] = true := ok1153_1733C.down
private def ok1153_1741C : PLift (certOK3 1153 [1741, 2588, 15731, 141807, 1153, 96, 2313141657] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1741 : certOK3 1153 [1741, 2588, 15731, 141807, 1153, 96, 2313141657] = true := ok1153_1741C.down
private def ok1153_1747C : PLift (certOK3 1153 [1747, 2584, 15677, 140353, 1153, 96, 2321104263] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1747 : certOK3 1153 [1747, 2584, 15677, 140353, 1153, 96, 2321104263] = true := ok1153_1747C.down
private def ok1153_1753C : PLift (certOK3 1153 [1753, 2580, 15624, 138918, 1153, 96, 2329066869] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1753 : certOK3 1153 [1753, 2580, 15624, 138918, 1153, 96, 2329066869] = true := ok1153_1753C.down
private def ok1153_1759C : PLift (certOK3 1153 [1759, 2575, 15570, 137503, 1153, 96, 2337029475] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1759 : certOK3 1153 [1759, 2575, 15570, 137503, 1153, 96, 2337029475] = true := ok1153_1759C.down
private def ok1153_1777C : PLift (certOK3 1153 [1777, 2563, 15413, 133372, 1153, 96, 2360917293] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1777 : certOK3 1153 [1777, 2563, 15413, 133372, 1153, 96, 2360917293] = true := ok1153_1777C.down
private def ok1153_1783C : PLift (certOK3 1153 [1783, 2559, 15361, 132031, 1153, 96, 2368879899] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1783 : certOK3 1153 [1783, 2559, 15361, 132031, 1153, 96, 2368879899] = true := ok1153_1783C.down
private def ok1153_1787C : PLift (certOK3 1153 [1787, 2556, 15326, 131147, 1153, 96, 2374188303] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1787 : certOK3 1153 [1787, 2556, 15326, 131147, 1153, 96, 2374188303] = true := ok1153_1787C.down
private def ok1153_1789C : PLift (certOK3 1153 [1789, 2554, 15309, 130709, 1153, 96, 2376842505] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1789 : certOK3 1153 [1789, 2554, 15309, 130709, 1153, 96, 2376842505] = true := ok1153_1789C.down
private def ok1153_1801C : PLift (certOK3 1153 [1801, 2546, 15207, 128116, 1153, 96, 2392767717] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1801 : certOK3 1153 [1801, 2546, 15207, 128116, 1153, 96, 2392767717] = true := ok1153_1801C.down
private def ok1153_1811C : PLift (certOK3 1153 [1811, 2540, 15123, 126008, 1153, 96, 2406038727] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1811 : certOK3 1153 [1811, 2540, 15123, 126008, 1153, 96, 2406038727] = true := ok1153_1811C.down
private def ok1153_1823C : PLift (certOK3 1153 [1823, 2532, 15024, 123539, 1153, 96, 2421963939] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1823 : certOK3 1153 [1823, 2532, 15024, 123539, 1153, 96, 2421963939] = true := ok1153_1823C.down
private def ok1153_1831C : PLift (certOK3 1153 [1831, 2527, 14958, 121928, 1153, 96, 2432580747] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1831 : certOK3 1153 [1831, 2527, 14958, 121928, 1153, 96, 2432580747] = true := ok1153_1831C.down
private def ok1153_1847C : PLift (certOK3 1153 [1847, 2517, 14829, 118790, 1153, 96, 2453814363] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1847 : certOK3 1153 [1847, 2517, 14829, 118790, 1153, 96, 2453814363] = true := ok1153_1847C.down
private def ok1153_1861C : PLift (certOK3 1153 [1861, 2508, 14717, 116132, 1153, 96, 2472393777] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1861 : certOK3 1153 [1861, 2508, 14717, 116132, 1153, 96, 2472393777] = true := ok1153_1861C.down
private def ok1153_1867C : PLift (certOK3 1153 [1867, 2505, 14670, 115017, 1153, 96, 2480356383] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1867 : certOK3 1153 [1867, 2505, 14670, 115017, 1153, 96, 2480356383] = true := ok1153_1867C.down
private def ok1153_1871C : PLift (certOK3 1153 [1871, 2502, 14639, 114282, 1153, 96, 2485664787] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1871 : certOK3 1153 [1871, 2502, 14639, 114282, 1153, 96, 2485664787] = true := ok1153_1871C.down
private def ok1153_1873C : PLift (certOK3 1153 [1873, 2501, 14623, 113917, 1153, 96, 2488318989] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1873 : certOK3 1153 [1873, 2501, 14623, 113917, 1153, 96, 2488318989] = true := ok1153_1873C.down
private def ok1153_1877C : PLift (certOK3 1153 [1877, 2499, 14592, 113191, 1153, 96, 2493627393] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1877 : certOK3 1153 [1877, 2499, 14592, 113191, 1153, 96, 2493627393] = true := ok1153_1877C.down
private def ok1153_1879C : PLift (certOK3 1153 [1879, 2497, 14576, 112830, 1153, 96, 2496281595] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1879 : certOK3 1153 [1879, 2497, 14576, 112830, 1153, 96, 2496281595] = true := ok1153_1879C.down
private def ok1153_1889C : PLift (certOK3 1153 [1889, 2492, 14499, 111049, 1153, 96, 2509552605] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1889 : certOK3 1153 [1889, 2492, 14499, 111049, 1153, 96, 2509552605] = true := ok1153_1889C.down
private def ok1153_1901C : PLift (certOK3 1153 [1901, 2485, 14408, 108962, 1153, 96, 2525477817] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1901 : certOK3 1153 [1901, 2485, 14408, 108962, 1153, 96, 2525477817] = true := ok1153_1901C.down
private def ok1153_1907C : PLift (certOK3 1153 [1907, 2481, 14363, 107938, 1153, 96, 2533440423] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1907 : certOK3 1153 [1907, 2481, 14363, 107938, 1153, 96, 2533440423] = true := ok1153_1907C.down
private def ok1153_1913C : PLift (certOK3 1153 [1913, 2478, 14318, 106926, 1153, 96, 2541403029] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1913 : certOK3 1153 [1913, 2478, 14318, 106926, 1153, 96, 2541403029] = true := ok1153_1913C.down
private def ok1153_1931C : PLift (certOK3 1153 [1931, 2468, 14184, 103967, 1153, 96, 2565290847] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1931 : certOK3 1153 [1931, 2468, 14184, 103967, 1153, 96, 2565290847] = true := ok1153_1931C.down
private def ok1153_1933C : PLift (certOK3 1153 [1933, 2467, 14169, 103645, 1153, 96, 2567945049] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1933 : certOK3 1153 [1933, 2467, 14169, 103645, 1153, 96, 2567945049] = true := ok1153_1933C.down
private def ok1153_1949C : PLift (certOK3 1153 [1949, 2458, 14053, 101116, 1153, 96, 2589178665] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1949 : certOK3 1153 [1949, 2458, 14053, 101116, 1153, 96, 2589178665] = true := ok1153_1949C.down
private def ok1153_1951C : PLift (certOK3 1153 [1951, 2457, 14039, 100806, 1153, 96, 2591832867] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1951 : certOK3 1153 [1951, 2457, 14039, 100806, 1153, 96, 2591832867] = true := ok1153_1951C.down
private def ok1153_1973C : PLift (certOK3 1153 [1973, 2446, 13882, 97474, 1153, 96, 2621029089] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1973 : certOK3 1153 [1973, 2446, 13882, 97474, 1153, 96, 2621029089] = true := ok1153_1973C.down
private def ok1153_1979C : PLift (certOK3 1153 [1979, 2443, 13840, 96591, 1153, 96, 2628991695] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1979 : certOK3 1153 [1979, 2443, 13840, 96591, 1153, 96, 2628991695] = true := ok1153_1979C.down
private def ok1153_1987C : PLift (certOK3 1153 [1987, 2439, 13785, 95430, 1153, 96, 2639608503] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1987 : certOK3 1153 [1987, 2439, 13785, 95430, 1153, 96, 2639608503] = true := ok1153_1987C.down
private def ok1153_1993C : PLift (certOK3 1153 [1993, 2436, 13743, 94572, 1153, 96, 2647571109] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1993 : certOK3 1153 [1993, 2436, 13743, 94572, 1153, 96, 2647571109] = true := ok1153_1993C.down
private def ok1153_1997C : PLift (certOK3 1153 [1997, 2434, 13716, 94005, 1153, 96, 2652879513] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1997 : certOK3 1153 [1997, 2434, 13716, 94005, 1153, 96, 2652879513] = true := ok1153_1997C.down
private def ok1153_1999C : PLift (certOK3 1153 [1999, 2433, 13702, 93724, 1153, 96, 2655533715] = true) := ⟨by decide +kernel⟩
private lemma ok1153_1999 : certOK3 1153 [1999, 2433, 13702, 93724, 1153, 96, 2655533715] = true := ok1153_1999C.down
private def ok1153_2003C : PLift (certOK3 1153 [2003, 2431, 13675, 93164, 1153, 96, 2660842119] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2003 : certOK3 1153 [2003, 2431, 13675, 93164, 1153, 96, 2660842119] = true := ok1153_2003C.down
private def ok1153_2011C : PLift (certOK3 1153 [2011, 2427, 13620, 92058, 1153, 96, 2671458927] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2011 : certOK3 1153 [2011, 2427, 13620, 92058, 1153, 96, 2671458927] = true := ok1153_2011C.down
private def ok1153_2017C : PLift (certOK3 1153 [2017, 2424, 13580, 91239, 1153, 96, 2679421533] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2017 : certOK3 1153 [2017, 2424, 13580, 91239, 1153, 96, 2679421533] = true := ok1153_2017C.down
private def ok1153_2027C : PLift (certOK3 1153 [2027, 2419, 13513, 89897, 1153, 96, 2692692543] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2027 : certOK3 1153 [2027, 2419, 13513, 89897, 1153, 96, 2692692543] = true := ok1153_2027C.down
private def ok1153_2029C : PLift (certOK3 1153 [2029, 2418, 13499, 89632, 1153, 96, 2695346745] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2029 : certOK3 1153 [2029, 2418, 13499, 89632, 1153, 96, 2695346745] = true := ok1153_2029C.down
private def ok1153_2039C : PLift (certOK3 1153 [2039, 2413, 13433, 88321, 1153, 96, 2708617755] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2039 : certOK3 1153 [2039, 2413, 13433, 88321, 1153, 96, 2708617755] = true := ok1153_2039C.down
private def ok1153_2053C : PLift (certOK3 1153 [2053, 2407, 13342, 86528, 1153, 96, 2727197169] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2053 : certOK3 1153 [2053, 2407, 13342, 86528, 1153, 96, 2727197169] = true := ok1153_2053C.down
private def ok1153_2063C : PLift (certOK3 1153 [2063, 2402, 13277, 85277, 1153, 96, 2740468179] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2063 : certOK3 1153 [2063, 2402, 13277, 85277, 1153, 96, 2740468179] = true := ok1153_2063C.down
private def ok1153_2069C : PLift (certOK3 1153 [2069, 2400, 13239, 84538, 1153, 96, 2748430785] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2069 : certOK3 1153 [2069, 2400, 13239, 84538, 1153, 96, 2748430785] = true := ok1153_2069C.down
private def ok1153_2081C : PLift (certOK3 1153 [2081, 2394, 13162, 83085, 1153, 96, 2764355997] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2081 : certOK3 1153 [2081, 2394, 13162, 83085, 1153, 96, 2764355997] = true := ok1153_2081C.down
private def ok1153_2083C : PLift (certOK3 1153 [2083, 2393, 13150, 82846, 1153, 96, 2767010199] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2083 : certOK3 1153 [2083, 2393, 13150, 82846, 1153, 96, 2767010199] = true := ok1153_2083C.down
private def ok1153_2087C : PLift (certOK3 1153 [2087, 2392, 13124, 82371, 1153, 96, 2772318603] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2087 : certOK3 1153 [2087, 2392, 13124, 82371, 1153, 96, 2772318603] = true := ok1153_2087C.down
private def ok1153_2089C : PLift (certOK3 1153 [2089, 2391, 13112, 82135, 1153, 96, 2774972805] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2089 : certOK3 1153 [2089, 2391, 13112, 82135, 1153, 96, 2774972805] = true := ok1153_2089C.down
private def ok1153_2099C : PLift (certOK3 1153 [2099, 2386, 13049, 80968, 1153, 96, 2788243815] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2099 : certOK3 1153 [2099, 2386, 13049, 80968, 1153, 96, 2788243815] = true := ok1153_2099C.down
private def ok1153_2111C : PLift (certOK3 1153 [2111, 2381, 12975, 79596, 1153, 96, 2804169027] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2111 : certOK3 1153 [2111, 2381, 12975, 79596, 1153, 96, 2804169027] = true := ok1153_2111C.down
private def ok1153_2113C : PLift (certOK3 1153 [2113, 2380, 12963, 79371, 1153, 96, 2806823229] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2113 : certOK3 1153 [2113, 2380, 12963, 79371, 1153, 96, 2806823229] = true := ok1153_2113C.down
private def ok1153_2129C : PLift (certOK3 1153 [2129, 2374, 12866, 77596, 1153, 96, 2828056845] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2129 : certOK3 1153 [2129, 2374, 12866, 77596, 1153, 96, 2828056845] = true := ok1153_2129C.down
private def ok1153_2131C : PLift (certOK3 1153 [2131, 2373, 12854, 77378, 1153, 96, 2830711047] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2131 : certOK3 1153 [2131, 2373, 12854, 77378, 1153, 96, 2830711047] = true := ok1153_2131C.down
private def ok1153_2137C : PLift (certOK3 1153 [2137, 2370, 12818, 76729, 1153, 96, 2838673653] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2137 : certOK3 1153 [2137, 2370, 12818, 76729, 1153, 96, 2838673653] = true := ok1153_2137C.down
private def ok1153_2141C : PLift (certOK3 1153 [2141, 2369, 12794, 76300, 1153, 96, 2843982057] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2141 : certOK3 1153 [2141, 2369, 12794, 76300, 1153, 96, 2843982057] = true := ok1153_2141C.down
private def ok1153_2143C : PLift (certOK3 1153 [2143, 2368, 12782, 76087, 1153, 96, 2846636259] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2143 : certOK3 1153 [2143, 2368, 12782, 76087, 1153, 96, 2846636259] = true := ok1153_2143C.down
private def ok1153_2153C : PLift (certOK3 1153 [2153, 2364, 12722, 75033, 1153, 96, 2859907269] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2153 : certOK3 1153 [2153, 2364, 12722, 75033, 1153, 96, 2859907269] = true := ok1153_2153C.down
private def ok1153_2161C : PLift (certOK3 1153 [2161, 2361, 12675, 74203, 1153, 96, 2870524077] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2161 : certOK3 1153 [2161, 2361, 12675, 74203, 1153, 96, 2870524077] = true := ok1153_2161C.down
private def ok1153_2179C : PLift (certOK3 1153 [2179, 2354, 12571, 72381, 1153, 96, 2894411895] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2179 : certOK3 1153 [2179, 2354, 12571, 72381, 1153, 96, 2894411895] = true := ok1153_2179C.down
private def ok1153_2203C : PLift (certOK3 1153 [2203, 2344, 12434, 70043, 1153, 96, 2926262319] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2203 : certOK3 1153 [2203, 2344, 12434, 70043, 1153, 96, 2926262319] = true := ok1153_2203C.down
private def ok1153_2207C : PLift (certOK3 1153 [2207, 2343, 12411, 69663, 1153, 96, 2931570723] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2207 : certOK3 1153 [2207, 2343, 12411, 69663, 1153, 96, 2931570723] = true := ok1153_2207C.down
private def ok1153_2213C : PLift (certOK3 1153 [2213, 2341, 12378, 69099, 1153, 96, 2939533329] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2213 : certOK3 1153 [2213, 2341, 12378, 69099, 1153, 96, 2939533329] = true := ok1153_2213C.down
private def ok1153_2221C : PLift (certOK3 1153 [2221, 2338, 12333, 68356, 1153, 96, 2950150137] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2221 : certOK3 1153 [2221, 2338, 12333, 68356, 1153, 96, 2950150137] = true := ok1153_2221C.down
private def ok1153_2237C : PLift (certOK3 1153 [2237, 2332, 12245, 66901, 1153, 96, 2971383753] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2237 : certOK3 1153 [2237, 2332, 12245, 66901, 1153, 96, 2971383753] = true := ok1153_2237C.down
private def ok1153_2239C : PLift (certOK3 1153 [2239, 2331, 12234, 66722, 1153, 96, 2974037955] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2239 : certOK3 1153 [2239, 2331, 12234, 66722, 1153, 96, 2974037955] = true := ok1153_2239C.down
private def ok1153_2243C : PLift (certOK3 1153 [2243, 2330, 12212, 66366, 1153, 96, 2979346359] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2243 : certOK3 1153 [2243, 2330, 12212, 66366, 1153, 96, 2979346359] = true := ok1153_2243C.down
private def ok1153_2251C : PLift (certOK3 1153 [2251, 2327, 12169, 65661, 1153, 96, 2989963167] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2251 : certOK3 1153 [2251, 2327, 12169, 65661, 1153, 96, 2989963167] = true := ok1153_2251C.down
private def ok1153_2267C : PLift (certOK3 1153 [2267, 2321, 12083, 64282, 1153, 96, 3011196783] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2267 : certOK3 1153 [2267, 2321, 12083, 64282, 1153, 96, 3011196783] = true := ok1153_2267C.down
private def ok1153_2269C : PLift (certOK3 1153 [2269, 2320, 12072, 64112, 1153, 96, 3013850985] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2269 : certOK3 1153 [2269, 2320, 12072, 64112, 1153, 96, 3013850985] = true := ok1153_2269C.down
private def ok1153_2273C : PLift (certOK3 1153 [2273, 2319, 12051, 63775, 1153, 96, 3019159389] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2273 : certOK3 1153 [2273, 2319, 12051, 63775, 1153, 96, 3019159389] = true := ok1153_2273C.down
private def ok1153_2281C : PLift (certOK3 1153 [2281, 2316, 12009, 63107, 1153, 96, 3029776197] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2281 : certOK3 1153 [2281, 2316, 12009, 63107, 1153, 96, 3029776197] = true := ok1153_2281C.down
private def ok1153_2287C : PLift (certOK3 1153 [2287, 2314, 11977, 62612, 1153, 96, 3037738803] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2287 : certOK3 1153 [2287, 2314, 11977, 62612, 1153, 96, 3037738803] = true := ok1153_2287C.down
private def ok1153_2293C : PLift (certOK3 1153 [2293, 2312, 11946, 62122, 1153, 96, 3045701409] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2293 : certOK3 1153 [2293, 2312, 11946, 62122, 1153, 96, 3045701409] = true := ok1153_2293C.down
private def ok1153_2297C : PLift (certOK3 1153 [2297, 2311, 11925, 61798, 1153, 96, 3051009813] = true) := ⟨by decide +kernel⟩
private lemma ok1153_2297 : certOK3 1153 [2297, 2311, 11925, 61798, 1153, 96, 3051009813] = true := ok1153_2297C.down

private def window1153C : PLift (windowOK4 1153 1155 2306 [1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297] = true) := ⟨by decide +kernel⟩

private lemma chain1153 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false)] (1153 + 2) 4 (10^21) := by
  refine linkG4 window1153C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3E ok1153_1163 eq1153_1163, boxG3 ok1153_1171, boxG3 ok1153_1181, boxG3 ok1153_1187, boxG3 ok1153_1193, boxG3 ok1153_1201, boxG3 ok1153_1213, boxG3 ok1153_1217, boxG3 ok1153_1223, boxG3 ok1153_1229, boxG3 ok1153_1231, boxG3 ok1153_1237, boxG3 ok1153_1249, boxG3 ok1153_1259, boxG3 ok1153_1277, boxG3 ok1153_1279, boxG3 ok1153_1283, boxG3 ok1153_1289, boxG3 ok1153_1291, boxG3 ok1153_1297, boxG3 ok1153_1301, boxG3 ok1153_1303, boxG3 ok1153_1307, boxG3 ok1153_1319, boxG3 ok1153_1321, boxG3 ok1153_1327, boxG3 ok1153_1361, boxG3 ok1153_1367, boxG3 ok1153_1373, boxG3 ok1153_1381, boxG3 ok1153_1399, boxG3 ok1153_1409, boxG3 ok1153_1423, boxG3 ok1153_1427, boxG3 ok1153_1429, boxG3 ok1153_1433, boxG3 ok1153_1439, boxG3 ok1153_1447, boxG3 ok1153_1451, boxG3 ok1153_1453, boxG3 ok1153_1459, boxG3 ok1153_1471, boxG3 ok1153_1481, boxG3 ok1153_1483, boxG3 ok1153_1487, boxG3 ok1153_1489, boxG3 ok1153_1493, boxG3 ok1153_1499, boxG3 ok1153_1511, boxG3 ok1153_1523, boxG3 ok1153_1531, boxG3 ok1153_1543, boxG3 ok1153_1549, boxG3 ok1153_1553, boxG3 ok1153_1559, boxG3 ok1153_1567, boxG3 ok1153_1571, boxG3 ok1153_1579, boxG3 ok1153_1583, boxG3 ok1153_1597, boxG3 ok1153_1601, boxG3 ok1153_1607, boxG3 ok1153_1609, boxG3 ok1153_1613, boxG3 ok1153_1619, boxG3 ok1153_1621, boxG3 ok1153_1627, boxG3 ok1153_1637, boxG3 ok1153_1657, boxG3 ok1153_1663, boxG3 ok1153_1667, boxG3 ok1153_1669, boxG3 ok1153_1693, boxG3 ok1153_1697, boxG3 ok1153_1699, boxG3 ok1153_1709, boxG3 ok1153_1721, boxG3 ok1153_1723, boxG3 ok1153_1733, boxG3 ok1153_1741, boxG3 ok1153_1747, boxG3 ok1153_1753, boxG3 ok1153_1759, boxG3 ok1153_1777, boxG3 ok1153_1783, boxG3 ok1153_1787, boxG3 ok1153_1789, boxG3 ok1153_1801, boxG3 ok1153_1811, boxG3 ok1153_1823, boxG3 ok1153_1831, boxG3 ok1153_1847, boxG3 ok1153_1861, boxG3 ok1153_1867, boxG3 ok1153_1871, boxG3 ok1153_1873, boxG3 ok1153_1877, boxG3 ok1153_1879, boxG3 ok1153_1889, boxG3 ok1153_1901, boxG3 ok1153_1907, boxG3 ok1153_1913, boxG3 ok1153_1931, boxG3 ok1153_1933, boxG3 ok1153_1949, boxG3 ok1153_1951, boxG3 ok1153_1973, boxG3 ok1153_1979, boxG3 ok1153_1987, boxG3 ok1153_1993, boxG3 ok1153_1997, boxG3 ok1153_1999, boxG3 ok1153_2003, boxG3 ok1153_2011, boxG3 ok1153_2017, boxG3 ok1153_2027, boxG3 ok1153_2029, boxG3 ok1153_2039, boxG3 ok1153_2053, boxG3 ok1153_2063, boxG3 ok1153_2069, boxG3 ok1153_2081, boxG3 ok1153_2083, boxG3 ok1153_2087, boxG3 ok1153_2089, boxG3 ok1153_2099, boxG3 ok1153_2111, boxG3 ok1153_2113, boxG3 ok1153_2129, boxG3 ok1153_2131, boxG3 ok1153_2137, boxG3 ok1153_2141, boxG3 ok1153_2143, boxG3 ok1153_2153, boxG3 ok1153_2161, boxG3 ok1153_2179, boxG3 ok1153_2203, boxG3 ok1153_2207, boxG3 ok1153_2213, boxG3 ok1153_2221, boxG3 ok1153_2237, boxG3 ok1153_2239, boxG3 ok1153_2243, boxG3 ok1153_2251, boxG3 ok1153_2267, boxG3 ok1153_2269, boxG3 ok1153_2273, boxG3 ok1153_2281, boxG3 ok1153_2287, boxG3 ok1153_2293, boxG3 ok1153_2297]


private def band_okC : PLift (bandOK 1153 1163 [1153] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1153], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exacts [chain1153]

end Erdos470Band1153

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := Erdos470Band1153.bandG5 Erdos470Band1153.band_okC.down Erdos470Band1153.chains
