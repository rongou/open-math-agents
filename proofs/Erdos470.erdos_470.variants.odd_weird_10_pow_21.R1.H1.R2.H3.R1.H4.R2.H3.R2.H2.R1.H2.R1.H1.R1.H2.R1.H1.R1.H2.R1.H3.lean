import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3:
-- hypothesis H3 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1451, 1481).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1451 ≤ A < 1481 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1451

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

private def ok1451_1453C : PLift (certOK3 1451 [1453, 2452, 16801, 193715, 5511, 459, 2429133267] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1453 : certOK3 1451 [1453, 2452, 16801, 193715, 5511, 459, 2429133267] = true := ok1451_1453C.down
private def ok1451_1459C : PLift (certOK3 1451 [1459, 2447, 16732, 191338, 4068, 339, 2439150285] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1459 : certOK3 1451 [1459, 2447, 16732, 191338, 4068, 339, 2439150285] = true := ok1451_1459C.down
private def ok1451_1471C : PLift (certOK3 1451 [1471, 2435, 16595, 186700, 4080, 340, 2459184321] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1471 : certOK3 1451 [1471, 2435, 16595, 186700, 4080, 340, 2459184321] = true := ok1451_1471C.down
private def ok1451_1481C : PLift (certOK3 1451 [1481, 2426, 16483, 182949, 4090, 341, 2475879351] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1481 : certOK3 1451 [1481, 2426, 16483, 182949, 4090, 341, 2475879351] = true := ok1451_1481C.down
private def ok1451_1483C : PLift (certOK3 1451 [1483, 2425, 16461, 182210, 4092, 341, 2479218357] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1483 : certOK3 1451 [1483, 2425, 16461, 182210, 4092, 341, 2479218357] = true := ok1451_1483C.down
private def ok1451_1487C : PLift (certOK3 1451 [1487, 2421, 16417, 180746, 4096, 341, 2485896369] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1487 : certOK3 1451 [1487, 2421, 16417, 180746, 4096, 341, 2485896369] = true := ok1451_1487C.down
private def ok1451_1489C : PLift (certOK3 1451 [1489, 2419, 16395, 180020, 4098, 341, 2489235375] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1489 : certOK3 1451 [1489, 2419, 16395, 180020, 4098, 341, 2489235375] = true := ok1451_1489C.down
private def ok1451_1493C : PLift (certOK3 1451 [1493, 2416, 16351, 178578, 4102, 342, 2495913387] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1493 : certOK3 1451 [1493, 2416, 16351, 178578, 4102, 342, 2495913387] = true := ok1451_1493C.down
private def ok1451_1499C : PLift (certOK3 1451 [1499, 2411, 16285, 176445, 4108, 342, 2505930405] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1499 : certOK3 1451 [1499, 2411, 16285, 176445, 4108, 342, 2505930405] = true := ok1451_1499C.down
private def ok1451_1511C : PLift (certOK3 1451 [1511, 2400, 16156, 172280, 4120, 343, 2525964441] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1511 : certOK3 1451 [1511, 2400, 16156, 172280, 4120, 343, 2525964441] = true := ok1451_1511C.down
private def ok1451_1523C : PLift (certOK3 1451 [1523, 2390, 16029, 168245, 4132, 344, 2545998477] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1523 : certOK3 1451 [1523, 2390, 16029, 168245, 4132, 344, 2545998477] = true := ok1451_1523C.down
private def ok1451_1531C : PLift (certOK3 1451 [1531, 2384, 15945, 165625, 4140, 345, 2559354501] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1531 : certOK3 1451 [1531, 2384, 15945, 165625, 4140, 345, 2559354501] = true := ok1451_1531C.down
private def ok1451_1543C : PLift (certOK3 1451 [1543, 2374, 15821, 161796, 4152, 346, 2579388537] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1543 : certOK3 1451 [1543, 2374, 15821, 161796, 4152, 346, 2579388537] = true := ok1451_1543C.down
private def ok1451_1549C : PLift (certOK3 1451 [1549, 2369, 15760, 159925, 4158, 346, 2589405555] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1549 : certOK3 1451 [1549, 2369, 15760, 159925, 4158, 346, 2589405555] = true := ok1451_1549C.down
private def ok1451_1553C : PLift (certOK3 1451 [1553, 2366, 15719, 158694, 4162, 347, 2596083567] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1553 : certOK3 1451 [1553, 2366, 15719, 158694, 4162, 347, 2596083567] = true := ok1451_1553C.down
private def ok1451_1559C : PLift (certOK3 1451 [1559, 2362, 15659, 156871, 4168, 347, 2606100585] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1559 : certOK3 1451 [1559, 2362, 15659, 156871, 4168, 347, 2606100585] = true := ok1451_1559C.down
private def ok1451_1567C : PLift (certOK3 1451 [1567, 2356, 15579, 154484, 4176, 348, 2619456609] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1567 : certOK3 1451 [1567, 2356, 15579, 154484, 4176, 348, 2619456609] = true := ok1451_1567C.down
private def ok1451_1571C : PLift (certOK3 1451 [1571, 2353, 15539, 153309, 4180, 348, 2626134621] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1571 : certOK3 1451 [1571, 2353, 15539, 153309, 4180, 348, 2626134621] = true := ok1451_1571C.down
private def ok1451_1579C : PLift (certOK3 1451 [1579, 2347, 15461, 150993, 4188, 349, 2639490645] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1579 : certOK3 1451 [1579, 2347, 15461, 150993, 4188, 349, 2639490645] = true := ok1451_1579C.down
private def ok1451_1583C : PLift (certOK3 1451 [1583, 2344, 15422, 149853, 4192, 349, 2646168657] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1583 : certOK3 1451 [1583, 2344, 15422, 149853, 4192, 349, 2646168657] = true := ok1451_1583C.down
private def ok1451_1597C : PLift (certOK3 1451 [1597, 2334, 15287, 145951, 4206, 350, 2669541699] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1597 : certOK3 1451 [1597, 2334, 15287, 145951, 4206, 350, 2669541699] = true := ok1451_1597C.down
private def ok1451_1601C : PLift (certOK3 1451 [1601, 2331, 15248, 144861, 4210, 351, 2676219711] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1601 : certOK3 1451 [1601, 2331, 15248, 144861, 4210, 351, 2676219711] = true := ok1451_1601C.down
private def ok1451_1607C : PLift (certOK3 1451 [1607, 2327, 15192, 143247, 4216, 351, 2686236729] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1607 : certOK3 1451 [1607, 2327, 15192, 143247, 4216, 351, 2686236729] = true := ok1451_1607C.down
private def ok1451_1609C : PLift (certOK3 1451 [1609, 2325, 15173, 142714, 4218, 351, 2689575735] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1609 : certOK3 1451 [1609, 2325, 15173, 142714, 4218, 351, 2689575735] = true := ok1451_1609C.down
private def ok1451_1613C : PLift (certOK3 1451 [1613, 2322, 15135, 141656, 4222, 352, 2696253747] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1613 : certOK3 1451 [1613, 2322, 15135, 141656, 4222, 352, 2696253747] = true := ok1451_1613C.down
private def ok1451_1619C : PLift (certOK3 1451 [1619, 2318, 15079, 140089, 4228, 352, 2706270765] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1619 : certOK3 1451 [1619, 2318, 15079, 140089, 4228, 352, 2706270765] = true := ok1451_1619C.down
private def ok1451_1621C : PLift (certOK3 1451 [1621, 2317, 15060, 139572, 4230, 352, 2709609771] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1621 : certOK3 1451 [1621, 2317, 15060, 139572, 4230, 352, 2709609771] = true := ok1451_1621C.down
private def ok1451_1627C : PLift (certOK3 1451 [1627, 2313, 15005, 138035, 4236, 353, 2719626789] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1627 : certOK3 1451 [1627, 2313, 15005, 138035, 4236, 353, 2719626789] = true := ok1451_1627C.down
private def ok1451_1637C : PLift (certOK3 1451 [1637, 2306, 14913, 135524, 4246, 354, 2736321819] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1637 : certOK3 1451 [1637, 2306, 14913, 135524, 4246, 354, 2736321819] = true := ok1451_1637C.down
private def ok1451_1657C : PLift (certOK3 1451 [1657, 2293, 14733, 130681, 4266, 355, 2769711879] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1657 : certOK3 1451 [1657, 2293, 14733, 130681, 4266, 355, 2769711879] = true := ok1451_1657C.down
private def ok1451_1663C : PLift (certOK3 1451 [1663, 2289, 14680, 129274, 4272, 356, 2779728897] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1663 : certOK3 1451 [1663, 2289, 14680, 129274, 4272, 356, 2779728897] = true := ok1451_1663C.down
private def ok1451_1667C : PLift (certOK3 1451 [1667, 2287, 14645, 128346, 4276, 356, 2786406909] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1667 : certOK3 1451 [1667, 2287, 14645, 128346, 4276, 356, 2786406909] = true := ok1451_1667C.down
private def ok1451_1669C : PLift (certOK3 1451 [1669, 2286, 14628, 127886, 4278, 356, 2789745915] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1669 : certOK3 1451 [1669, 2286, 14628, 127886, 4278, 356, 2789745915] = true := ok1451_1669C.down
private def ok1451_1693C : PLift (certOK3 1451 [1693, 2271, 14420, 122530, 4302, 358, 2829813987] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1693 : certOK3 1451 [1693, 2271, 14420, 122530, 4302, 358, 2829813987] = true := ok1451_1693C.down
private def ok1451_1697C : PLift (certOK3 1451 [1697, 2268, 14386, 121667, 4306, 359, 2836491999] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1697 : certOK3 1451 [1697, 2268, 14386, 121667, 4306, 359, 2836491999] = true := ok1451_1697C.down
private def ok1451_1699C : PLift (certOK3 1451 [1699, 2267, 14369, 121238, 4308, 359, 2839831005] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1699 : certOK3 1451 [1699, 2267, 14369, 121238, 4308, 359, 2839831005] = true := ok1451_1699C.down
private def ok1451_1709C : PLift (certOK3 1451 [1709, 2261, 14285, 119125, 4318, 360, 2856526035] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1709 : certOK3 1451 [1709, 2261, 14285, 119125, 4318, 360, 2856526035] = true := ok1451_1709C.down
private def ok1451_1721C : PLift (certOK3 1451 [1721, 2254, 14186, 116653, 4330, 361, 2876560071] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1721 : certOK3 1451 [1721, 2254, 14186, 116653, 4330, 361, 2876560071] = true := ok1451_1721C.down
private def ok1451_1723C : PLift (certOK3 1451 [1723, 2253, 14169, 116248, 4332, 361, 2879899077] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1723 : certOK3 1451 [1723, 2253, 14169, 116248, 4332, 361, 2879899077] = true := ok1451_1723C.down
private def ok1451_1733C : PLift (certOK3 1451 [1733, 2248, 14088, 114250, 4342, 362, 2896594107] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1733 : certOK3 1451 [1733, 2248, 14088, 114250, 4342, 362, 2896594107] = true := ok1451_1733C.down
private def ok1451_1741C : PLift (certOK3 1451 [1741, 2243, 14023, 112684, 4350, 362, 2909950131] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1741 : certOK3 1451 [1741, 2243, 14023, 112684, 4350, 362, 2909950131] = true := ok1451_1741C.down
private def ok1451_1747C : PLift (certOK3 1451 [1747, 2240, 13975, 111528, 4356, 363, 2919967149] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1747 : certOK3 1451 [1747, 2240, 13975, 111528, 4356, 363, 2919967149] = true := ok1451_1747C.down
private def ok1451_1753C : PLift (certOK3 1451 [1753, 2237, 13927, 110388, 4356, 363, 2929984167] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1753 : certOK3 1451 [1753, 2237, 13927, 110388, 4356, 363, 2929984167] = true := ok1451_1753C.down
private def ok1451_1759C : PLift (certOK3 1451 [1759, 2233, 13880, 109263, 1158, 96, 2940001185] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1759 : certOK3 1451 [1759, 2233, 13880, 109263, 1158, 96, 2940001185] = true := ok1451_1759C.down
private def ok1451_1777C : PLift (certOK3 1451 [1777, 2224, 13739, 105980, 1158, 96, 2970052239] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1777 : certOK3 1451 [1777, 2224, 13739, 105980, 1158, 96, 2970052239] = true := ok1451_1777C.down
private def ok1451_1783C : PLift (certOK3 1451 [1783, 2221, 13693, 104915, 1158, 96, 2980069257] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1783 : certOK3 1451 [1783, 2221, 13693, 104915, 1158, 96, 2980069257] = true := ok1451_1783C.down
private def ok1451_1787C : PLift (certOK3 1451 [1787, 2219, 13662, 104213, 1158, 96, 2986747269] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1787 : certOK3 1451 [1787, 2219, 13662, 104213, 1158, 96, 2986747269] = true := ok1451_1787C.down
private def ok1451_1789C : PLift (certOK3 1451 [1789, 2218, 13647, 103864, 1158, 96, 2990086275] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1789 : certOK3 1451 [1789, 2218, 13647, 103864, 1158, 96, 2990086275] = true := ok1451_1789C.down
private def ok1451_1801C : PLift (certOK3 1451 [1801, 2211, 13556, 101804, 1158, 96, 3010120311] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1801 : certOK3 1451 [1801, 2211, 13556, 101804, 1158, 96, 3010120311] = true := ok1451_1801C.down
private def ok1451_1811C : PLift (certOK3 1451 [1811, 2206, 13481, 100129, 1158, 96, 3026815341] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1811 : certOK3 1451 [1811, 2206, 13481, 100129, 1158, 96, 3026815341] = true := ok1451_1811C.down
private def ok1451_1823C : PLift (certOK3 1451 [1823, 2201, 13393, 98167, 1158, 96, 3046849377] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1823 : certOK3 1451 [1823, 2201, 13393, 98167, 1158, 96, 3046849377] = true := ok1451_1823C.down
private def ok1451_1831C : PLift (certOK3 1451 [1831, 2197, 13334, 96887, 1158, 96, 3060205401] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1831 : certOK3 1451 [1831, 2197, 13334, 96887, 1158, 96, 3060205401] = true := ok1451_1831C.down
private def ok1451_1847C : PLift (certOK3 1451 [1847, 2189, 13219, 94394, 1158, 96, 3086917449] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1847 : certOK3 1451 [1847, 2189, 13219, 94394, 1158, 96, 3086917449] = true := ok1451_1847C.down
private def ok1451_1861C : PLift (certOK3 1451 [1861, 2183, 13119, 92282, 1158, 96, 3110290491] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1861 : certOK3 1451 [1861, 2183, 13119, 92282, 1158, 96, 3110290491] = true := ok1451_1861C.down
private def ok1451_1867C : PLift (certOK3 1451 [1867, 2180, 13077, 91396, 1158, 96, 3120307509] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1867 : certOK3 1451 [1867, 2180, 13077, 91396, 1158, 96, 3120307509] = true := ok1451_1867C.down
private def ok1451_1871C : PLift (certOK3 1451 [1871, 2178, 13049, 90811, 1158, 96, 3126985521] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1871 : certOK3 1451 [1871, 2178, 13049, 90811, 1158, 96, 3126985521] = true := ok1451_1871C.down
private def ok1451_1873C : PLift (certOK3 1451 [1873, 2177, 13035, 90521, 1158, 96, 3130324527] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1873 : certOK3 1451 [1873, 2177, 13035, 90521, 1158, 96, 3130324527] = true := ok1451_1873C.down
private def ok1451_1877C : PLift (certOK3 1451 [1877, 2175, 13008, 89944, 1158, 96, 3137002539] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1877 : certOK3 1451 [1877, 2175, 13008, 89944, 1158, 96, 3137002539] = true := ok1451_1877C.down
private def ok1451_1879C : PLift (certOK3 1451 [1879, 2174, 12994, 89658, 1158, 96, 3140341545] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1879 : certOK3 1451 [1879, 2174, 12994, 89658, 1158, 96, 3140341545] = true := ok1451_1879C.down
private def ok1451_1889C : PLift (certOK3 1451 [1889, 2170, 12925, 88243, 1158, 96, 3157036575] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1889 : certOK3 1451 [1889, 2170, 12925, 88243, 1158, 96, 3157036575] = true := ok1451_1889C.down
private def ok1451_1901C : PLift (certOK3 1451 [1901, 2165, 12843, 86584, 1158, 96, 3177070611] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1901 : certOK3 1451 [1901, 2165, 12843, 86584, 1158, 96, 3177070611] = true := ok1451_1901C.down
private def ok1451_1907C : PLift (certOK3 1451 [1907, 2162, 12803, 85770, 1158, 96, 3187087629] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1907 : certOK3 1451 [1907, 2162, 12803, 85770, 1158, 96, 3187087629] = true := ok1451_1907C.down
private def ok1451_1913C : PLift (certOK3 1451 [1913, 2160, 12763, 84966, 1158, 96, 3197104647] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1913 : certOK3 1451 [1913, 2160, 12763, 84966, 1158, 96, 3197104647] = true := ok1451_1913C.down
private def ok1451_1931C : PLift (certOK3 1451 [1931, 2152, 12644, 82615, 1158, 96, 3227155701] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1931 : certOK3 1451 [1931, 2152, 12644, 82615, 1158, 96, 3227155701] = true := ok1451_1931C.down
private def ok1451_1933C : PLift (certOK3 1451 [1933, 2151, 12631, 82359, 1158, 96, 3230494707] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1933 : certOK3 1451 [1933, 2151, 12631, 82359, 1158, 96, 3230494707] = true := ok1451_1933C.down
private def ok1451_1949C : PLift (certOK3 1451 [1949, 2145, 12527, 80349, 1158, 96, 3257206755] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1949 : certOK3 1451 [1949, 2145, 12527, 80349, 1158, 96, 3257206755] = true := ok1451_1949C.down
private def ok1451_1951C : PLift (certOK3 1451 [1951, 2144, 12514, 80103, 1158, 96, 3260545761] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1951 : certOK3 1451 [1951, 2144, 12514, 80103, 1158, 96, 3260545761] = true := ok1451_1951C.down
private def ok1451_1973C : PLift (certOK3 1451 [1973, 2135, 12375, 77456, 1158, 96, 3297274827] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1973 : certOK3 1451 [1973, 2135, 12375, 77456, 1158, 96, 3297274827] = true := ok1451_1973C.down
private def ok1451_1979C : PLift (certOK3 1451 [1979, 2133, 12338, 76754, 1158, 96, 3307291845] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1979 : certOK3 1451 [1979, 2133, 12338, 76754, 1158, 96, 3307291845] = true := ok1451_1979C.down
private def ok1451_1987C : PLift (certOK3 1451 [1987, 2130, 12288, 75831, 1158, 96, 3320647869] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1987 : certOK3 1451 [1987, 2130, 12288, 75831, 1158, 96, 3320647869] = true := ok1451_1987C.down
private def ok1451_1993C : PLift (certOK3 1451 [1993, 2127, 12251, 75149, 1158, 96, 3330664887] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1993 : certOK3 1451 [1993, 2127, 12251, 75149, 1158, 96, 3330664887] = true := ok1451_1993C.down
private def ok1451_1997C : PLift (certOK3 1451 [1997, 2126, 12226, 74699, 1158, 96, 3337342899] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1997 : certOK3 1451 [1997, 2126, 12226, 74699, 1158, 96, 3337342899] = true := ok1451_1997C.down
private def ok1451_1999C : PLift (certOK3 1451 [1999, 2125, 12214, 74475, 1158, 96, 3340681905] = true) := ⟨by decide +kernel⟩
private lemma ok1451_1999 : certOK3 1451 [1999, 2125, 12214, 74475, 1158, 96, 3340681905] = true := ok1451_1999C.down
private def ok1451_2003C : PLift (certOK3 1451 [2003, 2124, 12190, 74031, 1158, 96, 3347359917] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2003 : certOK3 1451 [2003, 2124, 12190, 74031, 1158, 96, 3347359917] = true := ok1451_2003C.down
private def ok1451_2011C : PLift (certOK3 1451 [2011, 2121, 12141, 73151, 1158, 96, 3360715941] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2011 : certOK3 1451 [2011, 2121, 12141, 73151, 1158, 96, 3360715941] = true := ok1451_2011C.down
private def ok1451_2017C : PLift (certOK3 1451 [2017, 2118, 12105, 72501, 1158, 96, 3370732959] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2017 : certOK3 1451 [2017, 2118, 12105, 72501, 1158, 96, 3370732959] = true := ok1451_2017C.down
private def ok1451_2027C : PLift (certOK3 1451 [2027, 2115, 12046, 71434, 1158, 96, 3387427989] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2027 : certOK3 1451 [2027, 2115, 12046, 71434, 1158, 96, 3387427989] = true := ok1451_2027C.down
private def ok1451_2029C : PLift (certOK3 1451 [2029, 2114, 12034, 71224, 1158, 96, 3390766995] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2029 : certOK3 1451 [2029, 2114, 12034, 71224, 1158, 96, 3390766995] = true := ok1451_2029C.down
private def ok1451_2039C : PLift (certOK3 1451 [2039, 2110, 11975, 70182, 1158, 96, 3407462025] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2039 : certOK3 1451 [2039, 2110, 11975, 70182, 1158, 96, 3407462025] = true := ok1451_2039C.down
private def ok1451_2053C : PLift (certOK3 1451 [2053, 2106, 11893, 68757, 1158, 96, 3430835067] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2053 : certOK3 1451 [2053, 2106, 11893, 68757, 1158, 96, 3430835067] = true := ok1451_2053C.down
private def ok1451_2063C : PLift (certOK3 1451 [2063, 2102, 11835, 67763, 1158, 96, 3447530097] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2063 : certOK3 1451 [2063, 2102, 11835, 67763, 1158, 96, 3447530097] = true := ok1451_2063C.down
private def ok1451_2069C : PLift (certOK3 1451 [2069, 2100, 11801, 67176, 1158, 96, 3457547115] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2069 : certOK3 1451 [2069, 2100, 11801, 67176, 1158, 96, 3457547115] = true := ok1451_2069C.down
private def ok1451_2081C : PLift (certOK3 1451 [2081, 2096, 11733, 66022, 1158, 96, 3477581151] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2081 : certOK3 1451 [2081, 2096, 11733, 66022, 1158, 96, 3477581151] = true := ok1451_2081C.down
private def ok1451_2083C : PLift (certOK3 1451 [2083, 2095, 11722, 65832, 1158, 96, 3480920157] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2083 : certOK3 1451 [2083, 2095, 11722, 65832, 1158, 96, 3480920157] = true := ok1451_2083C.down
private def ok1451_2087C : PLift (certOK3 1451 [2087, 2094, 11699, 65454, 1158, 96, 3487598169] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2087 : certOK3 1451 [2087, 2094, 11699, 65454, 1158, 96, 3487598169] = true := ok1451_2087C.down
private def ok1451_2089C : PLift (certOK3 1451 [2089, 2093, 11688, 65267, 1158, 96, 3490937175] = true) := ⟨by decide +kernel⟩
private lemma ok1451_2089 : certOK3 1451 [2089, 2093, 11688, 65267, 1158, 96, 3490937175] = true := ok1451_2089C.down

private def window1451C : PLift (windowOK4 1451 1453 2091 [1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089] = true) := ⟨by decide +kernel⟩

private lemma chain1451 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1451,1,false)] (1451 + 2) 4 (10^21) := by
  refine linkG4 window1451C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1451_1453, boxG3 ok1451_1459, boxG3 ok1451_1471, boxG3 ok1451_1481, boxG3 ok1451_1483, boxG3 ok1451_1487, boxG3 ok1451_1489, boxG3 ok1451_1493, boxG3 ok1451_1499, boxG3 ok1451_1511, boxG3 ok1451_1523, boxG3 ok1451_1531, boxG3 ok1451_1543, boxG3 ok1451_1549, boxG3 ok1451_1553, boxG3 ok1451_1559, boxG3 ok1451_1567, boxG3 ok1451_1571, boxG3 ok1451_1579, boxG3 ok1451_1583, boxG3 ok1451_1597, boxG3 ok1451_1601, boxG3 ok1451_1607, boxG3 ok1451_1609, boxG3 ok1451_1613, boxG3 ok1451_1619, boxG3 ok1451_1621, boxG3 ok1451_1627, boxG3 ok1451_1637, boxG3 ok1451_1657, boxG3 ok1451_1663, boxG3 ok1451_1667, boxG3 ok1451_1669, boxG3 ok1451_1693, boxG3 ok1451_1697, boxG3 ok1451_1699, boxG3 ok1451_1709, boxG3 ok1451_1721, boxG3 ok1451_1723, boxG3 ok1451_1733, boxG3 ok1451_1741, boxG3 ok1451_1747, boxG3 ok1451_1753, boxG3 ok1451_1759, boxG3 ok1451_1777, boxG3 ok1451_1783, boxG3 ok1451_1787, boxG3 ok1451_1789, boxG3 ok1451_1801, boxG3 ok1451_1811, boxG3 ok1451_1823, boxG3 ok1451_1831, boxG3 ok1451_1847, boxG3 ok1451_1861, boxG3 ok1451_1867, boxG3 ok1451_1871, boxG3 ok1451_1873, boxG3 ok1451_1877, boxG3 ok1451_1879, boxG3 ok1451_1889, boxG3 ok1451_1901, boxG3 ok1451_1907, boxG3 ok1451_1913, boxG3 ok1451_1931, boxG3 ok1451_1933, boxG3 ok1451_1949, boxG3 ok1451_1951, boxG3 ok1451_1973, boxG3 ok1451_1979, boxG3 ok1451_1987, boxG3 ok1451_1993, boxG3 ok1451_1997, boxG3 ok1451_1999, boxG3 ok1451_2003, boxG3 ok1451_2011, boxG3 ok1451_2017, boxG3 ok1451_2027, boxG3 ok1451_2029, boxG3 ok1451_2039, boxG3 ok1451_2053, boxG3 ok1451_2063, boxG3 ok1451_2069, boxG3 ok1451_2081, boxG3 ok1451_2083, boxG3 ok1451_2087, boxG3 ok1451_2089]

private def ok1453_1459C : PLift (certOK3 1453 [1459, 2445, 16720, 191075, 4070, 339, 2442507675] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1459 : certOK3 1453 [1459, 2445, 16720, 191075, 4070, 339, 2442507675] = true := ok1453_1459C.down
private def ok1453_1471C : PLift (certOK3 1453 [1471, 2434, 16584, 186443, 4082, 340, 2462569287, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1471 : certOK3 1453 [1471, 2434, 16584, 186443, 4082, 340, 2462569287, 4074] = true := ok1453_1471C.down
private def ok1453_1481C : PLift (certOK3 1453 [1481, 2424, 16472, 182697, 4092, 341, 2479287297] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1481 : certOK3 1453 [1481, 2424, 16472, 182697, 4092, 341, 2479287297] = true := ok1453_1481C.down
private def ok1453_1483C : PLift (certOK3 1453 [1483, 2423, 16450, 181960, 4094, 341, 2482630899] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1483 : certOK3 1453 [1483, 2423, 16450, 181960, 4094, 341, 2482630899] = true := ok1453_1483C.down
private def ok1453_1487C : PLift (certOK3 1453 [1487, 2419, 16405, 180497, 4098, 341, 2489318103] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1487 : certOK3 1453 [1487, 2419, 16405, 180497, 4098, 341, 2489318103] = true := ok1453_1487C.down
private def ok1453_1489C : PLift (certOK3 1453 [1489, 2417, 16383, 179772, 4100, 342, 2492661705] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1489 : certOK3 1453 [1489, 2417, 16383, 179772, 4100, 342, 2492661705] = true := ok1453_1489C.down
private def ok1453_1493C : PLift (certOK3 1453 [1493, 2414, 16340, 178333, 4104, 342, 2499348909, 4098] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1493 : certOK3 1453 [1493, 2414, 16340, 178333, 4104, 342, 2499348909, 4098] = true := ok1453_1493C.down
private def ok1453_1499C : PLift (certOK3 1453 [1499, 2409, 16274, 176203, 4110, 342, 2509379715] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1499 : certOK3 1453 [1499, 2409, 16274, 176203, 4110, 342, 2509379715] = true := ok1453_1499C.down
private def ok1453_1511C : PLift (certOK3 1453 [1511, 2398, 16145, 172043, 4122, 343, 2529441327] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1511 : certOK3 1453 [1511, 2398, 16145, 172043, 4122, 343, 2529441327] = true := ok1453_1511C.down
private def ok1453_1523C : PLift (certOK3 1453 [1523, 2388, 16018, 168014, 4134, 344, 2549502939] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1523 : certOK3 1453 [1523, 2388, 16018, 168014, 4134, 344, 2549502939] = true := ok1453_1523C.down
private def ok1453_1531C : PLift (certOK3 1453 [1531, 2382, 15934, 165397, 4142, 345, 2562877347, 4134] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1531 : certOK3 1453 [1531, 2382, 15934, 165397, 4142, 345, 2562877347, 4134] = true := ok1453_1531C.down
private def ok1453_1543C : PLift (certOK3 1453 [1543, 2372, 15810, 161573, 4154, 346, 2582938959, 4146] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1543 : certOK3 1453 [1543, 2372, 15810, 161573, 4154, 346, 2582938959, 4146] = true := ok1453_1543C.down
private def ok1453_1549C : PLift (certOK3 1453 [1549, 2368, 15749, 159705, 4160, 347, 2592969765] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1549 : certOK3 1453 [1549, 2368, 15749, 159705, 4160, 347, 2592969765] = true := ok1453_1549C.down
private def ok1453_1553C : PLift (certOK3 1453 [1553, 2365, 15709, 158476, 4164, 347, 2599656969] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1553 : certOK3 1453 [1553, 2365, 15709, 158476, 4164, 347, 2599656969] = true := ok1453_1553C.down
private def ok1453_1559C : PLift (certOK3 1453 [1559, 2360, 15648, 156656, 4170, 347, 2609687775] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1559 : certOK3 1453 [1559, 2360, 15648, 156656, 4170, 347, 2609687775] = true := ok1453_1559C.down
private def ok1453_1567C : PLift (certOK3 1453 [1567, 2354, 15568, 154271, 4178, 348, 2623062183] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1567 : certOK3 1453 [1567, 2354, 15568, 154271, 4178, 348, 2623062183] = true := ok1453_1567C.down
private def ok1453_1571C : PLift (certOK3 1453 [1571, 2351, 15529, 153098, 4182, 348, 2629749387] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1571 : certOK3 1453 [1571, 2351, 15529, 153098, 4182, 348, 2629749387] = true := ok1453_1571C.down
private def ok1453_1579C : PLift (certOK3 1453 [1579, 2345, 15450, 150785, 4190, 349, 2643123795] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1579 : certOK3 1453 [1579, 2345, 15450, 150785, 4190, 349, 2643123795] = true := ok1453_1579C.down
private def ok1453_1583C : PLift (certOK3 1453 [1583, 2342, 15411, 149647, 4194, 349, 2649810999] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1583 : certOK3 1453 [1583, 2342, 15411, 149647, 4194, 349, 2649810999] = true := ok1453_1583C.down
private def ok1453_1597C : PLift (certOK3 1453 [1597, 2332, 15276, 145750, 4208, 351, 2673216213] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1597 : certOK3 1453 [1597, 2332, 15276, 145750, 4208, 351, 2673216213] = true := ok1453_1597C.down
private def ok1453_1601C : PLift (certOK3 1453 [1601, 2329, 15238, 144662, 4212, 351, 2679903417, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1601 : certOK3 1453 [1601, 2329, 15238, 144662, 4212, 351, 2679903417, 4206] = true := ok1453_1601C.down
private def ok1453_1607C : PLift (certOK3 1453 [1607, 2325, 15181, 143050, 4218, 351, 2689934223] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1607 : certOK3 1453 [1607, 2325, 15181, 143050, 4218, 351, 2689934223] = true := ok1453_1607C.down
private def ok1453_1609C : PLift (certOK3 1453 [1609, 2323, 15162, 142517, 4220, 352, 2693277825] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1609 : certOK3 1453 [1609, 2323, 15162, 142517, 4220, 352, 2693277825] = true := ok1453_1609C.down
private def ok1453_1613C : PLift (certOK3 1453 [1613, 2321, 15125, 141461, 4224, 352, 2699965029, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1613 : certOK3 1453 [1613, 2321, 15125, 141461, 4224, 352, 2699965029, 4218] = true := ok1453_1613C.down
private def ok1453_1619C : PLift (certOK3 1453 [1619, 2317, 15069, 139896, 4230, 352, 2709995835] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1619 : certOK3 1453 [1619, 2317, 15069, 139896, 4230, 352, 2709995835] = true := ok1453_1619C.down
private def ok1453_1621C : PLift (certOK3 1453 [1621, 2315, 15050, 139380, 4232, 353, 2713339437] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1621 : certOK3 1453 [1621, 2315, 15050, 139380, 4232, 353, 2713339437] = true := ok1453_1621C.down
private def ok1453_1627C : PLift (certOK3 1453 [1627, 2311, 14995, 137845, 4238, 353, 2723370243] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1627 : certOK3 1453 [1627, 2311, 14995, 137845, 4238, 353, 2723370243] = true := ok1453_1627C.down
private def ok1453_1637C : PLift (certOK3 1453 [1637, 2304, 14903, 135337, 4248, 354, 2740088253, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1637 : certOK3 1453 [1637, 2304, 14903, 135337, 4248, 354, 2740088253, 4242] = true := ok1453_1637C.down
private def ok1453_1657C : PLift (certOK3 1453 [1657, 2291, 14723, 130502, 4268, 356, 2773524273] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1657 : certOK3 1453 [1657, 2291, 14723, 130502, 4268, 356, 2773524273] = true := ok1453_1657C.down
private def ok1453_1663C : PLift (certOK3 1453 [1663, 2288, 14670, 129096, 4274, 356, 2783555079] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1663 : certOK3 1453 [1663, 2288, 14670, 129096, 4274, 356, 2783555079] = true := ok1453_1663C.down
private def ok1453_1667C : PLift (certOK3 1453 [1667, 2285, 14635, 128170, 4278, 356, 2790242283] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1667 : certOK3 1453 [1667, 2285, 14635, 128170, 4278, 356, 2790242283] = true := ok1453_1667C.down
private def ok1453_1669C : PLift (certOK3 1453 [1669, 2284, 14618, 127710, 4280, 357, 2793585885] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1669 : certOK3 1453 [1669, 2284, 14618, 127710, 4280, 357, 2793585885] = true := ok1453_1669C.down
private def ok1453_1693C : PLift (certOK3 1453 [1693, 2269, 14410, 122362, 4304, 359, 2833709109] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1693 : certOK3 1453 [1693, 2269, 14410, 122362, 4304, 359, 2833709109] = true := ok1453_1693C.down
private def ok1453_1697C : PLift (certOK3 1453 [1697, 2267, 14377, 121500, 4308, 359, 2840396313] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1697 : certOK3 1453 [1697, 2267, 14377, 121500, 4308, 359, 2840396313] = true := ok1453_1697C.down
private def ok1453_1699C : PLift (certOK3 1453 [1699, 2266, 14360, 121071, 4310, 359, 2843739915] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1699 : certOK3 1453 [1699, 2266, 14360, 121071, 4310, 359, 2843739915] = true := ok1453_1699C.down
private def ok1453_1709C : PLift (certOK3 1453 [1709, 2260, 14276, 118961, 4320, 360, 2860457925] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1709 : certOK3 1453 [1709, 2260, 14276, 118961, 4320, 360, 2860457925] = true := ok1453_1709C.down
private def ok1453_1721C : PLift (certOK3 1453 [1721, 2253, 14176, 116493, 4332, 361, 2880519537, 4326] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1721 : certOK3 1453 [1721, 2253, 14176, 116493, 4332, 361, 2880519537, 4326] = true := ok1453_1721C.down
private def ok1453_1723C : PLift (certOK3 1453 [1723, 2252, 14160, 116088, 4334, 361, 2883863139, 4326] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1723 : certOK3 1453 [1723, 2252, 14160, 116088, 4334, 361, 2883863139, 4326] = true := ok1453_1723C.down
private def ok1453_1733C : PLift (certOK3 1453 [1733, 2246, 14078, 114092, 4344, 362, 2900581149] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1733 : certOK3 1453 [1733, 2246, 14078, 114092, 4344, 362, 2900581149] = true := ok1453_1733C.down
private def ok1453_1741C : PLift (certOK3 1453 [1741, 2242, 14013, 112529, 4352, 363, 2913955557] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1741 : certOK3 1453 [1741, 2242, 14013, 112529, 4352, 363, 2913955557] = true := ok1453_1741C.down
private def ok1453_1747C : PLift (certOK3 1453 [1747, 2238, 13965, 111374, 4358, 363, 2923986363, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1747 : certOK3 1453 [1747, 2238, 13965, 111374, 4358, 363, 2923986363, 4350] = true := ok1453_1747C.down
private def ok1453_1753C : PLift (certOK3 1453 [1753, 2235, 13918, 110236, 4359, 363, 2934017169] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1753 : certOK3 1453 [1753, 2235, 13918, 110236, 4359, 363, 2934017169] = true := ok1453_1753C.down
private def ok1453_1759C : PLift (certOK3 1453 [1759, 2232, 13870, 109113, 1158, 96, 2944047975] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1759 : certOK3 1453 [1759, 2232, 13870, 109113, 1158, 96, 2944047975] = true := ok1453_1759C.down
private def ok1453_1777C : PLift (certOK3 1453 [1777, 2222, 13730, 105834, 1158, 96, 2974140393] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1777 : certOK3 1453 [1777, 2222, 13730, 105834, 1158, 96, 2974140393] = true := ok1453_1777C.down
private def ok1453_1783C : PLift (certOK3 1453 [1783, 2219, 13684, 104771, 1158, 96, 2984171199] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1783 : certOK3 1453 [1783, 2219, 13684, 104771, 1158, 96, 2984171199] = true := ok1453_1783C.down
private def ok1453_1787C : PLift (certOK3 1453 [1787, 2217, 13653, 104070, 1158, 96, 2990858403] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1787 : certOK3 1453 [1787, 2217, 13653, 104070, 1158, 96, 2990858403] = true := ok1453_1787C.down
private def ok1453_1789C : PLift (certOK3 1453 [1789, 2216, 13638, 103721, 1158, 96, 2994202005] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1789 : certOK3 1453 [1789, 2216, 13638, 103721, 1158, 96, 2994202005] = true := ok1453_1789C.down
private def ok1453_1801C : PLift (certOK3 1453 [1801, 2210, 13547, 101664, 1158, 96, 3014263617] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1801 : certOK3 1453 [1801, 2210, 13547, 101664, 1158, 96, 3014263617] = true := ok1453_1801C.down
private def ok1453_1811C : PLift (certOK3 1453 [1811, 2205, 13472, 99991, 1158, 96, 3030981627] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1811 : certOK3 1453 [1811, 2205, 13472, 99991, 1158, 96, 3030981627] = true := ok1453_1811C.down
private def ok1453_1823C : PLift (certOK3 1453 [1823, 2199, 13383, 98032, 1158, 96, 3051043239] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1823 : certOK3 1453 [1823, 2199, 13383, 98032, 1158, 96, 3051043239] = true := ok1453_1823C.down
private def ok1453_1831C : PLift (certOK3 1453 [1831, 2195, 13325, 96754, 1158, 96, 3064417647] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1831 : certOK3 1453 [1831, 2195, 13325, 96754, 1158, 96, 3064417647] = true := ok1453_1831C.down
private def ok1453_1847C : PLift (certOK3 1453 [1847, 2188, 13210, 94264, 1158, 96, 3091166463] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1847 : certOK3 1453 [1847, 2188, 13210, 94264, 1158, 96, 3091166463] = true := ok1453_1847C.down
private def ok1453_1861C : PLift (certOK3 1453 [1861, 2181, 13110, 92155, 1158, 96, 3114571677] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1861 : certOK3 1453 [1861, 2181, 13110, 92155, 1158, 96, 3114571677] = true := ok1453_1861C.down
private def ok1453_1867C : PLift (certOK3 1453 [1867, 2178, 13068, 91270, 1158, 96, 3124602483] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1867 : certOK3 1453 [1867, 2178, 13068, 91270, 1158, 96, 3124602483] = true := ok1453_1867C.down
private def ok1453_1871C : PLift (certOK3 1453 [1871, 2177, 13040, 90686, 1158, 96, 3131289687] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1871 : certOK3 1453 [1871, 2177, 13040, 90686, 1158, 96, 3131289687] = true := ok1453_1871C.down
private def ok1453_1873C : PLift (certOK3 1453 [1873, 2176, 13026, 90396, 1158, 96, 3134633289] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1873 : certOK3 1453 [1873, 2176, 13026, 90396, 1158, 96, 3134633289] = true := ok1453_1873C.down
private def ok1453_1877C : PLift (certOK3 1453 [1877, 2174, 12999, 89820, 1158, 96, 3141320493] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1877 : certOK3 1453 [1877, 2174, 12999, 89820, 1158, 96, 3141320493] = true := ok1453_1877C.down
private def ok1453_1879C : PLift (certOK3 1453 [1879, 2173, 12985, 89534, 1158, 96, 3144664095] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1879 : certOK3 1453 [1879, 2173, 12985, 89534, 1158, 96, 3144664095] = true := ok1453_1879C.down
private def ok1453_1889C : PLift (certOK3 1453 [1889, 2169, 12916, 88121, 1158, 96, 3161382105] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1889 : certOK3 1453 [1889, 2169, 12916, 88121, 1158, 96, 3161382105] = true := ok1453_1889C.down
private def ok1453_1901C : PLift (certOK3 1453 [1901, 2163, 12835, 86465, 1158, 96, 3181443717] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1901 : certOK3 1453 [1901, 2163, 12835, 86465, 1158, 96, 3181443717] = true := ok1453_1901C.down
private def ok1453_1907C : PLift (certOK3 1453 [1907, 2161, 12794, 85652, 1158, 96, 3191474523] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1907 : certOK3 1453 [1907, 2161, 12794, 85652, 1158, 96, 3191474523] = true := ok1453_1907C.down
private def ok1453_1913C : PLift (certOK3 1453 [1913, 2158, 12754, 84849, 1158, 96, 3201505329] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1913 : certOK3 1453 [1913, 2158, 12754, 84849, 1158, 96, 3201505329] = true := ok1453_1913C.down
private def ok1453_1931C : PLift (certOK3 1453 [1931, 2151, 12635, 82501, 1158, 96, 3231597747] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1931 : certOK3 1453 [1931, 2151, 12635, 82501, 1158, 96, 3231597747] = true := ok1453_1931C.down
private def ok1453_1933C : PLift (certOK3 1453 [1933, 2150, 12622, 82246, 1158, 96, 3234941349] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1933 : certOK3 1453 [1933, 2150, 12622, 82246, 1158, 96, 3234941349] = true := ok1453_1933C.down
private def ok1453_1949C : PLift (certOK3 1453 [1949, 2143, 12519, 80239, 1158, 96, 3261690165] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1949 : certOK3 1453 [1949, 2143, 12519, 80239, 1158, 96, 3261690165] = true := ok1453_1949C.down
private def ok1453_1951C : PLift (certOK3 1453 [1951, 2142, 12506, 79992, 1158, 96, 3265033767] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1951 : certOK3 1453 [1951, 2142, 12506, 79992, 1158, 96, 3265033767] = true := ok1453_1951C.down
private def ok1453_1973C : PLift (certOK3 1453 [1973, 2134, 12366, 77349, 1158, 96, 3301813389] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1973 : certOK3 1453 [1973, 2134, 12366, 77349, 1158, 96, 3301813389] = true := ok1453_1973C.down
private def ok1453_1979C : PLift (certOK3 1453 [1979, 2131, 12329, 76648, 1158, 96, 3311844195] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1979 : certOK3 1453 [1979, 2131, 12329, 76648, 1158, 96, 3311844195] = true := ok1453_1979C.down
private def ok1453_1987C : PLift (certOK3 1453 [1987, 2128, 12279, 75727, 1158, 96, 3325218603] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1987 : certOK3 1453 [1987, 2128, 12279, 75727, 1158, 96, 3325218603] = true := ok1453_1987C.down
private def ok1453_1993C : PLift (certOK3 1453 [1993, 2126, 12242, 75046, 1158, 96, 3335249409] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1993 : certOK3 1453 [1993, 2126, 12242, 75046, 1158, 96, 3335249409] = true := ok1453_1993C.down
private def ok1453_1997C : PLift (certOK3 1453 [1997, 2124, 12218, 74596, 1158, 96, 3341936613] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1997 : certOK3 1453 [1997, 2124, 12218, 74596, 1158, 96, 3341936613] = true := ok1453_1997C.down
private def ok1453_1999C : PLift (certOK3 1453 [1999, 2124, 12206, 74373, 1158, 96, 3345280215] = true) := ⟨by decide +kernel⟩
private lemma ok1453_1999 : certOK3 1453 [1999, 2124, 12206, 74373, 1158, 96, 3345280215] = true := ok1453_1999C.down
private def ok1453_2003C : PLift (certOK3 1453 [2003, 2122, 12181, 73929, 1158, 96, 3351967419] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2003 : certOK3 1453 [2003, 2122, 12181, 73929, 1158, 96, 3351967419] = true := ok1453_2003C.down
private def ok1453_2011C : PLift (certOK3 1453 [2011, 2119, 12133, 73051, 1158, 96, 3365341827] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2011 : certOK3 1453 [2011, 2119, 12133, 73051, 1158, 96, 3365341827] = true := ok1453_2011C.down
private def ok1453_2017C : PLift (certOK3 1453 [2017, 2117, 12097, 72401, 1158, 96, 3375372633] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2017 : certOK3 1453 [2017, 2117, 12097, 72401, 1158, 96, 3375372633] = true := ok1453_2017C.down
private def ok1453_2027C : PLift (certOK3 1453 [2027, 2113, 12037, 71336, 1158, 96, 3392090643] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2027 : certOK3 1453 [2027, 2113, 12037, 71336, 1158, 96, 3392090643] = true := ok1453_2027C.down
private def ok1453_2029C : PLift (certOK3 1453 [2029, 2113, 12025, 71126, 1158, 96, 3395434245] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2029 : certOK3 1453 [2029, 2113, 12025, 71126, 1158, 96, 3395434245] = true := ok1453_2029C.down
private def ok1453_2039C : PLift (certOK3 1453 [2039, 2109, 11966, 70085, 1158, 96, 3412152255] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2039 : certOK3 1453 [2039, 2109, 11966, 70085, 1158, 96, 3412152255] = true := ok1453_2039C.down
private def ok1453_2053C : PLift (certOK3 1453 [2053, 2104, 11885, 68663, 1158, 96, 3435557469] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2053 : certOK3 1453 [2053, 2104, 11885, 68663, 1158, 96, 3435557469] = true := ok1453_2053C.down
private def ok1453_2063C : PLift (certOK3 1453 [2063, 2101, 11827, 67670, 1158, 96, 3452275479] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2063 : certOK3 1453 [2063, 2101, 11827, 67670, 1158, 96, 3452275479] = true := ok1453_2063C.down
private def ok1453_2069C : PLift (certOK3 1453 [2069, 2099, 11793, 67084, 1158, 96, 3462306285] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2069 : certOK3 1453 [2069, 2099, 11793, 67084, 1158, 96, 3462306285] = true := ok1453_2069C.down
private def ok1453_2081C : PLift (certOK3 1453 [2081, 2094, 11725, 65931, 1158, 96, 3482367897] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2081 : certOK3 1453 [2081, 2094, 11725, 65931, 1158, 96, 3482367897] = true := ok1453_2081C.down
private def ok1453_2083C : PLift (certOK3 1453 [2083, 2094, 11714, 65741, 1158, 96, 3485711499] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2083 : certOK3 1453 [2083, 2094, 11714, 65741, 1158, 96, 3485711499] = true := ok1453_2083C.down
private def ok1453_2087C : PLift (certOK3 1453 [2087, 2092, 11691, 65364, 1158, 96, 3492398703] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2087 : certOK3 1453 [2087, 2092, 11691, 65364, 1158, 96, 3492398703] = true := ok1453_2087C.down
private def ok1453_2089C : PLift (certOK3 1453 [2089, 2092, 11680, 65177, 1158, 96, 3495742305] = true) := ⟨by decide +kernel⟩
private lemma ok1453_2089 : certOK3 1453 [2089, 2092, 11680, 65177, 1158, 96, 3495742305] = true := ok1453_2089C.down

private def window1453C : PLift (windowOK4 1453 1455 2090 [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089] = true) := ⟨by decide +kernel⟩

private lemma chain1453 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1453,1,false)] (1453 + 2) 4 (10^21) := by
  refine linkG4 window1453C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1453_1459, boxG3 ok1453_1471, boxG3 ok1453_1481, boxG3 ok1453_1483, boxG3 ok1453_1487, boxG3 ok1453_1489, boxG3 ok1453_1493, boxG3 ok1453_1499, boxG3 ok1453_1511, boxG3 ok1453_1523, boxG3 ok1453_1531, boxG3 ok1453_1543, boxG3 ok1453_1549, boxG3 ok1453_1553, boxG3 ok1453_1559, boxG3 ok1453_1567, boxG3 ok1453_1571, boxG3 ok1453_1579, boxG3 ok1453_1583, boxG3 ok1453_1597, boxG3 ok1453_1601, boxG3 ok1453_1607, boxG3 ok1453_1609, boxG3 ok1453_1613, boxG3 ok1453_1619, boxG3 ok1453_1621, boxG3 ok1453_1627, boxG3 ok1453_1637, boxG3 ok1453_1657, boxG3 ok1453_1663, boxG3 ok1453_1667, boxG3 ok1453_1669, boxG3 ok1453_1693, boxG3 ok1453_1697, boxG3 ok1453_1699, boxG3 ok1453_1709, boxG3 ok1453_1721, boxG3 ok1453_1723, boxG3 ok1453_1733, boxG3 ok1453_1741, boxG3 ok1453_1747, boxG3 ok1453_1753, boxG3 ok1453_1759, boxG3 ok1453_1777, boxG3 ok1453_1783, boxG3 ok1453_1787, boxG3 ok1453_1789, boxG3 ok1453_1801, boxG3 ok1453_1811, boxG3 ok1453_1823, boxG3 ok1453_1831, boxG3 ok1453_1847, boxG3 ok1453_1861, boxG3 ok1453_1867, boxG3 ok1453_1871, boxG3 ok1453_1873, boxG3 ok1453_1877, boxG3 ok1453_1879, boxG3 ok1453_1889, boxG3 ok1453_1901, boxG3 ok1453_1907, boxG3 ok1453_1913, boxG3 ok1453_1931, boxG3 ok1453_1933, boxG3 ok1453_1949, boxG3 ok1453_1951, boxG3 ok1453_1973, boxG3 ok1453_1979, boxG3 ok1453_1987, boxG3 ok1453_1993, boxG3 ok1453_1997, boxG3 ok1453_1999, boxG3 ok1453_2003, boxG3 ok1453_2011, boxG3 ok1453_2017, boxG3 ok1453_2027, boxG3 ok1453_2029, boxG3 ok1453_2039, boxG3 ok1453_2053, boxG3 ok1453_2063, boxG3 ok1453_2069, boxG3 ok1453_2081, boxG3 ok1453_2083, boxG3 ok1453_2087, boxG3 ok1453_2089]

private def ok1459_1471C : PLift (certOK3 1459 [1471, 2428, 16550, 185676, 4088, 341, 2472724185] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1471 : certOK3 1459 [1471, 2428, 16550, 185676, 4088, 341, 2472724185] = true := ok1459_1471C.down
private def ok1459_1481C : PLift (certOK3 1459 [1481, 2419, 16438, 181945, 4098, 341, 2489511135] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1481 : certOK3 1459 [1481, 2419, 16438, 181945, 4098, 341, 2489511135] = true := ok1459_1481C.down
private def ok1459_1483C : PLift (certOK3 1459 [1483, 2417, 16416, 181211, 4100, 342, 2492868525] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1483 : certOK3 1459 [1483, 2417, 16416, 181211, 4100, 342, 2492868525] = true := ok1459_1483C.down
private def ok1459_1487C : PLift (certOK3 1459 [1487, 2414, 16372, 179755, 4104, 342, 2499583305] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1487 : certOK3 1459 [1487, 2414, 16372, 179755, 4104, 342, 2499583305] = true := ok1459_1487C.down
private def ok1459_1489C : PLift (certOK3 1459 [1489, 2412, 16350, 179032, 4106, 342, 2502940695] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1489 : certOK3 1459 [1489, 2412, 16350, 179032, 4106, 342, 2502940695] = true := ok1459_1489C.down
private def ok1459_1493C : PLift (certOK3 1459 [1493, 2408, 16306, 177599, 4110, 342, 2509655475] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1493 : certOK3 1459 [1493, 2408, 16306, 177599, 4110, 342, 2509655475] = true := ok1459_1493C.down
private def ok1459_1499C : PLift (certOK3 1459 [1499, 2403, 16241, 175478, 4116, 343, 2519727645, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1499 : certOK3 1459 [1499, 2403, 16241, 175478, 4116, 343, 2519727645, 4110] = true := ok1459_1499C.down
private def ok1459_1511C : PLift (certOK3 1459 [1511, 2393, 16112, 171336, 4128, 344, 2539871985] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1511 : certOK3 1459 [1511, 2393, 16112, 171336, 4128, 344, 2539871985] = true := ok1459_1511C.down
private def ok1459_1523C : PLift (certOK3 1459 [1523, 2383, 15985, 167323, 4140, 345, 2560016325] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1523 : certOK3 1459 [1523, 2383, 15985, 167323, 4140, 345, 2560016325] = true := ok1459_1523C.down
private def ok1459_1531C : PLift (certOK3 1459 [1531, 2377, 15901, 164717, 4148, 346, 2573445885] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1531 : certOK3 1459 [1531, 2377, 15901, 164717, 4148, 346, 2573445885] = true := ok1459_1531C.down
private def ok1459_1543C : PLift (certOK3 1459 [1543, 2367, 15778, 160909, 4160, 347, 2593590225] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1543 : certOK3 1459 [1543, 2367, 15778, 160909, 4160, 347, 2593590225] = true := ok1459_1543C.down
private def ok1459_1549C : PLift (certOK3 1459 [1549, 2362, 15717, 159048, 4166, 347, 2603662395] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1549 : certOK3 1459 [1549, 2362, 15717, 159048, 4166, 347, 2603662395] = true := ok1459_1549C.down
private def ok1459_1553C : PLift (certOK3 1459 [1553, 2359, 15676, 157824, 4170, 347, 2610377175] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1553 : certOK3 1459 [1553, 2359, 15676, 157824, 4170, 347, 2610377175] = true := ok1459_1553C.down
private def ok1459_1559C : PLift (certOK3 1459 [1559, 2355, 15616, 156011, 4176, 348, 2620449345, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1559 : certOK3 1459 [1559, 2355, 15616, 156011, 4176, 348, 2620449345, 4170] = true := ok1459_1559C.down
private def ok1459_1567C : PLift (certOK3 1459 [1567, 2349, 15536, 153637, 4184, 349, 2633878905] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1567 : certOK3 1459 [1567, 2349, 15536, 153637, 4184, 349, 2633878905] = true := ok1459_1567C.down
private def ok1459_1571C : PLift (certOK3 1459 [1571, 2346, 15497, 152468, 4188, 349, 2640593685] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1571 : certOK3 1459 [1571, 2346, 15497, 152468, 4188, 349, 2640593685] = true := ok1459_1571C.down
private def ok1459_1579C : PLift (certOK3 1459 [1579, 2340, 15418, 150165, 4196, 350, 2654023245] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1579 : certOK3 1459 [1579, 2340, 15418, 150165, 4196, 350, 2654023245] = true := ok1459_1579C.down
private def ok1459_1583C : PLift (certOK3 1459 [1583, 2337, 15379, 149031, 4200, 350, 2660738025] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1583 : certOK3 1459 [1583, 2337, 15379, 149031, 4200, 350, 2660738025] = true := ok1459_1583C.down
private def ok1459_1597C : PLift (certOK3 1459 [1597, 2327, 15245, 145151, 4214, 351, 2684239755] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1597 : certOK3 1459 [1597, 2327, 15245, 145151, 4214, 351, 2684239755] = true := ok1459_1597C.down
private def ok1459_1601C : PLift (certOK3 1459 [1601, 2324, 15207, 144067, 4218, 351, 2690954535] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1601 : certOK3 1459 [1601, 2324, 15207, 144067, 4218, 351, 2690954535] = true := ok1459_1601C.down
private def ok1459_1607C : PLift (certOK3 1459 [1607, 2320, 15150, 142461, 4224, 352, 2701026705] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1607 : certOK3 1459 [1607, 2320, 15150, 142461, 4224, 352, 2701026705] = true := ok1459_1607C.down
private def ok1459_1609C : PLift (certOK3 1459 [1609, 2318, 15131, 141931, 4226, 352, 2704384095] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1609 : certOK3 1459 [1609, 2318, 15131, 141931, 4226, 352, 2704384095] = true := ok1459_1609C.down
private def ok1459_1613C : PLift (certOK3 1459 [1613, 2316, 15094, 140879, 4230, 352, 2711098875] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1613 : certOK3 1459 [1613, 2316, 15094, 140879, 4230, 352, 2711098875] = true := ok1459_1613C.down
private def ok1459_1619C : PLift (certOK3 1459 [1619, 2312, 15038, 139321, 4236, 353, 2721171045] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1619 : certOK3 1459 [1619, 2312, 15038, 139321, 4236, 353, 2721171045] = true := ok1459_1619C.down
private def ok1459_1621C : PLift (certOK3 1459 [1621, 2310, 15019, 138806, 4238, 353, 2724528435] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1621 : certOK3 1459 [1621, 2310, 15019, 138806, 4238, 353, 2724528435] = true := ok1459_1621C.down
private def ok1459_1627C : PLift (certOK3 1459 [1627, 2306, 14964, 137278, 4244, 354, 2734600605] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1627 : certOK3 1459 [1627, 2306, 14964, 137278, 4244, 354, 2734600605] = true := ok1459_1627C.down
private def ok1459_1637C : PLift (certOK3 1459 [1637, 2299, 14872, 134781, 4254, 354, 2751387555] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1637 : certOK3 1459 [1637, 2299, 14872, 134781, 4254, 354, 2751387555] = true := ok1459_1637C.down
private def ok1459_1657C : PLift (certOK3 1459 [1657, 2287, 14693, 129965, 4274, 356, 2784961455] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1657 : certOK3 1459 [1657, 2287, 14693, 129965, 4274, 356, 2784961455] = true := ok1459_1657C.down
private def ok1459_1663C : PLift (certOK3 1459 [1663, 2283, 14640, 128565, 4280, 357, 2795033625] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1663 : certOK3 1459 [1663, 2283, 14640, 128565, 4280, 357, 2795033625] = true := ok1459_1663C.down
private def ok1459_1667C : PLift (certOK3 1459 [1667, 2280, 14605, 127643, 4284, 357, 2801748405] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1667 : certOK3 1459 [1667, 2280, 14605, 127643, 4284, 357, 2801748405] = true := ok1459_1667C.down
private def ok1459_1669C : PLift (certOK3 1459 [1669, 2279, 14587, 127185, 4286, 357, 2805105795] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1669 : certOK3 1459 [1669, 2279, 14587, 127185, 4286, 357, 2805105795] = true := ok1459_1669C.down
private def ok1459_1693C : PLift (certOK3 1459 [1693, 2264, 14381, 121859, 4310, 359, 2845394475] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1693 : certOK3 1459 [1693, 2264, 14381, 121859, 4310, 359, 2845394475] = true := ok1459_1693C.down
private def ok1459_1697C : PLift (certOK3 1459 [1697, 2262, 14347, 121000, 4314, 359, 2852109255] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1697 : certOK3 1459 [1697, 2262, 14347, 121000, 4314, 359, 2852109255] = true := ok1459_1697C.down
private def ok1459_1699C : PLift (certOK3 1459 [1699, 2261, 14330, 120574, 4316, 360, 2855466645] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1699 : certOK3 1459 [1699, 2261, 14330, 120574, 4316, 360, 2855466645] = true := ok1459_1699C.down
private def ok1459_1709C : PLift (certOK3 1459 [1709, 2255, 14246, 118472, 4326, 360, 2872253595] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1709 : certOK3 1459 [1709, 2255, 14246, 118472, 4326, 360, 2872253595] = true := ok1459_1709C.down
private def ok1459_1721C : PLift (certOK3 1459 [1721, 2248, 14147, 116014, 4338, 361, 2892397935] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1721 : certOK3 1459 [1721, 2248, 14147, 116014, 4338, 361, 2892397935] = true := ok1459_1721C.down
private def ok1459_1723C : PLift (certOK3 1459 [1723, 2247, 14131, 115611, 4340, 362, 2895755325] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1723 : certOK3 1459 [1723, 2247, 14131, 115611, 4340, 362, 2895755325] = true := ok1459_1723C.down
private def ok1459_1733C : PLift (certOK3 1459 [1733, 2241, 14049, 113623, 4350, 362, 2912542275] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1733 : certOK3 1459 [1733, 2241, 14049, 113623, 4350, 362, 2912542275] = true := ok1459_1733C.down
private def ok1459_1741C : PLift (certOK3 1459 [1741, 2237, 13985, 112066, 4358, 363, 2925971835, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1741 : certOK3 1459 [1741, 2237, 13985, 112066, 4358, 363, 2925971835, 4350] = true := ok1459_1741C.down
private def ok1459_1747C : PLift (certOK3 1459 [1747, 2234, 13937, 110916, 4364, 364, 2936044005] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1747 : certOK3 1459 [1747, 2234, 13937, 110916, 4364, 364, 2936044005] = true := ok1459_1747C.down
private def ok1459_1753C : PLift (certOK3 1459 [1753, 2230, 13889, 109783, 4370, 364, 2946116175] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1753 : certOK3 1459 [1753, 2230, 13889, 109783, 4370, 364, 2946116175] = true := ok1459_1753C.down
private def ok1459_1759C : PLift (certOK3 1459 [1759, 2227, 13842, 108664, 4376, 365, 2956188345] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1759 : certOK3 1459 [1759, 2227, 13842, 108664, 4376, 365, 2956188345] = true := ok1459_1759C.down
private def ok1459_1777C : PLift (certOK3 1459 [1777, 2218, 13701, 105399, 1158, 96, 2986404855] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1777 : certOK3 1459 [1777, 2218, 13701, 105399, 1158, 96, 2986404855] = true := ok1459_1777C.down
private def ok1459_1783C : PLift (certOK3 1459 [1783, 2214, 13655, 104340, 1158, 96, 2996477025] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1783 : certOK3 1459 [1783, 2214, 13655, 104340, 1158, 96, 2996477025] = true := ok1459_1783C.down
private def ok1459_1787C : PLift (certOK3 1459 [1787, 2212, 13625, 103642, 1158, 96, 3003191805] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1787 : certOK3 1459 [1787, 2212, 13625, 103642, 1158, 96, 3003191805] = true := ok1459_1787C.down
private def ok1459_1789C : PLift (certOK3 1459 [1789, 2211, 13610, 103295, 1158, 96, 3006549195] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1789 : certOK3 1459 [1789, 2211, 13610, 103295, 1158, 96, 3006549195] = true := ok1459_1789C.down
private def ok1459_1801C : PLift (certOK3 1459 [1801, 2205, 13519, 101246, 1158, 96, 3026693535] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1801 : certOK3 1459 [1801, 2205, 13519, 101246, 1158, 96, 3026693535] = true := ok1459_1801C.down
private def ok1459_1811C : PLift (certOK3 1459 [1811, 2200, 13444, 99580, 1158, 96, 3043480485] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1811 : certOK3 1459 [1811, 2200, 13444, 99580, 1158, 96, 3043480485] = true := ok1459_1811C.down
private def ok1459_1823C : PLift (certOK3 1459 [1823, 2194, 13356, 97629, 1158, 96, 3063624825] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1823 : certOK3 1459 [1823, 2194, 13356, 97629, 1158, 96, 3063624825] = true := ok1459_1823C.down
private def ok1459_1831C : PLift (certOK3 1459 [1831, 2191, 13298, 96356, 1158, 96, 3077054385] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1831 : certOK3 1459 [1831, 2191, 13298, 96356, 1158, 96, 3077054385] = true := ok1459_1831C.down
private def ok1459_1847C : PLift (certOK3 1459 [1847, 2183, 13182, 93876, 1158, 96, 3103913505] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1847 : certOK3 1459 [1847, 2183, 13182, 93876, 1158, 96, 3103913505] = true := ok1459_1847C.down
private def ok1459_1861C : PLift (certOK3 1459 [1861, 2177, 13083, 91776, 1158, 96, 3127415235] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1861 : certOK3 1459 [1861, 2177, 13083, 91776, 1158, 96, 3127415235] = true := ok1459_1861C.down
private def ok1459_1867C : PLift (certOK3 1459 [1867, 2174, 13041, 90895, 1158, 96, 3137487405] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1867 : certOK3 1459 [1867, 2174, 13041, 90895, 1158, 96, 3137487405] = true := ok1459_1867C.down
private def ok1459_1871C : PLift (certOK3 1459 [1871, 2172, 13013, 90313, 1158, 96, 3144202185] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1871 : certOK3 1459 [1871, 2172, 13013, 90313, 1158, 96, 3144202185] = true := ok1459_1871C.down
private def ok1459_1873C : PLift (certOK3 1459 [1873, 2171, 13000, 90025, 1158, 96, 3147559575] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1873 : certOK3 1459 [1873, 2171, 13000, 90025, 1158, 96, 3147559575] = true := ok1459_1873C.down
private def ok1459_1877C : PLift (certOK3 1459 [1877, 2169, 12972, 89451, 1158, 96, 3154274355] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1877 : certOK3 1459 [1877, 2169, 12972, 89451, 1158, 96, 3154274355] = true := ok1459_1877C.down
private def ok1459_1879C : PLift (certOK3 1459 [1879, 2169, 12958, 89166, 1158, 96, 3157631745] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1879 : certOK3 1459 [1879, 2169, 12958, 89166, 1158, 96, 3157631745] = true := ok1459_1879C.down
private def ok1459_1889C : PLift (certOK3 1459 [1889, 2164, 12890, 87759, 1158, 96, 3174418695] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1889 : certOK3 1459 [1889, 2164, 12890, 87759, 1158, 96, 3174418695] = true := ok1459_1889C.down
private def ok1459_1901C : PLift (certOK3 1459 [1901, 2159, 12808, 86109, 1158, 96, 3194563035] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1901 : certOK3 1459 [1901, 2159, 12808, 86109, 1158, 96, 3194563035] = true := ok1459_1901C.down
private def ok1459_1907C : PLift (certOK3 1459 [1907, 2156, 12768, 85300, 1158, 96, 3204635205] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1907 : certOK3 1459 [1907, 2156, 12768, 85300, 1158, 96, 3204635205] = true := ok1459_1907C.down
private def ok1459_1913C : PLift (certOK3 1459 [1913, 2154, 12728, 84501, 1158, 96, 3214707375] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1913 : certOK3 1459 [1913, 2154, 12728, 84501, 1158, 96, 3214707375] = true := ok1459_1913C.down
private def ok1459_1931C : PLift (certOK3 1459 [1931, 2146, 12609, 82162, 1158, 96, 3244923885] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1931 : certOK3 1459 [1931, 2146, 12609, 82162, 1158, 96, 3244923885] = true := ok1459_1931C.down
private def ok1459_1933C : PLift (certOK3 1459 [1933, 2145, 12596, 81907, 1158, 96, 3248281275] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1933 : certOK3 1459 [1933, 2145, 12596, 81907, 1158, 96, 3248281275] = true := ok1459_1933C.down
private def ok1459_1949C : PLift (certOK3 1459 [1949, 2139, 12493, 79909, 1158, 96, 3275140395] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1949 : certOK3 1459 [1949, 2139, 12493, 79909, 1158, 96, 3275140395] = true := ok1459_1949C.down
private def ok1459_1951C : PLift (certOK3 1459 [1951, 2138, 12480, 79663, 1158, 96, 3278497785] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1951 : certOK3 1459 [1951, 2138, 12480, 79663, 1158, 96, 3278497785] = true := ok1459_1951C.down
private def ok1459_1973C : PLift (certOK3 1459 [1973, 2129, 12341, 77031, 1158, 96, 3315429075] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1973 : certOK3 1459 [1973, 2129, 12341, 77031, 1158, 96, 3315429075] = true := ok1459_1973C.down
private def ok1459_1979C : PLift (certOK3 1459 [1979, 2127, 12304, 76333, 1158, 96, 3325501245] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1979 : certOK3 1459 [1979, 2127, 12304, 76333, 1158, 96, 3325501245] = true := ok1459_1979C.down
private def ok1459_1987C : PLift (certOK3 1459 [1987, 2124, 12254, 75416, 1158, 96, 3338930805] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1987 : certOK3 1459 [1987, 2124, 12254, 75416, 1158, 96, 3338930805] = true := ok1459_1987C.down
private def ok1459_1993C : PLift (certOK3 1459 [1993, 2122, 12217, 74737, 1158, 96, 3349002975] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1993 : certOK3 1459 [1993, 2122, 12217, 74737, 1158, 96, 3349002975] = true := ok1459_1993C.down
private def ok1459_1997C : PLift (certOK3 1459 [1997, 2120, 12193, 74290, 1158, 96, 3355717755] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1997 : certOK3 1459 [1997, 2120, 12193, 74290, 1158, 96, 3355717755] = true := ok1459_1997C.down
private def ok1459_1999C : PLift (certOK3 1459 [1999, 2119, 12181, 74067, 1158, 96, 3359075145] = true) := ⟨by decide +kernel⟩
private lemma ok1459_1999 : certOK3 1459 [1999, 2119, 12181, 74067, 1158, 96, 3359075145] = true := ok1459_1999C.down
private def ok1459_2003C : PLift (certOK3 1459 [2003, 2118, 12156, 73625, 1158, 96, 3365789925] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2003 : certOK3 1459 [2003, 2118, 12156, 73625, 1158, 96, 3365789925] = true := ok1459_2003C.down
private def ok1459_2011C : PLift (certOK3 1459 [2011, 2115, 12108, 72750, 1158, 96, 3379219485] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2011 : certOK3 1459 [2011, 2115, 12108, 72750, 1158, 96, 3379219485] = true := ok1459_2011C.down
private def ok1459_2017C : PLift (certOK3 1459 [2017, 2113, 12072, 72104, 1158, 96, 3389291655] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2017 : certOK3 1459 [2017, 2113, 12072, 72104, 1158, 96, 3389291655] = true := ok1459_2017C.down
private def ok1459_2027C : PLift (certOK3 1459 [2027, 2109, 12012, 71043, 1158, 96, 3406078605] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2027 : certOK3 1459 [2027, 2109, 12012, 71043, 1158, 96, 3406078605] = true := ok1459_2027C.down
private def ok1459_2029C : PLift (certOK3 1459 [2029, 2108, 12001, 70833, 1158, 96, 3409435995] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2029 : certOK3 1459 [2029, 2108, 12001, 70833, 1158, 96, 3409435995] = true := ok1459_2029C.down
private def ok1459_2039C : PLift (certOK3 1459 [2039, 2105, 11942, 69797, 1158, 96, 3426222945] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2039 : certOK3 1459 [2039, 2105, 11942, 69797, 1158, 96, 3426222945] = true := ok1459_2039C.down
private def ok1459_2053C : PLift (certOK3 1459 [2053, 2100, 11860, 68380, 1158, 96, 3449724675] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2053 : certOK3 1459 [2053, 2100, 11860, 68380, 1158, 96, 3449724675] = true := ok1459_2053C.down
private def ok1459_2063C : PLift (certOK3 1459 [2063, 2096, 11803, 67392, 1158, 96, 3466511625] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2063 : certOK3 1459 [2063, 2096, 11803, 67392, 1158, 96, 3466511625] = true := ok1459_2063C.down
private def ok1459_2069C : PLift (certOK3 1459 [2069, 2094, 11769, 66808, 1158, 96, 3476583795] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2069 : certOK3 1459 [2069, 2094, 11769, 66808, 1158, 96, 3476583795] = true := ok1459_2069C.down
private def ok1459_2081C : PLift (certOK3 1459 [2081, 2090, 11701, 65660, 1158, 96, 3496728135] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2081 : certOK3 1459 [2081, 2090, 11701, 65660, 1158, 96, 3496728135] = true := ok1459_2081C.down
private def ok1459_2083C : PLift (certOK3 1459 [2083, 2090, 11690, 65471, 1158, 96, 3500085525] = true) := ⟨by decide +kernel⟩
private lemma ok1459_2083 : certOK3 1459 [2083, 2090, 11690, 65471, 1158, 96, 3500085525] = true := ok1459_2083C.down

private def window1459C : PLift (windowOK4 1459 1461 2087 [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083] = true) := ⟨by decide +kernel⟩

private lemma chain1459 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1459,1,false)] (1459 + 2) 4 (10^21) := by
  refine linkG4 window1459C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1459_1471, boxG3 ok1459_1481, boxG3 ok1459_1483, boxG3 ok1459_1487, boxG3 ok1459_1489, boxG3 ok1459_1493, boxG3 ok1459_1499, boxG3 ok1459_1511, boxG3 ok1459_1523, boxG3 ok1459_1531, boxG3 ok1459_1543, boxG3 ok1459_1549, boxG3 ok1459_1553, boxG3 ok1459_1559, boxG3 ok1459_1567, boxG3 ok1459_1571, boxG3 ok1459_1579, boxG3 ok1459_1583, boxG3 ok1459_1597, boxG3 ok1459_1601, boxG3 ok1459_1607, boxG3 ok1459_1609, boxG3 ok1459_1613, boxG3 ok1459_1619, boxG3 ok1459_1621, boxG3 ok1459_1627, boxG3 ok1459_1637, boxG3 ok1459_1657, boxG3 ok1459_1663, boxG3 ok1459_1667, boxG3 ok1459_1669, boxG3 ok1459_1693, boxG3 ok1459_1697, boxG3 ok1459_1699, boxG3 ok1459_1709, boxG3 ok1459_1721, boxG3 ok1459_1723, boxG3 ok1459_1733, boxG3 ok1459_1741, boxG3 ok1459_1747, boxG3 ok1459_1753, boxG3 ok1459_1759, boxG3 ok1459_1777, boxG3 ok1459_1783, boxG3 ok1459_1787, boxG3 ok1459_1789, boxG3 ok1459_1801, boxG3 ok1459_1811, boxG3 ok1459_1823, boxG3 ok1459_1831, boxG3 ok1459_1847, boxG3 ok1459_1861, boxG3 ok1459_1867, boxG3 ok1459_1871, boxG3 ok1459_1873, boxG3 ok1459_1877, boxG3 ok1459_1879, boxG3 ok1459_1889, boxG3 ok1459_1901, boxG3 ok1459_1907, boxG3 ok1459_1913, boxG3 ok1459_1931, boxG3 ok1459_1933, boxG3 ok1459_1949, boxG3 ok1459_1951, boxG3 ok1459_1973, boxG3 ok1459_1979, boxG3 ok1459_1987, boxG3 ok1459_1993, boxG3 ok1459_1997, boxG3 ok1459_1999, boxG3 ok1459_2003, boxG3 ok1459_2011, boxG3 ok1459_2017, boxG3 ok1459_2027, boxG3 ok1459_2029, boxG3 ok1459_2039, boxG3 ok1459_2053, boxG3 ok1459_2063, boxG3 ok1459_2069, boxG3 ok1459_2081, boxG3 ok1459_2083]

private def ok1471_1481C : PLift (certOK3 1471 [1481, 2408, 16371, 180461, 4110, 342, 2509958811] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1481 : certOK3 1471 [1481, 2408, 16371, 180461, 4110, 342, 2509958811] = true := ok1471_1481C.down
private def ok1471_1483C : PLift (certOK3 1471 [1483, 2406, 16349, 179733, 4112, 343, 2513343777] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1483 : certOK3 1471 [1483, 2406, 16349, 179733, 4112, 343, 2513343777] = true := ok1471_1483C.down
private def ok1471_1487C : PLift (certOK3 1471 [1487, 2403, 16305, 178288, 4116, 343, 2520113709, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1487 : certOK3 1471 [1487, 2403, 16305, 178288, 4116, 343, 2520113709, 4110] = true := ok1471_1487C.down
private def ok1471_1489C : PLift (certOK3 1471 [1489, 2401, 16283, 177572, 4118, 343, 2523498675, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1489 : certOK3 1471 [1489, 2401, 16283, 177572, 4118, 343, 2523498675, 4110] = true := ok1471_1489C.down
private def ok1471_1493C : PLift (certOK3 1471 [1493, 2398, 16239, 176150, 4122, 343, 2530268607] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1493 : certOK3 1471 [1493, 2398, 16239, 176150, 4122, 343, 2530268607] = true := ok1471_1493C.down
private def ok1471_1499C : PLift (certOK3 1471 [1499, 2392, 16174, 174046, 4128, 344, 2540423505] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1499 : certOK3 1471 [1499, 2392, 16174, 174046, 4128, 344, 2540423505] = true := ok1471_1499C.down
private def ok1471_1511C : PLift (certOK3 1471 [1511, 2382, 16046, 169938, 4140, 345, 2560733301] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1511 : certOK3 1471 [1511, 2382, 16046, 169938, 4140, 345, 2560733301] = true := ok1471_1511C.down
private def ok1471_1523C : PLift (certOK3 1471 [1523, 2373, 15920, 165958, 4152, 346, 2581043097, 4146] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1523 : certOK3 1471 [1523, 2373, 15920, 165958, 4152, 346, 2581043097, 4146] = true := ok1471_1523C.down
private def ok1471_1531C : PLift (certOK3 1471 [1531, 2366, 15836, 163373, 4160, 347, 2594582961] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1531 : certOK3 1471 [1531, 2366, 15836, 163373, 4160, 347, 2594582961] = true := ok1471_1531C.down
private def ok1471_1543C : PLift (certOK3 1471 [1543, 2357, 15713, 159596, 4172, 348, 2614892757] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1543 : certOK3 1471 [1543, 2357, 15713, 159596, 4172, 348, 2614892757] = true := ok1471_1543C.down
private def ok1471_1549C : PLift (certOK3 1471 [1549, 2352, 15653, 157751, 4178, 348, 2625047655, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1549 : certOK3 1471 [1549, 2352, 15653, 157751, 4178, 348, 2625047655, 4170] = true := ok1471_1549C.down
private def ok1471_1553C : PLift (certOK3 1471 [1553, 2349, 15612, 156537, 4182, 348, 2631817587] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1553 : certOK3 1471 [1553, 2349, 15612, 156537, 4182, 348, 2631817587] = true := ok1471_1553C.down
private def ok1471_1559C : PLift (certOK3 1471 [1559, 2344, 15552, 154739, 4188, 349, 2641972485] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1559 : certOK3 1471 [1559, 2344, 15552, 154739, 4188, 349, 2641972485] = true := ok1471_1559C.down
private def ok1471_1567C : PLift (certOK3 1471 [1567, 2338, 15473, 152384, 4196, 350, 2655512349] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1567 : certOK3 1471 [1567, 2338, 15473, 152384, 4196, 350, 2655512349] = true := ok1471_1567C.down
private def ok1471_1571C : PLift (certOK3 1471 [1571, 2335, 15433, 151224, 4200, 350, 2662282281] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1571 : certOK3 1471 [1571, 2335, 15433, 151224, 4200, 350, 2662282281] = true := ok1471_1571C.down
private def ok1471_1579C : PLift (certOK3 1471 [1579, 2330, 15355, 148940, 4208, 351, 2675822145] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1579 : certOK3 1471 [1579, 2330, 15355, 148940, 4208, 351, 2675822145] = true := ok1471_1579C.down
private def ok1471_1583C : PLift (certOK3 1471 [1583, 2327, 15317, 147815, 4212, 351, 2682592077] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1583 : certOK3 1471 [1583, 2327, 15317, 147815, 4212, 351, 2682592077] = true := ok1471_1583C.down
private def ok1471_1597C : PLift (certOK3 1471 [1597, 2317, 15182, 143967, 4226, 352, 2706286839, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1597 : certOK3 1471 [1597, 2317, 15182, 143967, 4226, 352, 2706286839, 4218] = true := ok1471_1597C.down
private def ok1471_1601C : PLift (certOK3 1471 [1601, 2314, 15144, 142892, 4230, 352, 2713056771] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1601 : certOK3 1471 [1601, 2314, 15144, 142892, 4230, 352, 2713056771] = true := ok1471_1601C.down
private def ok1471_1607C : PLift (certOK3 1471 [1607, 2310, 15088, 141299, 4236, 353, 2723211669] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1607 : certOK3 1471 [1607, 2310, 15088, 141299, 4236, 353, 2723211669] = true := ok1471_1607C.down
private def ok1471_1609C : PLift (certOK3 1471 [1609, 2308, 15069, 140774, 4238, 353, 2726596635] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1609 : certOK3 1471 [1609, 2308, 15069, 140774, 4238, 353, 2726596635] = true := ok1471_1609C.down
private def ok1471_1613C : PLift (certOK3 1471 [1613, 2306, 15032, 139730, 4242, 353, 2733366567] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1613 : certOK3 1471 [1613, 2306, 15032, 139730, 4242, 353, 2733366567] = true := ok1471_1613C.down
private def ok1471_1619C : PLift (certOK3 1471 [1619, 2302, 14976, 138184, 4248, 354, 2743521465] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1619 : certOK3 1471 [1619, 2302, 14976, 138184, 4248, 354, 2743521465] = true := ok1471_1619C.down
private def ok1471_1621C : PLift (certOK3 1471 [1621, 2300, 14958, 137674, 4250, 354, 2746906431, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1621 : certOK3 1471 [1621, 2300, 14958, 137674, 4250, 354, 2746906431, 4242] = true := ok1471_1621C.down
private def ok1471_1627C : PLift (certOK3 1471 [1627, 2296, 14903, 136158, 4256, 355, 2757061329] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1627 : certOK3 1471 [1627, 2296, 14903, 136158, 4256, 355, 2757061329] = true := ok1471_1627C.down
private def ok1471_1637C : PLift (certOK3 1471 [1637, 2290, 14812, 133681, 4266, 355, 2773986159] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1637 : certOK3 1471 [1637, 2290, 14812, 133681, 4266, 355, 2773986159] = true := ok1471_1637C.down
private def ok1471_1657C : PLift (certOK3 1471 [1657, 2277, 14633, 128905, 4286, 357, 2807835819, 4278] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1657 : certOK3 1471 [1657, 2277, 14633, 128905, 4286, 357, 2807835819, 4278] = true := ok1471_1657C.down
private def ok1471_1663C : PLift (certOK3 1471 [1663, 2273, 14580, 127516, 4292, 358, 2817990717] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1663 : certOK3 1471 [1663, 2273, 14580, 127516, 4292, 358, 2817990717] = true := ok1471_1663C.down
private def ok1471_1667C : PLift (certOK3 1471 [1667, 2271, 14545, 126601, 4296, 358, 2824760649, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1667 : certOK3 1471 [1667, 2271, 14545, 126601, 4296, 358, 2824760649, 4290] = true := ok1471_1667C.down
private def ok1471_1669C : PLift (certOK3 1471 [1669, 2269, 14528, 126147, 4298, 358, 2828145615, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1669 : certOK3 1471 [1669, 2269, 14528, 126147, 4298, 358, 2828145615, 4290] = true := ok1471_1669C.down
private def ok1471_1693C : PLift (certOK3 1471 [1693, 2255, 14322, 120864, 4322, 360, 2868765207] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1693 : certOK3 1471 [1693, 2255, 14322, 120864, 4322, 360, 2868765207] = true := ok1471_1693C.down
private def ok1471_1697C : PLift (certOK3 1471 [1697, 2252, 14288, 120013, 4326, 360, 2875535139] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1697 : certOK3 1471 [1697, 2252, 14288, 120013, 4326, 360, 2875535139] = true := ok1471_1697C.down
private def ok1471_1699C : PLift (certOK3 1471 [1699, 2251, 14271, 119590, 4328, 361, 2878920105] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1699 : certOK3 1471 [1699, 2251, 14271, 119590, 4328, 361, 2878920105] = true := ok1471_1699C.down
private def ok1471_1709C : PLift (certOK3 1471 [1709, 2245, 14188, 117505, 4338, 361, 2895844935] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1709 : certOK3 1471 [1709, 2245, 14188, 117505, 4338, 361, 2895844935] = true := ok1471_1709C.down
private def ok1471_1721C : PLift (certOK3 1471 [1721, 2239, 14089, 115067, 4350, 362, 2916154731] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1721 : certOK3 1471 [1721, 2239, 14089, 115067, 4350, 362, 2916154731] = true := ok1471_1721C.down
private def ok1471_1723C : PLift (certOK3 1471 [1723, 2237, 14073, 114668, 4352, 363, 2919539697] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1723 : certOK3 1471 [1723, 2237, 14073, 114668, 4352, 363, 2919539697] = true := ok1471_1723C.down
private def ok1471_1733C : PLift (certOK3 1471 [1733, 2232, 13992, 112696, 4362, 363, 2936464527] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1733 : certOK3 1471 [1733, 2232, 13992, 112696, 4362, 363, 2936464527] = true := ok1471_1733C.down
private def ok1471_1741C : PLift (certOK3 1471 [1741, 2228, 13927, 111152, 4370, 364, 2950004391, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1741 : certOK3 1471 [1741, 2228, 13927, 111152, 4370, 364, 2950004391, 4362] = true := ok1471_1741C.down
private def ok1471_1747C : PLift (certOK3 1471 [1747, 2224, 13880, 110012, 4376, 365, 2960159289] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1747 : certOK3 1471 [1747, 2224, 13880, 110012, 4376, 365, 2960159289] = true := ok1471_1747C.down
private def ok1471_1753C : PLift (certOK3 1471 [1753, 2221, 13832, 108887, 4382, 365, 2970314187] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1753 : certOK3 1471 [1753, 2221, 13832, 108887, 4382, 365, 2970314187] = true := ok1471_1753C.down
private def ok1471_1759C : PLift (certOK3 1471 [1759, 2218, 13785, 107778, 4388, 366, 2980469085] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1759 : certOK3 1471 [1759, 2218, 13785, 107778, 4388, 366, 2980469085] = true := ok1471_1759C.down
private def ok1471_1777C : PLift (certOK3 1471 [1777, 2208, 13645, 104539, 4406, 367, 3010933779] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1777 : certOK3 1471 [1777, 2208, 13645, 104539, 4406, 367, 3010933779] = true := ok1471_1777C.down
private def ok1471_1783C : PLift (certOK3 1471 [1783, 2205, 13600, 103489, 4412, 368, 3021088677] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1783 : certOK3 1471 [1783, 2205, 13600, 103489, 4412, 368, 3021088677] = true := ok1471_1783C.down
private def ok1471_1787C : PLift (certOK3 1471 [1787, 2203, 13569, 102796, 4416, 368, 3027858609] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1787 : certOK3 1471 [1787, 2203, 13569, 102796, 4416, 368, 3027858609] = true := ok1471_1787C.down
private def ok1471_1789C : PLift (certOK3 1471 [1789, 2202, 13554, 102452, 4413, 368, 3031243575] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1789 : certOK3 1471 [1789, 2202, 13554, 102452, 4413, 368, 3031243575] = true := ok1471_1789C.down
private def ok1471_1801C : PLift (certOK3 1471 [1801, 2196, 13464, 100420, 1158, 96, 3051553371] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1801 : certOK3 1471 [1801, 2196, 13464, 100420, 1158, 96, 3051553371] = true := ok1471_1801C.down
private def ok1471_1811C : PLift (certOK3 1471 [1811, 2191, 13389, 98768, 1158, 96, 3068478201] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1811 : certOK3 1471 [1811, 2191, 13389, 98768, 1158, 96, 3068478201] = true := ok1471_1811C.down
private def ok1471_1823C : PLift (certOK3 1471 [1823, 2186, 13301, 96832, 1158, 96, 3088787997] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1823 : certOK3 1471 [1823, 2186, 13301, 96832, 1158, 96, 3088787997] = true := ok1471_1823C.down
private def ok1471_1831C : PLift (certOK3 1471 [1831, 2182, 13243, 95570, 1158, 96, 3102327861] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1831 : certOK3 1471 [1831, 2182, 13243, 95570, 1158, 96, 3102327861] = true := ok1471_1831C.down
private def ok1471_1847C : PLift (certOK3 1471 [1847, 2174, 13129, 93110, 1158, 96, 3129407589] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1847 : certOK3 1471 [1847, 2174, 13129, 93110, 1158, 96, 3129407589] = true := ok1471_1847C.down
private def ok1471_1861C : PLift (certOK3 1471 [1861, 2168, 13030, 91027, 1158, 96, 3153102351] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1861 : certOK3 1471 [1861, 2168, 13030, 91027, 1158, 96, 3153102351] = true := ok1471_1861C.down
private def ok1471_1867C : PLift (certOK3 1471 [1867, 2165, 12988, 90153, 1158, 96, 3163257249] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1867 : certOK3 1471 [1867, 2165, 12988, 90153, 1158, 96, 3163257249] = true := ok1471_1867C.down
private def ok1471_1871C : PLift (certOK3 1471 [1871, 2163, 12960, 89577, 1158, 96, 3170027181] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1871 : certOK3 1471 [1871, 2163, 12960, 89577, 1158, 96, 3170027181] = true := ok1471_1871C.down
private def ok1471_1873C : PLift (certOK3 1471 [1873, 2162, 12946, 89290, 1158, 96, 3173412147] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1873 : certOK3 1471 [1873, 2162, 12946, 89290, 1158, 96, 3173412147] = true := ok1471_1873C.down
private def ok1471_1877C : PLift (certOK3 1471 [1877, 2161, 12919, 88721, 1158, 96, 3180182079] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1877 : certOK3 1471 [1877, 2161, 12919, 88721, 1158, 96, 3180182079] = true := ok1471_1877C.down
private def ok1471_1879C : PLift (certOK3 1471 [1879, 2160, 12905, 88439, 1158, 96, 3183567045] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1879 : certOK3 1471 [1879, 2160, 12905, 88439, 1158, 96, 3183567045] = true := ok1471_1879C.down
private def ok1471_1889C : PLift (certOK3 1471 [1889, 2155, 12837, 87043, 1158, 96, 3200491875] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1889 : certOK3 1471 [1889, 2155, 12837, 87043, 1158, 96, 3200491875] = true := ok1471_1889C.down
private def ok1471_1901C : PLift (certOK3 1471 [1901, 2150, 12756, 85407, 1158, 96, 3220801671] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1901 : certOK3 1471 [1901, 2150, 12756, 85407, 1158, 96, 3220801671] = true := ok1471_1901C.down
private def ok1471_1907C : PLift (certOK3 1471 [1907, 2148, 12716, 84604, 1158, 96, 3230956569] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1907 : certOK3 1471 [1907, 2148, 12716, 84604, 1158, 96, 3230956569] = true := ok1471_1907C.down
private def ok1471_1913C : PLift (certOK3 1471 [1913, 2145, 12676, 83811, 1158, 96, 3241111467] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1913 : certOK3 1471 [1913, 2145, 12676, 83811, 1158, 96, 3241111467] = true := ok1471_1913C.down
private def ok1471_1931C : PLift (certOK3 1471 [1931, 2138, 12558, 81492, 1158, 96, 3271576161] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1931 : certOK3 1471 [1931, 2138, 12558, 81492, 1158, 96, 3271576161] = true := ok1471_1931C.down
private def ok1471_1933C : PLift (certOK3 1471 [1933, 2137, 12545, 81239, 1158, 96, 3274961127] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1933 : certOK3 1471 [1933, 2137, 12545, 81239, 1158, 96, 3274961127] = true := ok1471_1933C.down
private def ok1471_1949C : PLift (certOK3 1471 [1949, 2130, 12442, 79257, 1158, 96, 3302040855] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1949 : certOK3 1471 [1949, 2130, 12442, 79257, 1158, 96, 3302040855] = true := ok1471_1949C.down
private def ok1471_1951C : PLift (certOK3 1471 [1951, 2130, 12429, 79014, 1158, 96, 3305425821] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1951 : certOK3 1471 [1951, 2130, 12429, 79014, 1158, 96, 3305425821] = true := ok1471_1951C.down
private def ok1471_1973C : PLift (certOK3 1471 [1973, 2121, 12291, 76402, 1158, 96, 3342660447] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1973 : certOK3 1471 [1973, 2121, 12291, 76402, 1158, 96, 3342660447] = true := ok1471_1973C.down
private def ok1471_1979C : PLift (certOK3 1471 [1979, 2119, 12253, 75710, 1158, 96, 3352815345] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1979 : certOK3 1471 [1979, 2119, 12253, 75710, 1158, 96, 3352815345] = true := ok1471_1979C.down
private def ok1471_1987C : PLift (certOK3 1471 [1987, 2116, 12204, 74800, 1158, 96, 3366355209] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1987 : certOK3 1471 [1987, 2116, 12204, 74800, 1158, 96, 3366355209] = true := ok1471_1987C.down
private def ok1471_1993C : PLift (certOK3 1471 [1993, 2113, 12167, 74128, 1158, 96, 3376510107] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1993 : certOK3 1471 [1993, 2113, 12167, 74128, 1158, 96, 3376510107] = true := ok1471_1993C.down
private def ok1471_1997C : PLift (certOK3 1471 [1997, 2112, 12143, 73684, 1158, 96, 3383280039] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1997 : certOK3 1471 [1997, 2112, 12143, 73684, 1158, 96, 3383280039] = true := ok1471_1997C.down
private def ok1471_1999C : PLift (certOK3 1471 [1999, 2111, 12131, 73463, 1158, 96, 3386665005] = true) := ⟨by decide +kernel⟩
private lemma ok1471_1999 : certOK3 1471 [1999, 2111, 12131, 73463, 1158, 96, 3386665005] = true := ok1471_1999C.down
private def ok1471_2003C : PLift (certOK3 1471 [2003, 2110, 12107, 73024, 1158, 96, 3393434937] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2003 : certOK3 1471 [2003, 2110, 12107, 73024, 1158, 96, 3393434937] = true := ok1471_2003C.down
private def ok1471_2011C : PLift (certOK3 1471 [2011, 2107, 12058, 72157, 1158, 96, 3406974801] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2011 : certOK3 1471 [2011, 2107, 12058, 72157, 1158, 96, 3406974801] = true := ok1471_2011C.down
private def ok1471_2017C : PLift (certOK3 1471 [2017, 2105, 12023, 71515, 1158, 96, 3417129699] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2017 : certOK3 1471 [2017, 2105, 12023, 71515, 1158, 96, 3417129699] = true := ok1471_2017C.down
private def ok1471_2027C : PLift (certOK3 1471 [2027, 2101, 11963, 70463, 1158, 96, 3434054529] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2027 : certOK3 1471 [2027, 2101, 11963, 70463, 1158, 96, 3434054529] = true := ok1471_2027C.down
private def ok1471_2029C : PLift (certOK3 1471 [2029, 2100, 11952, 70255, 1158, 96, 3437439495] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2029 : certOK3 1471 [2029, 2100, 11952, 70255, 1158, 96, 3437439495] = true := ok1471_2029C.down
private def ok1471_2039C : PLift (certOK3 1471 [2039, 2097, 11893, 69228, 1158, 96, 3454364325] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2039 : certOK3 1471 [2039, 2097, 11893, 69228, 1158, 96, 3454364325] = true := ok1471_2039C.down
private def ok1471_2053C : PLift (certOK3 1471 [2053, 2092, 11812, 67822, 1158, 96, 3478059087] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2053 : certOK3 1471 [2053, 2092, 11812, 67822, 1158, 96, 3478059087] = true := ok1471_2053C.down
private def ok1471_2063C : PLift (certOK3 1471 [2063, 2088, 11755, 66842, 1158, 96, 3494983917] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2063 : certOK3 1471 [2063, 2088, 11755, 66842, 1158, 96, 3494983917] = true := ok1471_2063C.down
private def ok1471_2069C : PLift (certOK3 1471 [2069, 2086, 11721, 66263, 1158, 96, 3505138815] = true) := ⟨by decide +kernel⟩
private lemma ok1471_2069 : certOK3 1471 [2069, 2086, 11721, 66263, 1158, 96, 3505138815] = true := ok1471_2069C.down

private def window1471C : PLift (windowOK4 1471 1473 2081 [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069] = true) := ⟨by decide +kernel⟩

private lemma chain1471 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1471,1,false)] (1471 + 2) 4 (10^21) := by
  refine linkG4 window1471C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1471_1481, boxG3 ok1471_1483, boxG3 ok1471_1487, boxG3 ok1471_1489, boxG3 ok1471_1493, boxG3 ok1471_1499, boxG3 ok1471_1511, boxG3 ok1471_1523, boxG3 ok1471_1531, boxG3 ok1471_1543, boxG3 ok1471_1549, boxG3 ok1471_1553, boxG3 ok1471_1559, boxG3 ok1471_1567, boxG3 ok1471_1571, boxG3 ok1471_1579, boxG3 ok1471_1583, boxG3 ok1471_1597, boxG3 ok1471_1601, boxG3 ok1471_1607, boxG3 ok1471_1609, boxG3 ok1471_1613, boxG3 ok1471_1619, boxG3 ok1471_1621, boxG3 ok1471_1627, boxG3 ok1471_1637, boxG3 ok1471_1657, boxG3 ok1471_1663, boxG3 ok1471_1667, boxG3 ok1471_1669, boxG3 ok1471_1693, boxG3 ok1471_1697, boxG3 ok1471_1699, boxG3 ok1471_1709, boxG3 ok1471_1721, boxG3 ok1471_1723, boxG3 ok1471_1733, boxG3 ok1471_1741, boxG3 ok1471_1747, boxG3 ok1471_1753, boxG3 ok1471_1759, boxG3 ok1471_1777, boxG3 ok1471_1783, boxG3 ok1471_1787, boxG3 ok1471_1789, boxG3 ok1471_1801, boxG3 ok1471_1811, boxG3 ok1471_1823, boxG3 ok1471_1831, boxG3 ok1471_1847, boxG3 ok1471_1861, boxG3 ok1471_1867, boxG3 ok1471_1871, boxG3 ok1471_1873, boxG3 ok1471_1877, boxG3 ok1471_1879, boxG3 ok1471_1889, boxG3 ok1471_1901, boxG3 ok1471_1907, boxG3 ok1471_1913, boxG3 ok1471_1931, boxG3 ok1471_1933, boxG3 ok1471_1949, boxG3 ok1471_1951, boxG3 ok1471_1973, boxG3 ok1471_1979, boxG3 ok1471_1987, boxG3 ok1471_1993, boxG3 ok1471_1997, boxG3 ok1471_1999, boxG3 ok1471_2003, boxG3 ok1471_2011, boxG3 ok1471_2017, boxG3 ok1471_2027, boxG3 ok1471_2029, boxG3 ok1471_2039, boxG3 ok1471_2053, boxG3 ok1471_2063, boxG3 ok1471_2069]


private def band_okC : PLift (bandOK 1451 1481 [1451, 1453, 1459, 1471] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1451, 1453, 1459, 1471], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [chain1451, chain1453, chain1459, chain1471]

end Erdos470Band1451

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := Erdos470Band1451.bandG5 Erdos470Band1451.band_okC.down Erdos470Band1451.chains
