import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1429, 1451).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1429 ≤ A < 1451 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1429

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

private def ok1429_1433C : PLift (certOK3 1429 [1433, 2493, 17166, 205037, 4020, 335, 2359469145] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1433 : certOK3 1429 [1433, 2493, 17166, 205037, 4020, 335, 2359469145] = true := ok1429_1433C.down
private def ok1429_1439C : PLift (certOK3 1429 [1439, 2487, 17094, 202486, 4026, 335, 2369334495] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1439 : certOK3 1429 [1439, 2487, 17094, 202486, 4026, 335, 2369334495] = true := ok1429_1439C.down
private def ok1429_1447C : PLift (certOK3 1429 [1447, 2480, 17000, 199151, 4034, 336, 2382488295] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1447 : certOK3 1429 [1447, 2480, 17000, 199151, 4034, 336, 2382488295] = true := ok1429_1447C.down
private def ok1429_1451C : PLift (certOK3 1429 [1451, 2476, 16953, 197511, 4038, 336, 2389065195] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1451 : certOK3 1429 [1451, 2476, 16953, 197511, 4038, 336, 2389065195] = true := ok1429_1451C.down
private def ok1429_1453C : PLift (certOK3 1429 [1453, 2474, 16929, 196697, 4040, 337, 2392353645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1453 : certOK3 1429 [1453, 2474, 16929, 196697, 4040, 337, 2392353645] = true := ok1429_1453C.down
private def ok1429_1459C : PLift (certOK3 1429 [1459, 2468, 16860, 194284, 4046, 337, 2402218995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1459 : certOK3 1429 [1459, 2468, 16860, 194284, 4046, 337, 2402218995] = true := ok1429_1459C.down
private def ok1429_1471C : PLift (certOK3 1429 [1471, 2457, 16722, 189574, 4058, 338, 2421949695] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1471 : certOK3 1429 [1471, 2457, 16722, 189574, 4058, 338, 2421949695] = true := ok1429_1471C.down
private def ok1429_1481C : PLift (certOK3 1429 [1481, 2447, 16610, 185765, 4068, 339, 2438391945] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1481 : certOK3 1429 [1481, 2447, 16610, 185765, 4068, 339, 2438391945] = true := ok1429_1481C.down
private def ok1429_1483C : PLift (certOK3 1429 [1483, 2446, 16587, 185016, 4070, 339, 2441680395] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1483 : certOK3 1429 [1483, 2446, 16587, 185016, 4070, 339, 2441680395] = true := ok1429_1483C.down
private def ok1429_1487C : PLift (certOK3 1429 [1487, 2442, 16543, 183529, 4074, 339, 2448257295] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1487 : certOK3 1429 [1487, 2442, 16543, 183529, 4074, 339, 2448257295] = true := ok1429_1487C.down
private def ok1429_1489C : PLift (certOK3 1429 [1489, 2440, 16520, 182791, 4076, 340, 2451545745] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1489 : certOK3 1429 [1489, 2440, 16520, 182791, 4076, 340, 2451545745] = true := ok1429_1489C.down
private def ok1429_1493C : PLift (certOK3 1429 [1493, 2437, 16476, 181328, 4080, 340, 2458122645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1493 : certOK3 1429 [1493, 2437, 16476, 181328, 4080, 340, 2458122645] = true := ok1429_1493C.down
private def ok1429_1499C : PLift (certOK3 1429 [1499, 2431, 16410, 179162, 4086, 340, 2467987995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1499 : certOK3 1429 [1499, 2431, 16410, 179162, 4086, 340, 2467987995] = true := ok1429_1499C.down
private def ok1429_1511C : PLift (certOK3 1429 [1511, 2421, 16280, 174933, 4098, 341, 2487718695] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1511 : certOK3 1429 [1511, 2421, 16280, 174933, 4098, 341, 2487718695] = true := ok1429_1511C.down
private def ok1429_1523C : PLift (certOK3 1429 [1523, 2411, 16152, 170836, 4110, 342, 2507449395] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1523 : certOK3 1429 [1523, 2411, 16152, 170836, 4110, 342, 2507449395] = true := ok1429_1523C.down
private def ok1429_1531C : PLift (certOK3 1429 [1531, 2404, 16067, 168175, 4118, 343, 2520603195] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1531 : certOK3 1429 [1531, 2404, 16067, 168175, 4118, 343, 2520603195] = true := ok1429_1531C.down
private def ok1429_1543C : PLift (certOK3 1429 [1543, 2394, 15943, 164287, 4130, 344, 2540333895] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1543 : certOK3 1429 [1543, 2394, 15943, 164287, 4130, 344, 2540333895] = true := ok1429_1543C.down
private def ok1429_1549C : PLift (certOK3 1429 [1549, 2390, 15881, 162387, 4136, 345, 2550199245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1549 : certOK3 1429 [1549, 2390, 15881, 162387, 4136, 345, 2550199245] = true := ok1429_1549C.down
private def ok1429_1553C : PLift (certOK3 1429 [1553, 2386, 15840, 161138, 4140, 345, 2556776145] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1553 : certOK3 1429 [1553, 2386, 15840, 161138, 4140, 345, 2556776145] = true := ok1429_1553C.down
private def ok1429_1559C : PLift (certOK3 1429 [1559, 2382, 15779, 159287, 4146, 345, 2566641495] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1559 : certOK3 1429 [1559, 2382, 15779, 159287, 4146, 345, 2566641495] = true := ok1429_1559C.down
private def ok1429_1567C : PLift (certOK3 1429 [1567, 2375, 15699, 156862, 4154, 346, 2579795295] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1567 : certOK3 1429 [1567, 2375, 15699, 156862, 4154, 346, 2579795295] = true := ok1429_1567C.down
private def ok1429_1571C : PLift (certOK3 1429 [1571, 2372, 15659, 155669, 4158, 346, 2586372195] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1571 : certOK3 1429 [1571, 2372, 15659, 155669, 4158, 346, 2586372195] = true := ok1429_1571C.down
private def ok1429_1579C : PLift (certOK3 1429 [1579, 2366, 15579, 153318, 4166, 347, 2599525995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1579 : certOK3 1429 [1579, 2366, 15579, 153318, 4166, 347, 2599525995] = true := ok1429_1579C.down
private def ok1429_1583C : PLift (certOK3 1429 [1583, 2363, 15540, 152160, 4170, 347, 2606102895] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1583 : certOK3 1429 [1583, 2363, 15540, 152160, 4170, 347, 2606102895] = true := ok1429_1583C.down
private def ok1429_1597C : PLift (certOK3 1429 [1597, 2353, 15404, 148198, 4184, 349, 2629122045] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1597 : certOK3 1429 [1597, 2353, 15404, 148198, 4184, 349, 2629122045] = true := ok1429_1597C.down
private def ok1429_1601C : PLift (certOK3 1429 [1601, 2350, 15365, 147091, 4188, 349, 2635698945] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1601 : certOK3 1429 [1601, 2350, 15365, 147091, 4188, 349, 2635698945] = true := ok1429_1601C.down
private def ok1429_1607C : PLift (certOK3 1429 [1607, 2346, 15308, 145452, 4194, 349, 2645564295] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1607 : certOK3 1429 [1607, 2346, 15308, 145452, 4194, 349, 2645564295] = true := ok1429_1607C.down
private def ok1429_1609C : PLift (certOK3 1429 [1609, 2344, 15289, 144911, 4196, 350, 2648852745] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1609 : certOK3 1429 [1609, 2344, 15289, 144911, 4196, 350, 2648852745] = true := ok1429_1609C.down
private def ok1429_1613C : PLift (certOK3 1429 [1613, 2342, 15251, 143837, 4200, 350, 2655429645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1613 : certOK3 1429 [1613, 2342, 15251, 143837, 4200, 350, 2655429645] = true := ok1429_1613C.down
private def ok1429_1619C : PLift (certOK3 1429 [1619, 2337, 15195, 142246, 4206, 350, 2665294995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1619 : certOK3 1429 [1619, 2337, 15195, 142246, 4206, 350, 2665294995] = true := ok1429_1619C.down
private def ok1429_1621C : PLift (certOK3 1429 [1621, 2336, 15176, 141720, 4208, 351, 2668583445] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1621 : certOK3 1429 [1621, 2336, 15176, 141720, 4208, 351, 2668583445] = true := ok1429_1621C.down
private def ok1429_1627C : PLift (certOK3 1429 [1627, 2332, 15120, 140160, 4214, 351, 2678448795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1627 : certOK3 1429 [1627, 2332, 15120, 140160, 4214, 351, 2678448795] = true := ok1429_1627C.down
private def ok1429_1637C : PLift (certOK3 1429 [1637, 2325, 15028, 137610, 4224, 352, 2694891045] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1637 : certOK3 1429 [1637, 2325, 15028, 137610, 4224, 352, 2694891045] = true := ok1429_1637C.down
private def ok1429_1657C : PLift (certOK3 1429 [1657, 2312, 14846, 132693, 4244, 354, 2727775545] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1657 : certOK3 1429 [1657, 2312, 14846, 132693, 4244, 354, 2727775545] = true := ok1429_1657C.down
private def ok1429_1663C : PLift (certOK3 1429 [1663, 2308, 14793, 131264, 4250, 354, 2737640895] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1663 : certOK3 1429 [1663, 2308, 14793, 131264, 4250, 354, 2737640895] = true := ok1429_1663C.down
private def ok1429_1667C : PLift (certOK3 1429 [1667, 2305, 14757, 130322, 4254, 354, 2744217795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1667 : certOK3 1429 [1667, 2305, 14757, 130322, 4254, 354, 2744217795] = true := ok1429_1667C.down
private def ok1429_1669C : PLift (certOK3 1429 [1669, 2304, 14740, 129855, 4256, 355, 2747506245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1669 : certOK3 1429 [1669, 2304, 14740, 129855, 4256, 355, 2747506245] = true := ok1429_1669C.down
private def ok1429_1693C : PLift (certOK3 1429 [1693, 2289, 14531, 124417, 4280, 357, 2786967645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1693 : certOK3 1429 [1693, 2289, 14531, 124417, 4280, 357, 2786967645] = true := ok1429_1693C.down
private def ok1429_1697C : PLift (certOK3 1429 [1697, 2287, 14497, 123540, 4284, 357, 2793544545] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1697 : certOK3 1429 [1697, 2287, 14497, 123540, 4284, 357, 2793544545] = true := ok1429_1697C.down
private def ok1429_1699C : PLift (certOK3 1429 [1699, 2286, 14480, 123105, 4286, 357, 2796832995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1699 : certOK3 1429 [1699, 2286, 14480, 123105, 4286, 357, 2796832995] = true := ok1429_1699C.down
private def ok1429_1709C : PLift (certOK3 1429 [1709, 2280, 14395, 120959, 4290, 357, 2813275245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1709 : certOK3 1429 [1709, 2280, 14395, 120959, 4290, 357, 2813275245] = true := ok1429_1709C.down
private def ok1429_1721C : PLift (certOK3 1429 [1721, 2273, 14295, 118449, 1158, 96, 2833005945] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1721 : certOK3 1429 [1721, 2273, 14295, 118449, 1158, 96, 2833005945] = true := ok1429_1721C.down
private def ok1429_1723C : PLift (certOK3 1429 [1723, 2271, 14278, 118038, 1158, 96, 2836294395] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1723 : certOK3 1429 [1723, 2271, 14278, 118038, 1158, 96, 2836294395] = true := ok1429_1723C.down
private def ok1429_1733C : PLift (certOK3 1429 [1733, 2266, 14196, 116008, 1158, 96, 2852736645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1733 : certOK3 1429 [1733, 2266, 14196, 116008, 1158, 96, 2852736645] = true := ok1429_1733C.down
private def ok1429_1741C : PLift (certOK3 1429 [1741, 2261, 14131, 114418, 1158, 96, 2865890445] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1741 : certOK3 1429 [1741, 2261, 14131, 114418, 1158, 96, 2865890445] = true := ok1429_1741C.down
private def ok1429_1747C : PLift (certOK3 1429 [1747, 2258, 14082, 113245, 1158, 96, 2875755795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1747 : certOK3 1429 [1747, 2258, 14082, 113245, 1158, 96, 2875755795] = true := ok1429_1747C.down
private def ok1429_1753C : PLift (certOK3 1429 [1753, 2254, 14034, 112087, 1158, 96, 2885621145] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1753 : certOK3 1429 [1753, 2254, 14034, 112087, 1158, 96, 2885621145] = true := ok1429_1753C.down
private def ok1429_1759C : PLift (certOK3 1429 [1759, 2251, 13986, 110946, 1158, 96, 2895486495] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1759 : certOK3 1429 [1759, 2251, 13986, 110946, 1158, 96, 2895486495] = true := ok1429_1759C.down
private def ok1429_1777C : PLift (certOK3 1429 [1777, 2241, 13844, 107612, 1158, 96, 2925082545] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1777 : certOK3 1429 [1777, 2241, 13844, 107612, 1158, 96, 2925082545] = true := ok1429_1777C.down
private def ok1429_1783C : PLift (certOK3 1429 [1783, 2238, 13798, 106530, 1158, 96, 2934947895] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1783 : certOK3 1429 [1783, 2238, 13798, 106530, 1158, 96, 2934947895] = true := ok1429_1783C.down
private def ok1429_1787C : PLift (certOK3 1429 [1787, 2236, 13767, 105817, 1158, 96, 2941524795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1787 : certOK3 1429 [1787, 2236, 13767, 105817, 1158, 96, 2941524795] = true := ok1429_1787C.down
private def ok1429_1789C : PLift (certOK3 1429 [1789, 2235, 13752, 105463, 1158, 96, 2944813245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1789 : certOK3 1429 [1789, 2235, 13752, 105463, 1158, 96, 2944813245] = true := ok1429_1789C.down
private def ok1429_1801C : PLift (certOK3 1429 [1801, 2229, 13660, 103372, 1158, 96, 2964543945] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1801 : certOK3 1429 [1801, 2229, 13660, 103372, 1158, 96, 2964543945] = true := ok1429_1801C.down
private def ok1429_1811C : PLift (certOK3 1429 [1811, 2224, 13585, 101671, 1158, 96, 2980986195] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1811 : certOK3 1429 [1811, 2224, 13585, 101671, 1158, 96, 2980986195] = true := ok1429_1811C.down
private def ok1429_1823C : PLift (certOK3 1429 [1823, 2218, 13495, 99678, 1158, 96, 3000716895] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1823 : certOK3 1429 [1823, 2218, 13495, 99678, 1158, 96, 3000716895] = true := ok1429_1823C.down
private def ok1429_1831C : PLift (certOK3 1429 [1831, 2214, 13436, 98379, 1158, 96, 3013870695] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1831 : certOK3 1429 [1831, 2214, 13436, 98379, 1158, 96, 3013870695] = true := ok1429_1831C.down
private def ok1429_1847C : PLift (certOK3 1429 [1847, 2206, 13320, 95847, 1158, 96, 3040178295] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1847 : certOK3 1429 [1847, 2206, 13320, 95847, 1158, 96, 3040178295] = true := ok1429_1847C.down
private def ok1429_1861C : PLift (certOK3 1429 [1861, 2200, 13220, 93702, 1158, 96, 3063197445] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1861 : certOK3 1429 [1861, 2200, 13220, 93702, 1158, 96, 3063197445] = true := ok1429_1861C.down
private def ok1429_1867C : PLift (certOK3 1429 [1867, 2197, 13177, 92803, 1158, 96, 3073062795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1867 : certOK3 1429 [1867, 2197, 13177, 92803, 1158, 96, 3073062795] = true := ok1429_1867C.down
private def ok1429_1871C : PLift (certOK3 1429 [1871, 2195, 13149, 92209, 1158, 96, 3079639695] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1871 : certOK3 1429 [1871, 2195, 13149, 92209, 1158, 96, 3079639695] = true := ok1429_1871C.down
private def ok1429_1873C : PLift (certOK3 1429 [1873, 2194, 13135, 91915, 1158, 96, 3082928145] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1873 : certOK3 1429 [1873, 2194, 13135, 91915, 1158, 96, 3082928145] = true := ok1429_1873C.down
private def ok1429_1877C : PLift (certOK3 1429 [1877, 2192, 13107, 91329, 1158, 96, 3089505045] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1877 : certOK3 1429 [1877, 2192, 13107, 91329, 1158, 96, 3089505045] = true := ok1429_1877C.down
private def ok1429_1879C : PLift (certOK3 1429 [1879, 2191, 13093, 91038, 1158, 96, 3092793495] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1879 : certOK3 1429 [1879, 2191, 13093, 91038, 1158, 96, 3092793495] = true := ok1429_1879C.down
private def ok1429_1889C : PLift (certOK3 1429 [1889, 2187, 13024, 89601, 1158, 96, 3109235745] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1889 : certOK3 1429 [1889, 2187, 13024, 89601, 1158, 96, 3109235745] = true := ok1429_1889C.down
private def ok1429_1901C : PLift (certOK3 1429 [1901, 2182, 12942, 87917, 1158, 96, 3128966445] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1901 : certOK3 1429 [1901, 2182, 12942, 87917, 1158, 96, 3128966445] = true := ok1429_1901C.down
private def ok1429_1907C : PLift (certOK3 1429 [1907, 2179, 12901, 87091, 1158, 96, 3138831795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1907 : certOK3 1429 [1907, 2179, 12901, 87091, 1158, 96, 3138831795] = true := ok1429_1907C.down
private def ok1429_1913C : PLift (certOK3 1429 [1913, 2176, 12861, 86274, 1158, 96, 3148697145] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1913 : certOK3 1429 [1913, 2176, 12861, 86274, 1158, 96, 3148697145] = true := ok1429_1913C.down
private def ok1429_1931C : PLift (certOK3 1429 [1931, 2169, 12741, 83887, 1158, 96, 3178293195] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1931 : certOK3 1429 [1931, 2169, 12741, 83887, 1158, 96, 3178293195] = true := ok1429_1931C.down
private def ok1429_1933C : PLift (certOK3 1429 [1933, 2168, 12728, 83627, 1158, 96, 3181581645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1933 : certOK3 1429 [1933, 2168, 12728, 83627, 1158, 96, 3181581645] = true := ok1429_1933C.down
private def ok1429_1949C : PLift (certOK3 1429 [1949, 2161, 12623, 81586, 1158, 96, 3207889245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1949 : certOK3 1429 [1949, 2161, 12623, 81586, 1158, 96, 3207889245] = true := ok1429_1949C.down
private def ok1429_1951C : PLift (certOK3 1429 [1951, 2160, 12610, 81336, 1158, 96, 3211177695] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1951 : certOK3 1429 [1951, 2160, 12610, 81336, 1158, 96, 3211177695] = true := ok1429_1951C.down
private def ok1429_1973C : PLift (certOK3 1429 [1973, 2151, 12470, 78648, 1158, 96, 3247350645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1973 : certOK3 1429 [1973, 2151, 12470, 78648, 1158, 96, 3247350645] = true := ok1429_1973C.down
private def ok1429_1979C : PLift (certOK3 1429 [1979, 2149, 12432, 77936, 1158, 96, 3257215995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1979 : certOK3 1429 [1979, 2149, 12432, 77936, 1158, 96, 3257215995] = true := ok1429_1979C.down
private def ok1429_1987C : PLift (certOK3 1429 [1987, 2146, 12382, 76999, 1158, 96, 3270369795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1987 : certOK3 1429 [1987, 2146, 12382, 76999, 1158, 96, 3270369795] = true := ok1429_1987C.down
private def ok1429_1993C : PLift (certOK3 1429 [1993, 2144, 12345, 76306, 1158, 96, 3280235145] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1993 : certOK3 1429 [1993, 2144, 12345, 76306, 1158, 96, 3280235145] = true := ok1429_1993C.down
private def ok1429_1997C : PLift (certOK3 1429 [1997, 2142, 12320, 75849, 1158, 96, 3286812045] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1997 : certOK3 1429 [1997, 2142, 12320, 75849, 1158, 96, 3286812045] = true := ok1429_1997C.down
private def ok1429_1999C : PLift (certOK3 1429 [1999, 2141, 12308, 75622, 1158, 96, 3290100495] = true) := ⟨by decide +kernel⟩
private lemma ok1429_1999 : certOK3 1429 [1999, 2141, 12308, 75622, 1158, 96, 3290100495] = true := ok1429_1999C.down
private def ok1429_2003C : PLift (certOK3 1429 [2003, 2140, 12283, 75170, 1158, 96, 3296677395] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2003 : certOK3 1429 [2003, 2140, 12283, 75170, 1158, 96, 3296677395] = true := ok1429_2003C.down
private def ok1429_2011C : PLift (certOK3 1429 [2011, 2137, 12234, 74278, 1158, 96, 3309831195] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2011 : certOK3 1429 [2011, 2137, 12234, 74278, 1158, 96, 3309831195] = true := ok1429_2011C.down
private def ok1429_2017C : PLift (certOK3 1429 [2017, 2134, 12198, 73617, 1158, 96, 3319696545] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2017 : certOK3 1429 [2017, 2134, 12198, 73617, 1158, 96, 3319696545] = true := ok1429_2017C.down
private def ok1429_2027C : PLift (certOK3 1429 [2027, 2131, 12138, 72534, 1158, 96, 3336138795] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2027 : certOK3 1429 [2027, 2131, 12138, 72534, 1158, 96, 3336138795] = true := ok1429_2027C.down
private def ok1429_2029C : PLift (certOK3 1429 [2029, 2130, 12126, 72320, 1158, 96, 3339427245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2029 : certOK3 1429 [2029, 2130, 12126, 72320, 1158, 96, 3339427245] = true := ok1429_2029C.down
private def ok1429_2039C : PLift (certOK3 1429 [2039, 2126, 12066, 71262, 1158, 96, 3355869495] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2039 : certOK3 1429 [2039, 2126, 12066, 71262, 1158, 96, 3355869495] = true := ok1429_2039C.down
private def ok1429_2053C : PLift (certOK3 1429 [2053, 2121, 11984, 69816, 1158, 96, 3378888645] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2053 : certOK3 1429 [2053, 2121, 11984, 69816, 1158, 96, 3378888645] = true := ok1429_2053C.down
private def ok1429_2063C : PLift (certOK3 1429 [2063, 2118, 11926, 68806, 1158, 96, 3395330895] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2063 : certOK3 1429 [2063, 2118, 11926, 68806, 1158, 96, 3395330895] = true := ok1429_2063C.down
private def ok1429_2069C : PLift (certOK3 1429 [2069, 2116, 11892, 68210, 1158, 96, 3405196245] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2069 : certOK3 1429 [2069, 2116, 11892, 68210, 1158, 96, 3405196245] = true := ok1429_2069C.down
private def ok1429_2081C : PLift (certOK3 1429 [2081, 2112, 11823, 67038, 1158, 96, 3424926945] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2081 : certOK3 1429 [2081, 2112, 11823, 67038, 1158, 96, 3424926945] = true := ok1429_2081C.down
private def ok1429_2083C : PLift (certOK3 1429 [2083, 2111, 11812, 66845, 1158, 96, 3428215395] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2083 : certOK3 1429 [2083, 2111, 11812, 66845, 1158, 96, 3428215395] = true := ok1429_2083C.down
private def ok1429_2087C : PLift (certOK3 1429 [2087, 2109, 11789, 66462, 1158, 96, 3434792295] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2087 : certOK3 1429 [2087, 2109, 11789, 66462, 1158, 96, 3434792295] = true := ok1429_2087C.down
private def ok1429_2089C : PLift (certOK3 1429 [2089, 2109, 11778, 66272, 1158, 96, 3438080745] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2089 : certOK3 1429 [2089, 2109, 11778, 66272, 1158, 96, 3438080745] = true := ok1429_2089C.down
private def ok1429_2099C : PLift (certOK3 1429 [2099, 2105, 11722, 65330, 1158, 96, 3454522995] = true) := ⟨by decide +kernel⟩
private lemma ok1429_2099 : certOK3 1429 [2099, 2105, 11722, 65330, 1158, 96, 3454522995] = true := ok1429_2099C.down

private def window1429C : PLift (windowOK4 1429 1431 2102 [1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] = true) := ⟨by decide +kernel⟩

private lemma chain1429 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1429,1,false)] (1429 + 2) 4 (10^21) := by
  refine linkG4 window1429C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1429_1433, boxG3 ok1429_1439, boxG3 ok1429_1447, boxG3 ok1429_1451, boxG3 ok1429_1453, boxG3 ok1429_1459, boxG3 ok1429_1471, boxG3 ok1429_1481, boxG3 ok1429_1483, boxG3 ok1429_1487, boxG3 ok1429_1489, boxG3 ok1429_1493, boxG3 ok1429_1499, boxG3 ok1429_1511, boxG3 ok1429_1523, boxG3 ok1429_1531, boxG3 ok1429_1543, boxG3 ok1429_1549, boxG3 ok1429_1553, boxG3 ok1429_1559, boxG3 ok1429_1567, boxG3 ok1429_1571, boxG3 ok1429_1579, boxG3 ok1429_1583, boxG3 ok1429_1597, boxG3 ok1429_1601, boxG3 ok1429_1607, boxG3 ok1429_1609, boxG3 ok1429_1613, boxG3 ok1429_1619, boxG3 ok1429_1621, boxG3 ok1429_1627, boxG3 ok1429_1637, boxG3 ok1429_1657, boxG3 ok1429_1663, boxG3 ok1429_1667, boxG3 ok1429_1669, boxG3 ok1429_1693, boxG3 ok1429_1697, boxG3 ok1429_1699, boxG3 ok1429_1709, boxG3 ok1429_1721, boxG3 ok1429_1723, boxG3 ok1429_1733, boxG3 ok1429_1741, boxG3 ok1429_1747, boxG3 ok1429_1753, boxG3 ok1429_1759, boxG3 ok1429_1777, boxG3 ok1429_1783, boxG3 ok1429_1787, boxG3 ok1429_1789, boxG3 ok1429_1801, boxG3 ok1429_1811, boxG3 ok1429_1823, boxG3 ok1429_1831, boxG3 ok1429_1847, boxG3 ok1429_1861, boxG3 ok1429_1867, boxG3 ok1429_1871, boxG3 ok1429_1873, boxG3 ok1429_1877, boxG3 ok1429_1879, boxG3 ok1429_1889, boxG3 ok1429_1901, boxG3 ok1429_1907, boxG3 ok1429_1913, boxG3 ok1429_1931, boxG3 ok1429_1933, boxG3 ok1429_1949, boxG3 ok1429_1951, boxG3 ok1429_1973, boxG3 ok1429_1979, boxG3 ok1429_1987, boxG3 ok1429_1993, boxG3 ok1429_1997, boxG3 ok1429_1999, boxG3 ok1429_2003, boxG3 ok1429_2011, boxG3 ok1429_2017, boxG3 ok1429_2027, boxG3 ok1429_2029, boxG3 ok1429_2039, boxG3 ok1429_2053, boxG3 ok1429_2063, boxG3 ok1429_2069, boxG3 ok1429_2081, boxG3 ok1429_2083, boxG3 ok1429_2087, boxG3 ok1429_2089, boxG3 ok1429_2099]

private def ok1433_1439C : PLift (certOK3 1433 [1439, 2483, 17070, 201921, 4030, 336, 2375957355] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1439 : certOK3 1433 [1439, 2483, 17070, 201921, 4030, 336, 2375957355] = true := ok1433_1439C.down
private def ok1433_1447C : PLift (certOK3 1433 [1447, 2476, 16976, 198595, 4038, 336, 2389147923] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1447 : certOK3 1433 [1447, 2476, 16976, 198595, 4038, 336, 2389147923] = true := ok1433_1447C.down
private def ok1433_1451C : PLift (certOK3 1433 [1451, 2472, 16929, 196959, 4042, 337, 2395743207] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1451 : certOK3 1433 [1451, 2472, 16929, 196959, 4042, 337, 2395743207] = true := ok1433_1451C.down
private def ok1433_1453C : PLift (certOK3 1433 [1453, 2470, 16906, 196148, 4044, 337, 2399040849, 4038] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1453 : certOK3 1433 [1453, 2470, 16906, 196148, 4044, 337, 2399040849, 4038] = true := ok1433_1453C.down
private def ok1433_1459C : PLift (certOK3 1433 [1459, 2464, 16836, 193742, 4050, 337, 2408933775] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1459 : certOK3 1433 [1459, 2464, 16836, 193742, 4050, 337, 2408933775] = true := ok1433_1459C.down
private def ok1433_1471C : PLift (certOK3 1433 [1471, 2453, 16699, 189045, 4062, 338, 2428719627] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1471 : certOK3 1433 [1471, 2453, 16699, 189045, 4062, 338, 2428719627] = true := ok1433_1471C.down
private def ok1433_1481C : PLift (certOK3 1433 [1481, 2443, 16586, 185247, 4072, 339, 2445207837] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1481 : certOK3 1433 [1481, 2443, 16586, 185247, 4072, 339, 2445207837] = true := ok1433_1481C.down
private def ok1433_1483C : PLift (certOK3 1433 [1483, 2442, 16564, 184499, 4074, 339, 2448505479] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1483 : certOK3 1433 [1483, 2442, 16564, 184499, 4074, 339, 2448505479] = true := ok1433_1483C.down
private def ok1433_1487C : PLift (certOK3 1433 [1487, 2438, 16519, 183016, 4078, 340, 2455100763, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1487 : certOK3 1433 [1487, 2438, 16519, 183016, 4078, 340, 2455100763, 4074] = true := ok1433_1487C.down
private def ok1433_1489C : PLift (certOK3 1433 [1489, 2436, 16497, 182281, 4080, 340, 2458398405] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1489 : certOK3 1433 [1489, 2436, 16497, 182281, 4080, 340, 2458398405] = true := ok1433_1489C.down
private def ok1433_1493C : PLift (certOK3 1433 [1493, 2433, 16453, 180822, 4084, 340, 2464993689] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1493 : certOK3 1433 [1493, 2433, 16453, 180822, 4084, 340, 2464993689] = true := ok1433_1493C.down
private def ok1433_1499C : PLift (certOK3 1433 [1499, 2427, 16387, 178662, 4090, 341, 2474886615] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1499 : certOK3 1433 [1499, 2427, 16387, 178662, 4090, 341, 2474886615] = true := ok1433_1499C.down
private def ok1433_1511C : PLift (certOK3 1433 [1511, 2417, 16257, 174444, 4102, 342, 2494672467] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1511 : certOK3 1433 [1511, 2417, 16257, 174444, 4102, 342, 2494672467] = true := ok1433_1511C.down
private def ok1433_1523C : PLift (certOK3 1433 [1523, 2407, 16129, 170359, 4114, 343, 2514458319, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1523 : certOK3 1433 [1523, 2407, 16129, 170359, 4114, 343, 2514458319, 4110] = true := ok1433_1523C.down
private def ok1433_1531C : PLift (certOK3 1433 [1531, 2400, 16045, 167706, 4122, 343, 2527648887] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1531 : certOK3 1433 [1531, 2400, 16045, 167706, 4122, 343, 2527648887] = true := ok1433_1531C.down
private def ok1433_1543C : PLift (certOK3 1433 [1543, 2391, 15920, 163828, 4134, 344, 2547434739] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1543 : certOK3 1433 [1543, 2391, 15920, 163828, 4134, 344, 2547434739] = true := ok1433_1543C.down
private def ok1433_1549C : PLift (certOK3 1433 [1549, 2386, 15859, 161934, 4140, 345, 2557327665] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1549 : certOK3 1433 [1549, 2386, 15859, 161934, 4140, 345, 2557327665] = true := ok1433_1549C.down
private def ok1433_1553C : PLift (certOK3 1433 [1553, 2383, 15818, 160688, 4144, 345, 2563922949] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1553 : certOK3 1433 [1553, 2383, 15818, 160688, 4144, 345, 2563922949] = true := ok1433_1553C.down
private def ok1433_1559C : PLift (certOK3 1433 [1559, 2378, 15757, 158842, 4150, 346, 2573815875] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1559 : certOK3 1433 [1559, 2378, 15757, 158842, 4150, 346, 2573815875] = true := ok1433_1559C.down
private def ok1433_1567C : PLift (certOK3 1433 [1567, 2372, 15677, 156425, 4158, 346, 2587006443] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1567 : certOK3 1433 [1567, 2372, 15677, 156425, 4158, 346, 2587006443] = true := ok1433_1567C.down
private def ok1433_1571C : PLift (certOK3 1433 [1571, 2369, 15637, 155234, 4162, 347, 2593601727] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1571 : certOK3 1433 [1571, 2369, 15637, 155234, 4162, 347, 2593601727] = true := ok1433_1571C.down
private def ok1433_1579C : PLift (certOK3 1433 [1579, 2363, 15558, 152890, 4170, 347, 2606792295] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1579 : certOK3 1433 [1579, 2363, 15558, 152890, 4170, 347, 2606792295] = true := ok1433_1579C.down
private def ok1433_1583C : PLift (certOK3 1433 [1583, 2360, 15518, 151735, 4174, 348, 2613387579] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1583 : certOK3 1433 [1583, 2360, 15518, 151735, 4174, 348, 2613387579] = true := ok1433_1583C.down
private def ok1433_1597C : PLift (certOK3 1433 [1597, 2349, 15382, 147784, 4188, 349, 2636471073, 4182] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1597 : certOK3 1433 [1597, 2349, 15382, 147784, 4188, 349, 2636471073, 4182] = true := ok1433_1597C.down
private def ok1433_1601C : PLift (certOK3 1433 [1601, 2347, 15344, 146681, 4192, 349, 2643066357] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1601 : certOK3 1433 [1601, 2347, 15344, 146681, 4192, 349, 2643066357] = true := ok1433_1601C.down
private def ok1433_1607C : PLift (certOK3 1433 [1607, 2342, 15287, 145046, 4198, 350, 2652959283] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1607 : certOK3 1433 [1607, 2342, 15287, 145046, 4198, 350, 2652959283] = true := ok1433_1607C.down
private def ok1433_1609C : PLift (certOK3 1433 [1609, 2341, 15268, 144506, 4200, 350, 2656256925] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1609 : certOK3 1433 [1609, 2341, 15268, 144506, 4200, 350, 2656256925] = true := ok1433_1609C.down
private def ok1433_1613C : PLift (certOK3 1433 [1613, 2338, 15230, 143435, 4204, 350, 2662852209] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1613 : certOK3 1433 [1613, 2338, 15230, 143435, 4204, 350, 2662852209] = true := ok1433_1613C.down
private def ok1433_1619C : PLift (certOK3 1433 [1619, 2334, 15173, 141849, 4210, 351, 2672745135] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1619 : certOK3 1433 [1619, 2334, 15173, 141849, 4210, 351, 2672745135] = true := ok1433_1619C.down
private def ok1433_1621C : PLift (certOK3 1433 [1621, 2333, 15155, 141325, 4212, 351, 2676042777, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1621 : certOK3 1433 [1621, 2333, 15155, 141325, 4212, 351, 2676042777, 4206] = true := ok1433_1621C.down
private def ok1433_1627C : PLift (certOK3 1433 [1627, 2328, 15099, 139769, 4218, 351, 2685935703] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1627 : certOK3 1433 [1627, 2328, 15099, 139769, 4218, 351, 2685935703] = true := ok1433_1627C.down
private def ok1433_1637C : PLift (certOK3 1433 [1637, 2322, 15007, 137226, 4228, 352, 2702423913] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1637 : certOK3 1433 [1637, 2322, 15007, 137226, 4228, 352, 2702423913] = true := ok1433_1637C.down
private def ok1433_1657C : PLift (certOK3 1433 [1657, 2308, 14826, 132323, 4248, 354, 2735400333, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1657 : certOK3 1433 [1657, 2308, 14826, 132323, 4248, 354, 2735400333, 4242] = true := ok1433_1657C.down
private def ok1433_1663C : PLift (certOK3 1433 [1663, 2305, 14772, 130898, 4254, 354, 2745293259] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1663 : certOK3 1433 [1663, 2305, 14772, 130898, 4254, 354, 2745293259] = true := ok1433_1663C.down
private def ok1433_1667C : PLift (certOK3 1433 [1667, 2302, 14737, 129959, 4258, 355, 2751888543, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1667 : certOK3 1433 [1667, 2302, 14737, 129959, 4258, 355, 2751888543, 4254] = true := ok1433_1667C.down
private def ok1433_1669C : PLift (certOK3 1433 [1669, 2301, 14719, 129493, 4260, 355, 2755186185] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1669 : certOK3 1433 [1669, 2301, 14719, 129493, 4260, 355, 2755186185] = true := ok1433_1669C.down
private def ok1433_1693C : PLift (certOK3 1433 [1693, 2286, 14511, 124070, 4284, 357, 2794757889] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1693 : certOK3 1433 [1693, 2286, 14511, 124070, 4284, 357, 2794757889] = true := ok1433_1693C.down
private def ok1433_1697C : PLift (certOK3 1433 [1697, 2283, 14476, 123195, 4288, 357, 2801353173] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1697 : certOK3 1433 [1697, 2283, 14476, 123195, 4288, 357, 2801353173] = true := ok1433_1697C.down
private def ok1433_1699C : PLift (certOK3 1433 [1699, 2282, 14459, 122761, 4290, 357, 2804650815] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1699 : certOK3 1433 [1699, 2282, 14459, 122761, 4290, 357, 2804650815] = true := ok1433_1699C.down
private def ok1433_1709C : PLift (certOK3 1433 [1709, 2276, 14375, 120621, 4297, 358, 2821139025] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1709 : certOK3 1433 [1709, 2276, 14375, 120621, 4297, 358, 2821139025] = true := ok1433_1709C.down
private def ok1433_1721C : PLift (certOK3 1433 [1721, 2269, 14275, 118119, 4302, 358, 2840924877] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1721 : certOK3 1433 [1721, 2269, 14275, 118119, 4302, 358, 2840924877] = true := ok1433_1721C.down
private def ok1433_1723C : PLift (certOK3 1433 [1723, 2268, 14258, 117708, 1158, 96, 2844222519] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1723 : certOK3 1433 [1723, 2268, 14258, 117708, 1158, 96, 2844222519] = true := ok1433_1723C.down
private def ok1433_1733C : PLift (certOK3 1433 [1733, 2262, 14176, 115685, 1158, 96, 2860710729] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1733 : certOK3 1433 [1733, 2262, 14176, 115685, 1158, 96, 2860710729] = true := ok1433_1733C.down
private def ok1433_1741C : PLift (certOK3 1433 [1741, 2258, 14111, 114099, 1158, 96, 2873901297] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1741 : certOK3 1433 [1741, 2258, 14111, 114099, 1158, 96, 2873901297] = true := ok1433_1741C.down
private def ok1433_1747C : PLift (certOK3 1433 [1747, 2254, 14062, 112929, 1158, 96, 2883794223] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1747 : certOK3 1433 [1747, 2254, 14062, 112929, 1158, 96, 2883794223] = true := ok1433_1747C.down
private def ok1433_1753C : PLift (certOK3 1433 [1753, 2251, 14014, 111775, 1158, 96, 2893687149] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1753 : certOK3 1433 [1753, 2251, 14014, 111775, 1158, 96, 2893687149] = true := ok1433_1753C.down
private def ok1433_1759C : PLift (certOK3 1433 [1759, 2248, 13967, 110636, 1158, 96, 2903580075] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1759 : certOK3 1433 [1759, 2248, 13967, 110636, 1158, 96, 2903580075] = true := ok1433_1759C.down
private def ok1433_1777C : PLift (certOK3 1433 [1777, 2238, 13825, 107312, 1158, 96, 2933258853] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1777 : certOK3 1433 [1777, 2238, 13825, 107312, 1158, 96, 2933258853] = true := ok1433_1777C.down
private def ok1433_1783C : PLift (certOK3 1433 [1783, 2235, 13779, 106233, 1158, 96, 2943151779] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1783 : certOK3 1433 [1783, 2235, 13779, 106233, 1158, 96, 2943151779] = true := ok1433_1783C.down
private def ok1433_1787C : PLift (certOK3 1433 [1787, 2233, 13748, 105522, 1158, 96, 2949747063] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1787 : certOK3 1433 [1787, 2233, 13748, 105522, 1158, 96, 2949747063] = true := ok1433_1787C.down
private def ok1433_1789C : PLift (certOK3 1433 [1789, 2232, 13732, 105169, 1158, 96, 2953044705] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1789 : certOK3 1433 [1789, 2232, 13732, 105169, 1158, 96, 2953044705] = true := ok1433_1789C.down
private def ok1433_1801C : PLift (certOK3 1433 [1801, 2226, 13641, 103083, 1158, 96, 2972830557] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1801 : certOK3 1433 [1801, 2226, 13641, 103083, 1158, 96, 2972830557] = true := ok1433_1801C.down
private def ok1433_1811C : PLift (certOK3 1433 [1811, 2221, 13566, 101387, 1158, 96, 2989318767] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1811 : certOK3 1433 [1811, 2221, 13566, 101387, 1158, 96, 2989318767] = true := ok1433_1811C.down
private def ok1433_1823C : PLift (certOK3 1433 [1823, 2215, 13477, 99400, 1158, 96, 3009104619] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1823 : certOK3 1433 [1823, 2215, 13477, 99400, 1158, 96, 3009104619] = true := ok1433_1823C.down
private def ok1433_1831C : PLift (certOK3 1433 [1831, 2211, 13418, 98104, 1158, 96, 3022295187] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1831 : certOK3 1433 [1831, 2211, 13418, 98104, 1158, 96, 3022295187] = true := ok1433_1831C.down
private def ok1433_1847C : PLift (certOK3 1433 [1847, 2203, 13301, 95579, 1158, 96, 3048676323] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1847 : certOK3 1433 [1847, 2203, 13301, 95579, 1158, 96, 3048676323] = true := ok1433_1847C.down
private def ok1433_1861C : PLift (certOK3 1433 [1861, 2196, 13201, 93441, 1158, 96, 3071759817] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1861 : certOK3 1433 [1861, 2196, 13201, 93441, 1158, 96, 3071759817] = true := ok1433_1861C.down
private def ok1433_1867C : PLift (certOK3 1433 [1867, 2194, 13159, 92544, 1158, 96, 3081652743] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1867 : certOK3 1433 [1867, 2194, 13159, 92544, 1158, 96, 3081652743] = true := ok1433_1867C.down
private def ok1433_1871C : PLift (certOK3 1433 [1871, 2192, 13131, 91952, 1158, 96, 3088248027] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1871 : certOK3 1433 [1871, 2192, 13131, 91952, 1158, 96, 3088248027] = true := ok1433_1871C.down
private def ok1433_1873C : PLift (certOK3 1433 [1873, 2191, 13117, 91658, 1158, 96, 3091545669] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1873 : certOK3 1433 [1873, 2191, 13117, 91658, 1158, 96, 3091545669] = true := ok1433_1873C.down
private def ok1433_1877C : PLift (certOK3 1433 [1877, 2189, 13089, 91074, 1158, 96, 3098140953] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1877 : certOK3 1433 [1877, 2189, 13089, 91074, 1158, 96, 3098140953] = true := ok1433_1877C.down
private def ok1433_1879C : PLift (certOK3 1433 [1879, 2188, 13075, 90784, 1158, 96, 3101438595] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1879 : certOK3 1433 [1879, 2188, 13075, 90784, 1158, 96, 3101438595] = true := ok1433_1879C.down
private def ok1433_1889C : PLift (certOK3 1433 [1889, 2184, 13006, 89351, 1158, 96, 3117926805] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1889 : certOK3 1433 [1889, 2184, 13006, 89351, 1158, 96, 3117926805] = true := ok1433_1889C.down
private def ok1433_1901C : PLift (certOK3 1433 [1901, 2178, 12924, 87671, 1158, 96, 3137712657] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1901 : certOK3 1433 [1901, 2178, 12924, 87671, 1158, 96, 3137712657] = true := ok1433_1901C.down
private def ok1433_1907C : PLift (certOK3 1433 [1907, 2176, 12883, 86847, 1158, 96, 3147605583] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1907 : certOK3 1433 [1907, 2176, 12883, 86847, 1158, 96, 3147605583] = true := ok1433_1907C.down
private def ok1433_1913C : PLift (certOK3 1433 [1913, 2173, 12843, 86034, 1158, 96, 3157498509] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1913 : certOK3 1433 [1913, 2173, 12843, 86034, 1158, 96, 3157498509] = true := ok1433_1913C.down
private def ok1433_1931C : PLift (certOK3 1433 [1931, 2166, 12723, 83653, 1158, 96, 3187177287] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1931 : certOK3 1433 [1931, 2166, 12723, 83653, 1158, 96, 3187177287] = true := ok1433_1931C.down
private def ok1433_1933C : PLift (certOK3 1433 [1933, 2165, 12710, 83393, 1158, 96, 3190474929] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1933 : certOK3 1433 [1933, 2165, 12710, 83393, 1158, 96, 3190474929] = true := ok1433_1933C.down
private def ok1433_1949C : PLift (certOK3 1433 [1949, 2158, 12606, 81359, 1158, 96, 3216856065] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1949 : certOK3 1433 [1949, 2158, 12606, 81359, 1158, 96, 3216856065] = true := ok1433_1949C.down
private def ok1433_1951C : PLift (certOK3 1433 [1951, 2157, 12593, 81109, 1158, 96, 3220153707] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1951 : certOK3 1433 [1951, 2157, 12593, 81109, 1158, 96, 3220153707] = true := ok1433_1951C.down
private def ok1433_1973C : PLift (certOK3 1433 [1973, 2148, 12452, 78428, 1158, 96, 3256427769] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1973 : certOK3 1433 [1973, 2148, 12452, 78428, 1158, 96, 3256427769] = true := ok1433_1973C.down
private def ok1433_1979C : PLift (certOK3 1433 [1979, 2146, 12415, 77718, 1158, 96, 3266320695] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1979 : certOK3 1433 [1979, 2146, 12415, 77718, 1158, 96, 3266320695] = true := ok1433_1979C.down
private def ok1433_1987C : PLift (certOK3 1433 [1987, 2143, 12365, 76784, 1158, 96, 3279511263] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1987 : certOK3 1433 [1987, 2143, 12365, 76784, 1158, 96, 3279511263] = true := ok1433_1987C.down
private def ok1433_1993C : PLift (certOK3 1433 [1993, 2141, 12328, 76093, 1158, 96, 3289404189] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1993 : certOK3 1433 [1993, 2141, 12328, 76093, 1158, 96, 3289404189] = true := ok1433_1993C.down
private def ok1433_1997C : PLift (certOK3 1433 [1997, 2139, 12303, 75637, 1158, 96, 3295999473] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1997 : certOK3 1433 [1997, 2139, 12303, 75637, 1158, 96, 3295999473] = true := ok1433_1997C.down
private def ok1433_1999C : PLift (certOK3 1433 [1999, 2138, 12291, 75411, 1158, 96, 3299297115] = true) := ⟨by decide +kernel⟩
private lemma ok1433_1999 : certOK3 1433 [1999, 2138, 12291, 75411, 1158, 96, 3299297115] = true := ok1433_1999C.down
private def ok1433_2003C : PLift (certOK3 1433 [2003, 2137, 12266, 74960, 1158, 96, 3305892399] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2003 : certOK3 1433 [2003, 2137, 12266, 74960, 1158, 96, 3305892399] = true := ok1433_2003C.down
private def ok1433_2011C : PLift (certOK3 1433 [2011, 2134, 12217, 74070, 1158, 96, 3319082967] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2011 : certOK3 1433 [2011, 2134, 12217, 74070, 1158, 96, 3319082967] = true := ok1433_2011C.down
private def ok1433_2017C : PLift (certOK3 1433 [2017, 2132, 12181, 73412, 1158, 96, 3328975893] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2017 : certOK3 1433 [2017, 2132, 12181, 73412, 1158, 96, 3328975893] = true := ok1433_2017C.down
private def ok1433_2027C : PLift (certOK3 1433 [2027, 2128, 12121, 72332, 1158, 96, 3345464103] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2027 : certOK3 1433 [2027, 2128, 12121, 72332, 1158, 96, 3345464103] = true := ok1433_2027C.down
private def ok1433_2029C : PLift (certOK3 1433 [2029, 2127, 12109, 72118, 1158, 96, 3348761745] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2029 : certOK3 1433 [2029, 2127, 12109, 72118, 1158, 96, 3348761745] = true := ok1433_2029C.down
private def ok1433_2039C : PLift (certOK3 1433 [2039, 2123, 12050, 71063, 1158, 96, 3365249955] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2039 : certOK3 1433 [2039, 2123, 12050, 71063, 1158, 96, 3365249955] = true := ok1433_2039C.down
private def ok1433_2053C : PLift (certOK3 1433 [2053, 2118, 11968, 69621, 1158, 96, 3388333449] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2053 : certOK3 1433 [2053, 2118, 11968, 69621, 1158, 96, 3388333449] = true := ok1433_2053C.down
private def ok1433_2063C : PLift (certOK3 1433 [2063, 2115, 11910, 68614, 1158, 96, 3404821659] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2063 : certOK3 1433 [2063, 2115, 11910, 68614, 1158, 96, 3404821659] = true := ok1433_2063C.down
private def ok1433_2069C : PLift (certOK3 1433 [2069, 2113, 11875, 68020, 1158, 96, 3414714585] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2069 : certOK3 1433 [2069, 2113, 11875, 68020, 1158, 96, 3414714585] = true := ok1433_2069C.down
private def ok1433_2081C : PLift (certOK3 1433 [2081, 2109, 11807, 66851, 1158, 96, 3434500437] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2081 : certOK3 1433 [2081, 2109, 11807, 66851, 1158, 96, 3434500437] = true := ok1433_2081C.down
private def ok1433_2083C : PLift (certOK3 1433 [2083, 2108, 11795, 66659, 1158, 96, 3437798079] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2083 : certOK3 1433 [2083, 2108, 11795, 66659, 1158, 96, 3437798079] = true := ok1433_2083C.down
private def ok1433_2087C : PLift (certOK3 1433 [2087, 2107, 11773, 66277, 1158, 96, 3444393363] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2087 : certOK3 1433 [2087, 2107, 11773, 66277, 1158, 96, 3444393363] = true := ok1433_2087C.down
private def ok1433_2089C : PLift (certOK3 1433 [2089, 2106, 11761, 66087, 1158, 96, 3447691005] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2089 : certOK3 1433 [2089, 2106, 11761, 66087, 1158, 96, 3447691005] = true := ok1433_2089C.down
private def ok1433_2099C : PLift (certOK3 1433 [2099, 2103, 11705, 65147, 1158, 96, 3464179215] = true) := ⟨by decide +kernel⟩
private lemma ok1433_2099 : certOK3 1433 [2099, 2103, 11705, 65147, 1158, 96, 3464179215] = true := ok1433_2099C.down

private def window1433C : PLift (windowOK4 1433 1435 2100 [1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] = true) := ⟨by decide +kernel⟩

private lemma chain1433 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1433,1,false)] (1433 + 2) 4 (10^21) := by
  refine linkG4 window1433C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1433_1439, boxG3 ok1433_1447, boxG3 ok1433_1451, boxG3 ok1433_1453, boxG3 ok1433_1459, boxG3 ok1433_1471, boxG3 ok1433_1481, boxG3 ok1433_1483, boxG3 ok1433_1487, boxG3 ok1433_1489, boxG3 ok1433_1493, boxG3 ok1433_1499, boxG3 ok1433_1511, boxG3 ok1433_1523, boxG3 ok1433_1531, boxG3 ok1433_1543, boxG3 ok1433_1549, boxG3 ok1433_1553, boxG3 ok1433_1559, boxG3 ok1433_1567, boxG3 ok1433_1571, boxG3 ok1433_1579, boxG3 ok1433_1583, boxG3 ok1433_1597, boxG3 ok1433_1601, boxG3 ok1433_1607, boxG3 ok1433_1609, boxG3 ok1433_1613, boxG3 ok1433_1619, boxG3 ok1433_1621, boxG3 ok1433_1627, boxG3 ok1433_1637, boxG3 ok1433_1657, boxG3 ok1433_1663, boxG3 ok1433_1667, boxG3 ok1433_1669, boxG3 ok1433_1693, boxG3 ok1433_1697, boxG3 ok1433_1699, boxG3 ok1433_1709, boxG3 ok1433_1721, boxG3 ok1433_1723, boxG3 ok1433_1733, boxG3 ok1433_1741, boxG3 ok1433_1747, boxG3 ok1433_1753, boxG3 ok1433_1759, boxG3 ok1433_1777, boxG3 ok1433_1783, boxG3 ok1433_1787, boxG3 ok1433_1789, boxG3 ok1433_1801, boxG3 ok1433_1811, boxG3 ok1433_1823, boxG3 ok1433_1831, boxG3 ok1433_1847, boxG3 ok1433_1861, boxG3 ok1433_1867, boxG3 ok1433_1871, boxG3 ok1433_1873, boxG3 ok1433_1877, boxG3 ok1433_1879, boxG3 ok1433_1889, boxG3 ok1433_1901, boxG3 ok1433_1907, boxG3 ok1433_1913, boxG3 ok1433_1931, boxG3 ok1433_1933, boxG3 ok1433_1949, boxG3 ok1433_1951, boxG3 ok1433_1973, boxG3 ok1433_1979, boxG3 ok1433_1987, boxG3 ok1433_1993, boxG3 ok1433_1997, boxG3 ok1433_1999, boxG3 ok1433_2003, boxG3 ok1433_2011, boxG3 ok1433_2017, boxG3 ok1433_2027, boxG3 ok1433_2029, boxG3 ok1433_2039, boxG3 ok1433_2053, boxG3 ok1433_2063, boxG3 ok1433_2069, boxG3 ok1433_2081, boxG3 ok1433_2083, boxG3 ok1433_2087, boxG3 ok1433_2089, boxG3 ok1433_2099]

private def ok1439_1447C : PLift (certOK3 1439 [1447, 2470, 16940, 197767, 4044, 337, 2399137365] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1447 : certOK3 1439 [1447, 2470, 16940, 197767, 4044, 337, 2399137365] = true := ok1439_1447C.down
private def ok1439_1451C : PLift (certOK3 1439 [1451, 2466, 16894, 196138, 4048, 337, 2405760225] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1451 : certOK3 1439 [1451, 2466, 16894, 196138, 4048, 337, 2405760225] = true := ok1439_1451C.down
private def ok1439_1453C : PLift (certOK3 1439 [1453, 2464, 16870, 195331, 4050, 337, 2409071655] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1453 : certOK3 1439 [1453, 2464, 16870, 195331, 4050, 337, 2409071655] = true := ok1439_1453C.down
private def ok1439_1459C : PLift (certOK3 1439 [1459, 2458, 16801, 192934, 4056, 338, 2419005945] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1459 : certOK3 1439 [1459, 2458, 16801, 192934, 4056, 338, 2419005945] = true := ok1439_1459C.down
private def ok1439_1471C : PLift (certOK3 1439 [1471, 2447, 16664, 188257, 4068, 339, 2438874525] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1471 : certOK3 1439 [1471, 2447, 16664, 188257, 4068, 339, 2438874525] = true := ok1439_1471C.down
private def ok1439_1481C : PLift (certOK3 1439 [1481, 2438, 16552, 184474, 4078, 340, 2455431675] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1481 : certOK3 1439 [1481, 2438, 16552, 184474, 4078, 340, 2455431675] = true := ok1439_1481C.down
private def ok1439_1483C : PLift (certOK3 1439 [1483, 2436, 16529, 183730, 4080, 340, 2458743105] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1483 : certOK3 1439 [1483, 2436, 16529, 183730, 4080, 340, 2458743105] = true := ok1439_1483C.down
private def ok1439_1487C : PLift (certOK3 1439 [1487, 2432, 16485, 182253, 4084, 340, 2465365965] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1487 : certOK3 1439 [1487, 2432, 16485, 182253, 4084, 340, 2465365965] = true := ok1439_1487C.down
private def ok1439_1489C : PLift (certOK3 1439 [1489, 2431, 16463, 181521, 4086, 340, 2468677395] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1489 : certOK3 1439 [1489, 2431, 16463, 181521, 4086, 340, 2468677395] = true := ok1439_1489C.down
private def ok1439_1493C : PLift (certOK3 1439 [1493, 2427, 16419, 180068, 4090, 341, 2475300255] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1493 : certOK3 1439 [1493, 2427, 16419, 180068, 4090, 341, 2475300255] = true := ok1439_1493C.down
private def ok1439_1499C : PLift (certOK3 1439 [1499, 2422, 16353, 177917, 4096, 341, 2485234545] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1499 : certOK3 1439 [1499, 2422, 16353, 177917, 4096, 341, 2485234545] = true := ok1439_1499C.down
private def ok1439_1511C : PLift (certOK3 1439 [1511, 2411, 16223, 173717, 4108, 342, 2505103125] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1511 : certOK3 1439 [1511, 2411, 16223, 173717, 4108, 342, 2505103125] = true := ok1439_1511C.down
private def ok1439_1523C : PLift (certOK3 1439 [1523, 2401, 16096, 169648, 4120, 343, 2524971705] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1523 : certOK3 1439 [1523, 2401, 16096, 169648, 4120, 343, 2524971705] = true := ok1439_1523C.down
private def ok1439_1531C : PLift (certOK3 1439 [1531, 2395, 16012, 167006, 4128, 344, 2538217425] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1531 : certOK3 1439 [1531, 2395, 16012, 167006, 4128, 344, 2538217425] = true := ok1439_1531C.down
private def ok1439_1543C : PLift (certOK3 1439 [1543, 2385, 15887, 163145, 4140, 345, 2558086005] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1543 : certOK3 1439 [1543, 2385, 15887, 163145, 4140, 345, 2558086005] = true := ok1439_1543C.down
private def ok1439_1549C : PLift (certOK3 1439 [1549, 2380, 15826, 161259, 4146, 345, 2568020295] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1549 : certOK3 1439 [1549, 2380, 15826, 161259, 4146, 345, 2568020295] = true := ok1439_1549C.down
private def ok1439_1553C : PLift (certOK3 1439 [1553, 2377, 15785, 160018, 4150, 346, 2574643155] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1553 : certOK3 1439 [1553, 2377, 15785, 160018, 4150, 346, 2574643155] = true := ok1439_1553C.down
private def ok1439_1559C : PLift (certOK3 1439 [1559, 2372, 15724, 158180, 4156, 346, 2584577445] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1559 : certOK3 1439 [1559, 2372, 15724, 158180, 4156, 346, 2584577445] = true := ok1439_1559C.down
private def ok1439_1567C : PLift (certOK3 1439 [1567, 2366, 15644, 155772, 4164, 347, 2597823165] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1567 : certOK3 1439 [1567, 2366, 15644, 155772, 4164, 347, 2597823165] = true := ok1439_1567C.down
private def ok1439_1571C : PLift (certOK3 1439 [1571, 2363, 15604, 154587, 4168, 347, 2604446025] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1571 : certOK3 1439 [1571, 2363, 15604, 154587, 4168, 347, 2604446025] = true := ok1439_1571C.down
private def ok1439_1579C : PLift (certOK3 1439 [1579, 2357, 15525, 152252, 4176, 348, 2617691745, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1579 : certOK3 1439 [1579, 2357, 15525, 152252, 4176, 348, 2617691745, 4170] = true := ok1439_1579C.down
private def ok1439_1583C : PLift (certOK3 1439 [1583, 2354, 15486, 151102, 4180, 348, 2624314605] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1583 : certOK3 1439 [1583, 2354, 15486, 151102, 4180, 348, 2624314605] = true := ok1439_1583C.down
private def ok1439_1597C : PLift (certOK3 1439 [1597, 2344, 15350, 147168, 4194, 349, 2647494615] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1597 : certOK3 1439 [1597, 2344, 15350, 147168, 4194, 349, 2647494615] = true := ok1439_1597C.down
private def ok1439_1601C : PLift (certOK3 1439 [1601, 2341, 15312, 146069, 4198, 350, 2654117475] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1601 : certOK3 1439 [1601, 2341, 15312, 146069, 4198, 350, 2654117475] = true := ok1439_1601C.down
private def ok1439_1607C : PLift (certOK3 1439 [1607, 2337, 15255, 144441, 4204, 350, 2664051765] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1607 : certOK3 1439 [1607, 2337, 15255, 144441, 4204, 350, 2664051765] = true := ok1439_1607C.down
private def ok1439_1609C : PLift (certOK3 1439 [1609, 2336, 15236, 143904, 4206, 350, 2667363195] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1609 : certOK3 1439 [1609, 2336, 15236, 143904, 4206, 350, 2667363195] = true := ok1439_1609C.down
private def ok1439_1613C : PLift (certOK3 1439 [1613, 2333, 15198, 142837, 4210, 351, 2673986055] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1613 : certOK3 1439 [1613, 2333, 15198, 142837, 4210, 351, 2673986055] = true := ok1439_1613C.down
private def ok1439_1619C : PLift (certOK3 1439 [1619, 2329, 15142, 141257, 4216, 351, 2683920345] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1619 : certOK3 1439 [1619, 2329, 15142, 141257, 4216, 351, 2683920345] = true := ok1439_1619C.down
private def ok1439_1621C : PLift (certOK3 1439 [1621, 2327, 15123, 140736, 4218, 351, 2687231775] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1621 : certOK3 1439 [1621, 2327, 15123, 140736, 4218, 351, 2687231775] = true := ok1439_1621C.down
private def ok1439_1627C : PLift (certOK3 1439 [1627, 2323, 15067, 139186, 4224, 352, 2697166065] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1627 : certOK3 1439 [1627, 2323, 15067, 139186, 4224, 352, 2697166065] = true := ok1439_1627C.down
private def ok1439_1637C : PLift (certOK3 1439 [1637, 2316, 14975, 136654, 4234, 353, 2713723215] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1637 : certOK3 1439 [1637, 2316, 14975, 136654, 4234, 353, 2713723215] = true := ok1439_1637C.down
private def ok1439_1657C : PLift (certOK3 1439 [1657, 2303, 14795, 131771, 4254, 354, 2746837515] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1657 : certOK3 1439 [1657, 2303, 14795, 131771, 4254, 354, 2746837515] = true := ok1439_1657C.down
private def ok1439_1663C : PLift (certOK3 1439 [1663, 2299, 14741, 130352, 4260, 355, 2756771805] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1663 : certOK3 1439 [1663, 2299, 14741, 130352, 4260, 355, 2756771805] = true := ok1439_1663C.down
private def ok1439_1667C : PLift (certOK3 1439 [1667, 2297, 14706, 129417, 4264, 355, 2763394665] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1667 : certOK3 1439 [1667, 2297, 14706, 129417, 4264, 355, 2763394665] = true := ok1439_1667C.down
private def ok1439_1669C : PLift (certOK3 1439 [1669, 2296, 14688, 128953, 4266, 355, 2766706095] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1669 : certOK3 1439 [1669, 2296, 14688, 128953, 4266, 355, 2766706095] = true := ok1439_1669C.down
private def ok1439_1693C : PLift (certOK3 1439 [1693, 2281, 14480, 123552, 4290, 357, 2806443255] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1693 : certOK3 1439 [1693, 2281, 14480, 123552, 4290, 357, 2806443255] = true := ok1439_1693C.down
private def ok1439_1697C : PLift (certOK3 1439 [1697, 2278, 14446, 122682, 4294, 358, 2813066115, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1697 : certOK3 1439 [1697, 2278, 14446, 122682, 4294, 358, 2813066115, 4290] = true := ok1439_1697C.down
private def ok1439_1699C : PLift (certOK3 1439 [1699, 2277, 14429, 122249, 4296, 358, 2816377545, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1699 : certOK3 1439 [1699, 2277, 14429, 122249, 4296, 358, 2816377545, 4290] = true := ok1439_1699C.down
private def ok1439_1709C : PLift (certOK3 1439 [1709, 2271, 14345, 120118, 4306, 359, 2832934695] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1709 : certOK3 1439 [1709, 2271, 14345, 120118, 4306, 359, 2832934695] = true := ok1439_1709C.down
private def ok1439_1721C : PLift (certOK3 1439 [1721, 2264, 14245, 117626, 4315, 360, 2852803275] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1721 : certOK3 1439 [1721, 2264, 14245, 117626, 4315, 360, 2852803275] = true := ok1439_1721C.down
private def ok1439_1723C : PLift (certOK3 1439 [1723, 2263, 14228, 117217, 4320, 360, 2856114705] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1723 : certOK3 1439 [1723, 2263, 14228, 117217, 4320, 360, 2856114705] = true := ok1439_1723C.down
private def ok1439_1733C : PLift (certOK3 1439 [1733, 2257, 14146, 115202, 4320, 360, 2872671855] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1733 : certOK3 1439 [1733, 2257, 14146, 115202, 4320, 360, 2872671855] = true := ok1439_1733C.down
private def ok1439_1741C : PLift (certOK3 1439 [1741, 2253, 14081, 113623, 1158, 96, 2885917575] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1741 : certOK3 1439 [1741, 2253, 14081, 113623, 1158, 96, 2885917575] = true := ok1439_1741C.down
private def ok1439_1747C : PLift (certOK3 1439 [1747, 2249, 14033, 112458, 1158, 96, 2895851865] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1747 : certOK3 1439 [1747, 2249, 14033, 112458, 1158, 96, 2895851865] = true := ok1439_1747C.down
private def ok1439_1753C : PLift (certOK3 1439 [1753, 2246, 13985, 111309, 1158, 96, 2905786155] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1753 : certOK3 1439 [1753, 2246, 13985, 111309, 1158, 96, 2905786155] = true := ok1439_1753C.down
private def ok1439_1759C : PLift (certOK3 1439 [1759, 2243, 13937, 110175, 1158, 96, 2915720445] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1759 : certOK3 1439 [1759, 2243, 13937, 110175, 1158, 96, 2915720445] = true := ok1439_1759C.down
private def ok1439_1777C : PLift (certOK3 1439 [1777, 2233, 13796, 106864, 1158, 96, 2945523315] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1777 : certOK3 1439 [1777, 2233, 13796, 106864, 1158, 96, 2945523315] = true := ok1439_1777C.down
private def ok1439_1783C : PLift (certOK3 1439 [1783, 2230, 13750, 105790, 1158, 96, 2955457605] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1783 : certOK3 1439 [1783, 2230, 13750, 105790, 1158, 96, 2955457605] = true := ok1439_1783C.down
private def ok1439_1787C : PLift (certOK3 1439 [1787, 2228, 13719, 105082, 1158, 96, 2962080465] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1787 : certOK3 1439 [1787, 2228, 13719, 105082, 1158, 96, 2962080465] = true := ok1439_1787C.down
private def ok1439_1789C : PLift (certOK3 1439 [1789, 2227, 13704, 104730, 1158, 96, 2965391895] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1789 : certOK3 1439 [1789, 2227, 13704, 104730, 1158, 96, 2965391895] = true := ok1439_1789C.down
private def ok1439_1801C : PLift (certOK3 1439 [1801, 2221, 13613, 102653, 1158, 96, 2985260475] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1801 : certOK3 1439 [1801, 2221, 13613, 102653, 1158, 96, 2985260475] = true := ok1439_1801C.down
private def ok1439_1811C : PLift (certOK3 1439 [1811, 2216, 13537, 100964, 1158, 96, 3001817625] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1811 : certOK3 1439 [1811, 2216, 13537, 100964, 1158, 96, 3001817625] = true := ok1439_1811C.down
private def ok1439_1823C : PLift (certOK3 1439 [1823, 2210, 13448, 98985, 1158, 96, 3021686205] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1823 : certOK3 1439 [1823, 2210, 13448, 98985, 1158, 96, 3021686205] = true := ok1439_1823C.down
private def ok1439_1831C : PLift (certOK3 1439 [1831, 2206, 13390, 97695, 1158, 96, 3034931925] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1831 : certOK3 1439 [1831, 2206, 13390, 97695, 1158, 96, 3034931925] = true := ok1439_1831C.down
private def ok1439_1847C : PLift (certOK3 1439 [1847, 2198, 13274, 95181, 1158, 96, 3061423365] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1847 : certOK3 1439 [1847, 2198, 13274, 95181, 1158, 96, 3061423365] = true := ok1439_1847C.down
private def ok1439_1861C : PLift (certOK3 1439 [1861, 2192, 13174, 93051, 1158, 96, 3084603375] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1861 : certOK3 1439 [1861, 2192, 13174, 93051, 1158, 96, 3084603375] = true := ok1439_1861C.down
private def ok1439_1867C : PLift (certOK3 1439 [1867, 2189, 13132, 92158, 1158, 96, 3094537665] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1867 : certOK3 1439 [1867, 2189, 13132, 92158, 1158, 96, 3094537665] = true := ok1439_1867C.down
private def ok1439_1871C : PLift (certOK3 1439 [1871, 2187, 13104, 91569, 1158, 96, 3101160525] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1871 : certOK3 1439 [1871, 2187, 13104, 91569, 1158, 96, 3101160525] = true := ok1439_1871C.down
private def ok1439_1873C : PLift (certOK3 1439 [1873, 2186, 13090, 91276, 1158, 96, 3104471955] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1873 : certOK3 1439 [1873, 2186, 13090, 91276, 1158, 96, 3104471955] = true := ok1439_1873C.down
private def ok1439_1877C : PLift (certOK3 1439 [1877, 2184, 13062, 90694, 1158, 96, 3111094815] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1877 : certOK3 1439 [1877, 2184, 13062, 90694, 1158, 96, 3111094815] = true := ok1439_1877C.down
private def ok1439_1879C : PLift (certOK3 1439 [1879, 2184, 13048, 90405, 1158, 96, 3114406245] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1879 : certOK3 1439 [1879, 2184, 13048, 90405, 1158, 96, 3114406245] = true := ok1439_1879C.down
private def ok1439_1889C : PLift (certOK3 1439 [1889, 2179, 12979, 88979, 1158, 96, 3130963395] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1889 : certOK3 1439 [1889, 2179, 12979, 88979, 1158, 96, 3130963395] = true := ok1439_1889C.down
private def ok1439_1901C : PLift (certOK3 1439 [1901, 2174, 12897, 87306, 1158, 96, 3150831975] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1901 : certOK3 1439 [1901, 2174, 12897, 87306, 1158, 96, 3150831975] = true := ok1439_1901C.down
private def ok1439_1907C : PLift (certOK3 1439 [1907, 2171, 12856, 86485, 1158, 96, 3160766265] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1907 : certOK3 1439 [1907, 2171, 12856, 86485, 1158, 96, 3160766265] = true := ok1439_1907C.down
private def ok1439_1913C : PLift (certOK3 1439 [1913, 2169, 12816, 85675, 1158, 96, 3170700555] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1913 : certOK3 1439 [1913, 2169, 12816, 85675, 1158, 96, 3170700555] = true := ok1439_1913C.down
private def ok1439_1931C : PLift (certOK3 1439 [1931, 2161, 12697, 83304, 1158, 96, 3200503425] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1931 : certOK3 1439 [1931, 2161, 12697, 83304, 1158, 96, 3200503425] = true := ok1439_1931C.down
private def ok1439_1933C : PLift (certOK3 1439 [1933, 2160, 12684, 83046, 1158, 96, 3203814855] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1933 : certOK3 1439 [1933, 2160, 12684, 83046, 1158, 96, 3203814855] = true := ok1439_1933C.down
private def ok1439_1949C : PLift (certOK3 1439 [1949, 2154, 12579, 81019, 1158, 96, 3230306295] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1949 : certOK3 1439 [1949, 2154, 12579, 81019, 1158, 96, 3230306295] = true := ok1439_1949C.down
private def ok1439_1951C : PLift (certOK3 1439 [1951, 2153, 12567, 80771, 1158, 96, 3233617725] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1951 : certOK3 1439 [1951, 2153, 12567, 80771, 1158, 96, 3233617725] = true := ok1439_1951C.down
private def ok1439_1973C : PLift (certOK3 1439 [1973, 2144, 12427, 78101, 1158, 96, 3270043455] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1973 : certOK3 1439 [1973, 2144, 12427, 78101, 1158, 96, 3270043455] = true := ok1439_1973C.down
private def ok1439_1979C : PLift (certOK3 1439 [1979, 2142, 12389, 77394, 1158, 96, 3279977745] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1979 : certOK3 1439 [1979, 2142, 12389, 77394, 1158, 96, 3279977745] = true := ok1439_1979C.down
private def ok1439_1987C : PLift (certOK3 1439 [1987, 2138, 12339, 76464, 1158, 96, 3293223465] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1987 : certOK3 1439 [1987, 2138, 12339, 76464, 1158, 96, 3293223465] = true := ok1439_1987C.down
private def ok1439_1993C : PLift (certOK3 1439 [1993, 2136, 12302, 75776, 1158, 96, 3303157755] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1993 : certOK3 1439 [1993, 2136, 12302, 75776, 1158, 96, 3303157755] = true := ok1439_1993C.down
private def ok1439_1997C : PLift (certOK3 1439 [1997, 2135, 12277, 75322, 1158, 96, 3309780615] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1997 : certOK3 1439 [1997, 2135, 12277, 75322, 1158, 96, 3309780615] = true := ok1439_1997C.down
private def ok1439_1999C : PLift (certOK3 1439 [1999, 2134, 12265, 75096, 1158, 96, 3313092045] = true) := ⟨by decide +kernel⟩
private lemma ok1439_1999 : certOK3 1439 [1999, 2134, 12265, 75096, 1158, 96, 3313092045] = true := ok1439_1999C.down
private def ok1439_2003C : PLift (certOK3 1439 [2003, 2132, 12240, 74648, 1158, 96, 3319714905] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2003 : certOK3 1439 [2003, 2132, 12240, 74648, 1158, 96, 3319714905] = true := ok1439_2003C.down
private def ok1439_2011C : PLift (certOK3 1439 [2011, 2129, 12192, 73761, 1158, 96, 3332960625] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2011 : certOK3 1439 [2011, 2129, 12192, 73761, 1158, 96, 3332960625] = true := ok1439_2011C.down
private def ok1439_2017C : PLift (certOK3 1439 [2017, 2127, 12156, 73106, 1158, 96, 3342894915] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2017 : certOK3 1439 [2017, 2127, 12156, 73106, 1158, 96, 3342894915] = true := ok1439_2017C.down
private def ok1439_2027C : PLift (certOK3 1439 [2027, 2123, 12096, 72030, 1158, 96, 3359452065] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2027 : certOK3 1439 [2027, 2123, 12096, 72030, 1158, 96, 3359452065] = true := ok1439_2027C.down
private def ok1439_2029C : PLift (certOK3 1439 [2029, 2123, 12084, 71818, 1158, 96, 3362763495] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2029 : certOK3 1439 [2029, 2123, 12084, 71818, 1158, 96, 3362763495] = true := ok1439_2029C.down
private def ok1439_2039C : PLift (certOK3 1439 [2039, 2119, 12024, 70767, 1158, 96, 3379320645] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2039 : certOK3 1439 [2039, 2119, 12024, 70767, 1158, 96, 3379320645] = true := ok1439_2039C.down
private def ok1439_2053C : PLift (certOK3 1439 [2053, 2114, 11943, 69331, 1158, 96, 3402500655] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2053 : certOK3 1439 [2053, 2114, 11943, 69331, 1158, 96, 3402500655] = true := ok1439_2053C.down
private def ok1439_2063C : PLift (certOK3 1439 [2063, 2111, 11885, 68328, 1158, 96, 3419057805] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2063 : certOK3 1439 [2063, 2111, 11885, 68328, 1158, 96, 3419057805] = true := ok1439_2063C.down
private def ok1439_2069C : PLift (certOK3 1439 [2069, 2108, 11850, 67736, 1158, 96, 3428992095] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2069 : certOK3 1439 [2069, 2108, 11850, 67736, 1158, 96, 3428992095] = true := ok1439_2069C.down
private def ok1439_2081C : PLift (certOK3 1439 [2081, 2104, 11782, 66572, 1158, 96, 3448860675] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2081 : certOK3 1439 [2081, 2104, 11782, 66572, 1158, 96, 3448860675] = true := ok1439_2081C.down
private def ok1439_2083C : PLift (certOK3 1439 [2083, 2104, 11771, 66381, 1158, 96, 3452172105] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2083 : certOK3 1439 [2083, 2104, 11771, 66381, 1158, 96, 3452172105] = true := ok1439_2083C.down
private def ok1439_2087C : PLift (certOK3 1439 [2087, 2102, 11748, 66000, 1158, 96, 3458794965] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2087 : certOK3 1439 [2087, 2102, 11748, 66000, 1158, 96, 3458794965] = true := ok1439_2087C.down
private def ok1439_2089C : PLift (certOK3 1439 [2089, 2102, 11737, 65811, 1158, 96, 3462106395] = true) := ⟨by decide +kernel⟩
private lemma ok1439_2089 : certOK3 1439 [2089, 2102, 11737, 65811, 1158, 96, 3462106395] = true := ok1439_2089C.down

private def window1439C : PLift (windowOK4 1439 1441 2097 [1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089] = true) := ⟨by decide +kernel⟩

private lemma chain1439 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1439,1,false)] (1439 + 2) 4 (10^21) := by
  refine linkG4 window1439C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1439_1447, boxG3 ok1439_1451, boxG3 ok1439_1453, boxG3 ok1439_1459, boxG3 ok1439_1471, boxG3 ok1439_1481, boxG3 ok1439_1483, boxG3 ok1439_1487, boxG3 ok1439_1489, boxG3 ok1439_1493, boxG3 ok1439_1499, boxG3 ok1439_1511, boxG3 ok1439_1523, boxG3 ok1439_1531, boxG3 ok1439_1543, boxG3 ok1439_1549, boxG3 ok1439_1553, boxG3 ok1439_1559, boxG3 ok1439_1567, boxG3 ok1439_1571, boxG3 ok1439_1579, boxG3 ok1439_1583, boxG3 ok1439_1597, boxG3 ok1439_1601, boxG3 ok1439_1607, boxG3 ok1439_1609, boxG3 ok1439_1613, boxG3 ok1439_1619, boxG3 ok1439_1621, boxG3 ok1439_1627, boxG3 ok1439_1637, boxG3 ok1439_1657, boxG3 ok1439_1663, boxG3 ok1439_1667, boxG3 ok1439_1669, boxG3 ok1439_1693, boxG3 ok1439_1697, boxG3 ok1439_1699, boxG3 ok1439_1709, boxG3 ok1439_1721, boxG3 ok1439_1723, boxG3 ok1439_1733, boxG3 ok1439_1741, boxG3 ok1439_1747, boxG3 ok1439_1753, boxG3 ok1439_1759, boxG3 ok1439_1777, boxG3 ok1439_1783, boxG3 ok1439_1787, boxG3 ok1439_1789, boxG3 ok1439_1801, boxG3 ok1439_1811, boxG3 ok1439_1823, boxG3 ok1439_1831, boxG3 ok1439_1847, boxG3 ok1439_1861, boxG3 ok1439_1867, boxG3 ok1439_1871, boxG3 ok1439_1873, boxG3 ok1439_1877, boxG3 ok1439_1879, boxG3 ok1439_1889, boxG3 ok1439_1901, boxG3 ok1439_1907, boxG3 ok1439_1913, boxG3 ok1439_1931, boxG3 ok1439_1933, boxG3 ok1439_1949, boxG3 ok1439_1951, boxG3 ok1439_1973, boxG3 ok1439_1979, boxG3 ok1439_1987, boxG3 ok1439_1993, boxG3 ok1439_1997, boxG3 ok1439_1999, boxG3 ok1439_2003, boxG3 ok1439_2011, boxG3 ok1439_2017, boxG3 ok1439_2027, boxG3 ok1439_2029, boxG3 ok1439_2039, boxG3 ok1439_2053, boxG3 ok1439_2063, boxG3 ok1439_2069, boxG3 ok1439_2081, boxG3 ok1439_2083, boxG3 ok1439_2087, boxG3 ok1439_2089]

private def ok1447_1451C : PLift (certOK3 1447 [1451, 2458, 16847, 195054, 4056, 338, 2419116249] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1451 : certOK3 1447 [1451, 2458, 16847, 195054, 4056, 338, 2419116249] = true := ok1447_1451C.down
private def ok1447_1453C : PLift (certOK3 1447 [1453, 2456, 16824, 194251, 4058, 338, 2422446063] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1453 : certOK3 1447 [1453, 2456, 16824, 194251, 4058, 338, 2422446063] = true := ok1447_1453C.down
private def ok1447_1459C : PLift (certOK3 1447 [1459, 2450, 16755, 191867, 4064, 339, 2432435505] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1459 : certOK3 1447 [1459, 2450, 16755, 191867, 4064, 339, 2432435505] = true := ok1447_1459C.down
private def ok1447_1471C : PLift (certOK3 1447 [1471, 2439, 16618, 187216, 4076, 340, 2452414389] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1471 : certOK3 1447 [1471, 2439, 16618, 187216, 4076, 340, 2452414389] = true := ok1447_1471C.down
private def ok1447_1481C : PLift (certOK3 1447 [1481, 2430, 16506, 183454, 4086, 340, 2469063459] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1481 : certOK3 1447 [1481, 2430, 16506, 183454, 4086, 340, 2469063459] = true := ok1447_1481C.down
private def ok1447_1483C : PLift (certOK3 1447 [1483, 2428, 16484, 182714, 4088, 341, 2472393273] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1483 : certOK3 1447 [1483, 2428, 16484, 182714, 4088, 341, 2472393273] = true := ok1447_1483C.down
private def ok1447_1487C : PLift (certOK3 1447 [1487, 2425, 16439, 181246, 4092, 341, 2479052901] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1487 : certOK3 1447 [1487, 2425, 16439, 181246, 4092, 341, 2479052901] = true := ok1447_1487C.down
private def ok1447_1489C : PLift (certOK3 1447 [1489, 2423, 16417, 180517, 4094, 341, 2482382715] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1489 : certOK3 1447 [1489, 2423, 16417, 180517, 4094, 341, 2482382715] = true := ok1447_1489C.down
private def ok1447_1493C : PLift (certOK3 1447 [1493, 2419, 16373, 179072, 4098, 341, 2489042343] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1493 : certOK3 1447 [1493, 2419, 16373, 179072, 4098, 341, 2489042343] = true := ok1447_1493C.down
private def ok1447_1499C : PLift (certOK3 1447 [1499, 2414, 16308, 176933, 4104, 342, 2499031785] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1499 : certOK3 1447 [1499, 2414, 16308, 176933, 4104, 342, 2499031785] = true := ok1447_1499C.down
private def ok1447_1511C : PLift (certOK3 1447 [1511, 2404, 16178, 172757, 4116, 343, 2519010669] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1511 : certOK3 1447 [1511, 2404, 16178, 172757, 4116, 343, 2519010669] = true := ok1447_1511C.down
private def ok1447_1523C : PLift (certOK3 1447 [1523, 2394, 16051, 168710, 4128, 344, 2538989553] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1523 : certOK3 1447 [1523, 2394, 16051, 168710, 4128, 344, 2538989553] = true := ok1447_1523C.down
private def ok1447_1531C : PLift (certOK3 1447 [1531, 2387, 15967, 166083, 4136, 345, 2552308809] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1531 : certOK3 1447 [1531, 2387, 15967, 166083, 4136, 345, 2552308809] = true := ok1447_1531C.down
private def ok1447_1543C : PLift (certOK3 1447 [1543, 2378, 15843, 162243, 4148, 346, 2572287693] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1543 : certOK3 1447 [1543, 2378, 15843, 162243, 4148, 346, 2572287693] = true := ok1447_1543C.down
private def ok1447_1549C : PLift (certOK3 1447 [1549, 2373, 15782, 160367, 4154, 346, 2582277135] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1549 : certOK3 1447 [1549, 2373, 15782, 160367, 4154, 346, 2582277135] = true := ok1447_1549C.down
private def ok1447_1553C : PLift (certOK3 1447 [1553, 2370, 15741, 159133, 4158, 346, 2588936763] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1553 : certOK3 1447 [1553, 2370, 15741, 159133, 4158, 346, 2588936763] = true := ok1447_1553C.down
private def ok1447_1559C : PLift (certOK3 1447 [1559, 2365, 15681, 157305, 4164, 347, 2598926205] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1559 : certOK3 1447 [1559, 2365, 15681, 157305, 4164, 347, 2598926205] = true := ok1447_1559C.down
private def ok1447_1567C : PLift (certOK3 1447 [1567, 2359, 15601, 154911, 4172, 348, 2612245461] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1567 : certOK3 1447 [1567, 2359, 15601, 154911, 4172, 348, 2612245461] = true := ok1447_1567C.down
private def ok1447_1571C : PLift (certOK3 1447 [1571, 2356, 15561, 153732, 4176, 348, 2618905089, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1571 : certOK3 1447 [1571, 2356, 15561, 153732, 4176, 348, 2618905089, 4170] = true := ok1447_1571C.down
private def ok1447_1579C : PLift (certOK3 1447 [1579, 2350, 15482, 151411, 4184, 349, 2632224345] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1579 : certOK3 1447 [1579, 2350, 15482, 151411, 4184, 349, 2632224345] = true := ok1447_1579C.down
private def ok1447_1583C : PLift (certOK3 1447 [1583, 2347, 15443, 150267, 4188, 349, 2638883973] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1583 : certOK3 1447 [1583, 2347, 15443, 150267, 4188, 349, 2638883973] = true := ok1447_1583C.down
private def ok1447_1597C : PLift (certOK3 1447 [1597, 2337, 15308, 146355, 4202, 350, 2662192671] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1597 : certOK3 1447 [1597, 2337, 15308, 146355, 4202, 350, 2662192671] = true := ok1447_1597C.down
private def ok1447_1601C : PLift (certOK3 1447 [1601, 2334, 15270, 145262, 4206, 350, 2668852299] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1601 : certOK3 1447 [1601, 2334, 15270, 145262, 4206, 350, 2668852299] = true := ok1447_1601C.down
private def ok1447_1607C : PLift (certOK3 1447 [1607, 2330, 15213, 143643, 4212, 351, 2678841741, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1607 : certOK3 1447 [1607, 2330, 15213, 143643, 4212, 351, 2678841741, 4206] = true := ok1447_1607C.down
private def ok1447_1609C : PLift (certOK3 1447 [1609, 2329, 15194, 143108, 4214, 351, 2682171555] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1609 : certOK3 1447 [1609, 2329, 15194, 143108, 4214, 351, 2682171555] = true := ok1447_1609C.down
private def ok1447_1613C : PLift (certOK3 1447 [1613, 2326, 15156, 142048, 4218, 351, 2688831183] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1613 : certOK3 1447 [1613, 2326, 15156, 142048, 4218, 351, 2688831183] = true := ok1447_1613C.down
private def ok1447_1619C : PLift (certOK3 1447 [1619, 2322, 15100, 140476, 4224, 352, 2698820625] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1619 : certOK3 1447 [1619, 2322, 15100, 140476, 4224, 352, 2698820625] = true := ok1447_1619C.down
private def ok1447_1621C : PLift (certOK3 1447 [1621, 2320, 15081, 139957, 4226, 352, 2702150439, 4218] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1621 : certOK3 1447 [1621, 2320, 15081, 139957, 4226, 352, 2702150439, 4218] = true := ok1447_1621C.down
private def ok1447_1627C : PLift (certOK3 1447 [1627, 2316, 15026, 138417, 4232, 353, 2712139881] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1627 : certOK3 1447 [1627, 2316, 15026, 138417, 4232, 353, 2712139881] = true := ok1447_1627C.down
private def ok1447_1637C : PLift (certOK3 1447 [1637, 2310, 14934, 135899, 4242, 353, 2728788951] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1637 : certOK3 1447 [1637, 2310, 14934, 135899, 4242, 353, 2728788951] = true := ok1447_1637C.down
private def ok1447_1657C : PLift (certOK3 1447 [1657, 2296, 14754, 131043, 4262, 355, 2762087091, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1657 : certOK3 1447 [1657, 2296, 14754, 131043, 4262, 355, 2762087091, 4254] = true := ok1447_1657C.down
private def ok1447_1663C : PLift (certOK3 1447 [1663, 2293, 14701, 129631, 4268, 356, 2772076533] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1663 : certOK3 1447 [1663, 2293, 14701, 129631, 4268, 356, 2772076533] = true := ok1447_1663C.down
private def ok1447_1667C : PLift (certOK3 1447 [1667, 2290, 14665, 128701, 4272, 356, 2778736161] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1667 : certOK3 1447 [1667, 2290, 14665, 128701, 4272, 356, 2778736161] = true := ok1447_1667C.down
private def ok1447_1669C : PLift (certOK3 1447 [1669, 2289, 14648, 128240, 4274, 356, 2782065975] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1669 : certOK3 1447 [1669, 2289, 14648, 128240, 4274, 356, 2782065975] = true := ok1447_1669C.down
private def ok1447_1693C : PLift (certOK3 1447 [1693, 2274, 14440, 122869, 4298, 358, 2822023743] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1693 : certOK3 1447 [1693, 2274, 14440, 122869, 4298, 358, 2822023743] = true := ok1447_1693C.down
private def ok1447_1697C : PLift (certOK3 1447 [1697, 2272, 14406, 122003, 4302, 358, 2828683371] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1697 : certOK3 1447 [1697, 2272, 14406, 122003, 4302, 358, 2828683371] = true := ok1447_1697C.down
private def ok1447_1699C : PLift (certOK3 1447 [1699, 2271, 14389, 121574, 4304, 359, 2832013185] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1699 : certOK3 1447 [1699, 2271, 14389, 121574, 4304, 359, 2832013185] = true := ok1447_1699C.down
private def ok1447_1709C : PLift (certOK3 1447 [1709, 2265, 14305, 119454, 4314, 359, 2848662255] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1709 : certOK3 1447 [1709, 2265, 14305, 119454, 4314, 359, 2848662255] = true := ok1447_1709C.down
private def ok1447_1721C : PLift (certOK3 1447 [1721, 2258, 14206, 116976, 4326, 360, 2868641139] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1721 : certOK3 1447 [1721, 2258, 14206, 116976, 4326, 360, 2868641139] = true := ok1447_1721C.down
private def ok1447_1723C : PLift (certOK3 1447 [1723, 2256, 14189, 116569, 4328, 361, 2871970953] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1723 : certOK3 1447 [1723, 2256, 14189, 116569, 4328, 361, 2871970953] = true := ok1447_1723C.down
private def ok1447_1733C : PLift (certOK3 1447 [1733, 2251, 14107, 114565, 4338, 361, 2888620023] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1733 : certOK3 1447 [1733, 2251, 14107, 114565, 4338, 361, 2888620023] = true := ok1447_1733C.down
private def ok1447_1741C : PLift (certOK3 1447 [1741, 2246, 14042, 112995, 4341, 362, 2901939279] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1741 : certOK3 1447 [1741, 2246, 14042, 112995, 4341, 362, 2901939279] = true := ok1447_1741C.down
private def ok1447_1747C : PLift (certOK3 1447 [1747, 2243, 13994, 111836, 1158, 96, 2911928721] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1747 : certOK3 1447 [1747, 2243, 13994, 111836, 1158, 96, 2911928721] = true := ok1447_1747C.down
private def ok1447_1753C : PLift (certOK3 1447 [1753, 2240, 13946, 110693, 1158, 96, 2921918163] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1753 : certOK3 1447 [1753, 2240, 13946, 110693, 1158, 96, 2921918163] = true := ok1447_1753C.down
private def ok1447_1759C : PLift (certOK3 1447 [1759, 2236, 13899, 109566, 1158, 96, 2931907605] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1759 : certOK3 1447 [1759, 2236, 13899, 109566, 1158, 96, 2931907605] = true := ok1447_1759C.down
private def ok1447_1777C : PLift (certOK3 1447 [1777, 2227, 13758, 106273, 1158, 96, 2961875931] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1777 : certOK3 1447 [1777, 2227, 13758, 106273, 1158, 96, 2961875931] = true := ok1447_1777C.down
private def ok1447_1783C : PLift (certOK3 1447 [1783, 2224, 13712, 105205, 1158, 96, 2971865373] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1783 : certOK3 1447 [1783, 2224, 13712, 105205, 1158, 96, 2971865373] = true := ok1447_1783C.down
private def ok1447_1787C : PLift (certOK3 1447 [1787, 2222, 13681, 104501, 1158, 96, 2978525001] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1787 : certOK3 1447 [1787, 2222, 13681, 104501, 1158, 96, 2978525001] = true := ok1447_1787C.down
private def ok1447_1789C : PLift (certOK3 1447 [1789, 2221, 13666, 104151, 1158, 96, 2981854815] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1789 : certOK3 1447 [1789, 2221, 13666, 104151, 1158, 96, 2981854815] = true := ok1447_1789C.down
private def ok1447_1801C : PLift (certOK3 1447 [1801, 2215, 13575, 102086, 1158, 96, 3001833699] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1801 : certOK3 1447 [1801, 2215, 13575, 102086, 1158, 96, 3001833699] = true := ok1447_1801C.down
private def ok1447_1811C : PLift (certOK3 1447 [1811, 2210, 13500, 100406, 1158, 96, 3018482769] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1811 : certOK3 1447 [1811, 2210, 13500, 100406, 1158, 96, 3018482769] = true := ok1447_1811C.down
private def ok1447_1823C : PLift (certOK3 1447 [1823, 2204, 13411, 98438, 1158, 96, 3038461653] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1823 : certOK3 1447 [1823, 2204, 13411, 98438, 1158, 96, 3038461653] = true := ok1447_1823C.down
private def ok1447_1831C : PLift (certOK3 1447 [1831, 2200, 13353, 97155, 1158, 96, 3051780909] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1831 : certOK3 1447 [1831, 2200, 13353, 97155, 1158, 96, 3051780909] = true := ok1447_1831C.down
private def ok1447_1847C : PLift (certOK3 1447 [1847, 2192, 13237, 94655, 1158, 96, 3078419421] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1847 : certOK3 1447 [1847, 2192, 13237, 94655, 1158, 96, 3078419421] = true := ok1447_1847C.down
private def ok1447_1861C : PLift (certOK3 1447 [1861, 2186, 13137, 92537, 1158, 96, 3101728119] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1861 : certOK3 1447 [1861, 2186, 13137, 92537, 1158, 96, 3101728119] = true := ok1447_1861C.down
private def ok1447_1867C : PLift (certOK3 1447 [1867, 2183, 13095, 91648, 1158, 96, 3111717561] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1867 : certOK3 1447 [1867, 2183, 13095, 91648, 1158, 96, 3111717561] = true := ok1447_1867C.down
private def ok1447_1871C : PLift (certOK3 1447 [1871, 2181, 13067, 91062, 1158, 96, 3118377189] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1871 : certOK3 1447 [1871, 2181, 13067, 91062, 1158, 96, 3118377189] = true := ok1447_1871C.down
private def ok1447_1873C : PLift (certOK3 1447 [1873, 2180, 13053, 90771, 1158, 96, 3121707003] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1873 : certOK3 1447 [1873, 2180, 13053, 90771, 1158, 96, 3121707003] = true := ok1447_1873C.down
private def ok1447_1877C : PLift (certOK3 1447 [1877, 2178, 13026, 90193, 1158, 96, 3128366631] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1877 : certOK3 1447 [1877, 2178, 13026, 90193, 1158, 96, 3128366631] = true := ok1447_1877C.down
private def ok1447_1879C : PLift (certOK3 1447 [1879, 2177, 13012, 89905, 1158, 96, 3131696445] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1879 : certOK3 1447 [1879, 2177, 13012, 89905, 1158, 96, 3131696445] = true := ok1447_1879C.down
private def ok1447_1889C : PLift (certOK3 1447 [1889, 2173, 12943, 88487, 1158, 96, 3148345515] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1889 : certOK3 1447 [1889, 2173, 12943, 88487, 1158, 96, 3148345515] = true := ok1447_1889C.down
private def ok1447_1901C : PLift (certOK3 1447 [1901, 2168, 12861, 86823, 1158, 96, 3168324399] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1901 : certOK3 1447 [1901, 2168, 12861, 86823, 1158, 96, 3168324399] = true := ok1447_1901C.down
private def ok1447_1907C : PLift (certOK3 1447 [1907, 2165, 12821, 86007, 1158, 96, 3178313841] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1907 : certOK3 1447 [1907, 2165, 12821, 86007, 1158, 96, 3178313841] = true := ok1447_1907C.down
private def ok1447_1913C : PLift (certOK3 1447 [1913, 2163, 12781, 85201, 1158, 96, 3188303283] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1913 : certOK3 1447 [1913, 2163, 12781, 85201, 1158, 96, 3188303283] = true := ok1447_1913C.down
private def ok1447_1931C : PLift (certOK3 1447 [1931, 2155, 12661, 82843, 1158, 96, 3218271609] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1931 : certOK3 1447 [1931, 2155, 12661, 82843, 1158, 96, 3218271609] = true := ok1447_1931C.down
private def ok1447_1933C : PLift (certOK3 1447 [1933, 2154, 12648, 82587, 1158, 96, 3221601423] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1933 : certOK3 1447 [1933, 2154, 12648, 82587, 1158, 96, 3221601423] = true := ok1447_1933C.down
private def ok1447_1949C : PLift (certOK3 1447 [1949, 2148, 12545, 80571, 1158, 96, 3248239935] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1949 : certOK3 1447 [1949, 2148, 12545, 80571, 1158, 96, 3248239935] = true := ok1447_1949C.down
private def ok1447_1951C : PLift (certOK3 1447 [1951, 2147, 12532, 80324, 1158, 96, 3251569749] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1951 : certOK3 1447 [1951, 2147, 12532, 80324, 1158, 96, 3251569749] = true := ok1447_1951C.down
private def ok1447_1973C : PLift (certOK3 1447 [1973, 2138, 12392, 77670, 1158, 96, 3288197703] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1973 : certOK3 1447 [1973, 2138, 12392, 77670, 1158, 96, 3288197703] = true := ok1447_1973C.down
private def ok1447_1979C : PLift (certOK3 1447 [1979, 2136, 12355, 76966, 1158, 96, 3298187145] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1979 : certOK3 1447 [1979, 2136, 12355, 76966, 1158, 96, 3298187145] = true := ok1447_1979C.down
private def ok1447_1987C : PLift (certOK3 1447 [1987, 2133, 12305, 76041, 1158, 96, 3311506401] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1987 : certOK3 1447 [1987, 2133, 12305, 76041, 1158, 96, 3311506401] = true := ok1447_1987C.down
private def ok1447_1993C : PLift (certOK3 1447 [1993, 2130, 12268, 75357, 1158, 96, 3321495843] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1993 : certOK3 1447 [1993, 2130, 12268, 75357, 1158, 96, 3321495843] = true := ok1447_1993C.down
private def ok1447_1997C : PLift (certOK3 1447 [1997, 2129, 12243, 74906, 1158, 96, 3328155471] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1997 : certOK3 1447 [1997, 2129, 12243, 74906, 1158, 96, 3328155471] = true := ok1447_1997C.down
private def ok1447_1999C : PLift (certOK3 1447 [1999, 2128, 12231, 74681, 1158, 96, 3331485285] = true) := ⟨by decide +kernel⟩
private lemma ok1447_1999 : certOK3 1447 [1999, 2128, 12231, 74681, 1158, 96, 3331485285] = true := ok1447_1999C.down
private def ok1447_2003C : PLift (certOK3 1447 [2003, 2127, 12207, 74235, 1158, 96, 3338144913] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2003 : certOK3 1447 [2003, 2127, 12207, 74235, 1158, 96, 3338144913] = true := ok1447_2003C.down
private def ok1447_2011C : PLift (certOK3 1447 [2011, 2124, 12158, 73354, 1158, 96, 3351464169] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2011 : certOK3 1447 [2011, 2124, 12158, 73354, 1158, 96, 3351464169] = true := ok1447_2011C.down
private def ok1447_2017C : PLift (certOK3 1447 [2017, 2121, 12122, 72702, 1158, 96, 3361453611] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2017 : certOK3 1447 [2017, 2121, 12122, 72702, 1158, 96, 3361453611] = true := ok1447_2017C.down
private def ok1447_2027C : PLift (certOK3 1447 [2027, 2118, 12062, 71632, 1158, 96, 3378102681] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2027 : certOK3 1447 [2027, 2118, 12062, 71632, 1158, 96, 3378102681] = true := ok1447_2027C.down
private def ok1447_2029C : PLift (certOK3 1447 [2029, 2117, 12050, 71421, 1158, 96, 3381432495] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2029 : certOK3 1447 [2029, 2117, 12050, 71421, 1158, 96, 3381432495] = true := ok1447_2029C.down
private def ok1447_2039C : PLift (certOK3 1447 [2039, 2113, 11991, 70376, 1158, 96, 3398081565] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2039 : certOK3 1447 [2039, 2113, 11991, 70376, 1158, 96, 3398081565] = true := ok1447_2039C.down
private def ok1447_2053C : PLift (certOK3 1447 [2053, 2108, 11909, 68947, 1158, 96, 3421390263] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2053 : certOK3 1447 [2053, 2108, 11909, 68947, 1158, 96, 3421390263] = true := ok1447_2053C.down
private def ok1447_2063C : PLift (certOK3 1447 [2063, 2105, 11852, 67951, 1158, 96, 3438039333] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2063 : certOK3 1447 [2063, 2105, 11852, 67951, 1158, 96, 3438039333] = true := ok1447_2063C.down
private def ok1447_2069C : PLift (certOK3 1447 [2069, 2103, 11817, 67362, 1158, 96, 3448028775] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2069 : certOK3 1447 [2069, 2103, 11817, 67362, 1158, 96, 3448028775] = true := ok1447_2069C.down
private def ok1447_2081C : PLift (certOK3 1447 [2081, 2099, 11749, 66204, 1158, 96, 3468007659] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2081 : certOK3 1447 [2081, 2099, 11749, 66204, 1158, 96, 3468007659] = true := ok1447_2081C.down
private def ok1447_2083C : PLift (certOK3 1447 [2083, 2098, 11738, 66014, 1158, 96, 3471337473] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2083 : certOK3 1447 [2083, 2098, 11738, 66014, 1158, 96, 3471337473] = true := ok1447_2083C.down
private def ok1447_2087C : PLift (certOK3 1447 [2087, 2097, 11716, 65635, 1158, 96, 3477997101] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2087 : certOK3 1447 [2087, 2097, 11716, 65635, 1158, 96, 3477997101] = true := ok1447_2087C.down
private def ok1447_2089C : PLift (certOK3 1447 [2089, 2096, 11704, 65447, 1158, 96, 3481326915] = true) := ⟨by decide +kernel⟩
private lemma ok1447_2089 : certOK3 1447 [2089, 2096, 11704, 65447, 1158, 96, 3481326915] = true := ok1447_2089C.down

private def window1447C : PLift (windowOK4 1447 1449 2093 [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089] = true) := ⟨by decide +kernel⟩

private lemma chain1447 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1447,1,false)] (1447 + 2) 4 (10^21) := by
  refine linkG4 window1447C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1447_1451, boxG3 ok1447_1453, boxG3 ok1447_1459, boxG3 ok1447_1471, boxG3 ok1447_1481, boxG3 ok1447_1483, boxG3 ok1447_1487, boxG3 ok1447_1489, boxG3 ok1447_1493, boxG3 ok1447_1499, boxG3 ok1447_1511, boxG3 ok1447_1523, boxG3 ok1447_1531, boxG3 ok1447_1543, boxG3 ok1447_1549, boxG3 ok1447_1553, boxG3 ok1447_1559, boxG3 ok1447_1567, boxG3 ok1447_1571, boxG3 ok1447_1579, boxG3 ok1447_1583, boxG3 ok1447_1597, boxG3 ok1447_1601, boxG3 ok1447_1607, boxG3 ok1447_1609, boxG3 ok1447_1613, boxG3 ok1447_1619, boxG3 ok1447_1621, boxG3 ok1447_1627, boxG3 ok1447_1637, boxG3 ok1447_1657, boxG3 ok1447_1663, boxG3 ok1447_1667, boxG3 ok1447_1669, boxG3 ok1447_1693, boxG3 ok1447_1697, boxG3 ok1447_1699, boxG3 ok1447_1709, boxG3 ok1447_1721, boxG3 ok1447_1723, boxG3 ok1447_1733, boxG3 ok1447_1741, boxG3 ok1447_1747, boxG3 ok1447_1753, boxG3 ok1447_1759, boxG3 ok1447_1777, boxG3 ok1447_1783, boxG3 ok1447_1787, boxG3 ok1447_1789, boxG3 ok1447_1801, boxG3 ok1447_1811, boxG3 ok1447_1823, boxG3 ok1447_1831, boxG3 ok1447_1847, boxG3 ok1447_1861, boxG3 ok1447_1867, boxG3 ok1447_1871, boxG3 ok1447_1873, boxG3 ok1447_1877, boxG3 ok1447_1879, boxG3 ok1447_1889, boxG3 ok1447_1901, boxG3 ok1447_1907, boxG3 ok1447_1913, boxG3 ok1447_1931, boxG3 ok1447_1933, boxG3 ok1447_1949, boxG3 ok1447_1951, boxG3 ok1447_1973, boxG3 ok1447_1979, boxG3 ok1447_1987, boxG3 ok1447_1993, boxG3 ok1447_1997, boxG3 ok1447_1999, boxG3 ok1447_2003, boxG3 ok1447_2011, boxG3 ok1447_2017, boxG3 ok1447_2027, boxG3 ok1447_2029, boxG3 ok1447_2039, boxG3 ok1447_2053, boxG3 ok1447_2063, boxG3 ok1447_2069, boxG3 ok1447_2081, boxG3 ok1447_2083, boxG3 ok1447_2087, boxG3 ok1447_2089]


private def band_okC : PLift (bandOK 1429 1451 [1429, 1433, 1439, 1447] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1429, 1433, 1439, 1447], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [chain1429, chain1433, chain1439, chain1447]

end Erdos470Band1429

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := Erdos470Band1429.bandG5 Erdos470Band1429.band_okC.down Erdos470Band1429.chains
