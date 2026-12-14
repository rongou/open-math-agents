import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1:
-- hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1409, 1429).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1409 ≤ A < 1429 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1409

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

private def ok1409_1423C : PLift (certOK3 1409 [1423, 2525, 17408, 212356, 3990, 332, 2310280275] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1423 : certOK3 1409 [1423, 2525, 17408, 212356, 3990, 332, 2310280275] = true := ok1409_1423C.down
private def ok1409_1427C : PLift (certOK3 1409 [1427, 2520, 17360, 210578, 3994, 333, 2316765255, 3990] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1427 : certOK3 1409 [1427, 2520, 17360, 210578, 3994, 333, 2316765255, 3990] = true := ok1409_1427C.down
private def ok1409_1429C : PLift (certOK3 1409 [1429, 2518, 17335, 209696, 3996, 333, 2320007745] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1429 : certOK3 1409 [1429, 2518, 17335, 209696, 3996, 333, 2320007745] = true := ok1409_1429C.down
private def ok1409_1433C : PLift (certOK3 1409 [1433, 2514, 17287, 207947, 4000, 333, 2326492725] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1433 : certOK3 1409 [1433, 2514, 17287, 207947, 4000, 333, 2326492725] = true := ok1409_1433C.down
private def ok1409_1439C : PLift (certOK3 1409 [1439, 2508, 17215, 205361, 4006, 334, 2336220195] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1439 : certOK3 1409 [1439, 2508, 17215, 205361, 4006, 334, 2336220195] = true := ok1409_1439C.down
private def ok1409_1447C : PLift (certOK3 1409 [1447, 2500, 17120, 201978, 4014, 334, 2349190155] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1447 : certOK3 1409 [1447, 2500, 17120, 201978, 4014, 334, 2349190155] = true := ok1409_1447C.down
private def ok1409_1451C : PLift (certOK3 1409 [1451, 2496, 17073, 200314, 4018, 335, 2355675135] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1451 : certOK3 1409 [1451, 2496, 17073, 200314, 4018, 335, 2355675135] = true := ok1409_1451C.down
private def ok1409_1453C : PLift (certOK3 1409 [1453, 2494, 17049, 199489, 4020, 335, 2358917625] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1453 : certOK3 1409 [1453, 2494, 17049, 199489, 4020, 335, 2358917625] = true := ok1409_1453C.down
private def ok1409_1459C : PLift (certOK3 1409 [1459, 2488, 16979, 197042, 4026, 335, 2368645095] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1459 : certOK3 1409 [1459, 2488, 16979, 197042, 4026, 335, 2368645095] = true := ok1409_1459C.down
private def ok1409_1471C : PLift (certOK3 1409 [1471, 2477, 16841, 192265, 4038, 336, 2388100035] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1471 : certOK3 1409 [1471, 2477, 16841, 192265, 4038, 336, 2388100035] = true := ok1409_1471C.down
private def ok1409_1481C : PLift (certOK3 1409 [1481, 2467, 16727, 188402, 4048, 337, 2404312485] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1481 : certOK3 1409 [1481, 2467, 16727, 188402, 4048, 337, 2404312485] = true := ok1409_1481C.down
private def ok1409_1483C : PLift (certOK3 1409 [1483, 2466, 16704, 187642, 4050, 337, 2407554975] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1483 : certOK3 1409 [1483, 2466, 16704, 187642, 4050, 337, 2407554975] = true := ok1409_1483C.down
private def ok1409_1487C : PLift (certOK3 1409 [1487, 2462, 16660, 186134, 4054, 338, 2414039955] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1487 : certOK3 1409 [1487, 2462, 16660, 186134, 4054, 338, 2414039955] = true := ok1409_1487C.down
private def ok1409_1489C : PLift (certOK3 1409 [1489, 2460, 16637, 185386, 4056, 338, 2417282445] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1489 : certOK3 1409 [1489, 2460, 16637, 185386, 4056, 338, 2417282445] = true := ok1409_1489C.down
private def ok1409_1493C : PLift (certOK3 1409 [1493, 2456, 16593, 183902, 4060, 338, 2423767425] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1493 : certOK3 1409 [1493, 2456, 16593, 183902, 4060, 338, 2423767425] = true := ok1409_1493C.down
private def ok1409_1499C : PLift (certOK3 1409 [1499, 2451, 16526, 181705, 4066, 339, 2433494895] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1499 : certOK3 1409 [1499, 2451, 16526, 181705, 4066, 339, 2433494895] = true := ok1409_1499C.down
private def ok1409_1511C : PLift (certOK3 1409 [1511, 2440, 16395, 177416, 4078, 340, 2452949835] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1511 : certOK3 1409 [1511, 2440, 16395, 177416, 4078, 340, 2452949835] = true := ok1409_1511C.down
private def ok1409_1523C : PLift (certOK3 1409 [1523, 2430, 16266, 173260, 4090, 341, 2472404775] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1523 : certOK3 1409 [1523, 2430, 16266, 173260, 4090, 341, 2472404775] = true := ok1409_1523C.down
private def ok1409_1531C : PLift (certOK3 1409 [1531, 2423, 16181, 170562, 4098, 341, 2485374735] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1531 : certOK3 1409 [1531, 2423, 16181, 170562, 4098, 341, 2485374735] = true := ok1409_1531C.down
private def ok1409_1543C : PLift (certOK3 1409 [1543, 2413, 16055, 166619, 4110, 342, 2504829675] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1543 : certOK3 1409 [1543, 2413, 16055, 166619, 4110, 342, 2504829675] = true := ok1409_1543C.down
private def ok1409_1549C : PLift (certOK3 1409 [1549, 2409, 15993, 164692, 4116, 343, 2514557145, 4110] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1549 : certOK3 1409 [1549, 2409, 15993, 164692, 4116, 343, 2514557145, 4110] = true := ok1409_1549C.down
private def ok1409_1553C : PLift (certOK3 1409 [1553, 2405, 15952, 163425, 4120, 343, 2521042125] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1553 : certOK3 1409 [1553, 2405, 15952, 163425, 4120, 343, 2521042125] = true := ok1409_1553C.down
private def ok1409_1559C : PLift (certOK3 1409 [1559, 2401, 15891, 161548, 4126, 344, 2530769595] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1559 : certOK3 1409 [1559, 2401, 15891, 161548, 4126, 344, 2530769595] = true := ok1409_1559C.down
private def ok1409_1567C : PLift (certOK3 1409 [1567, 2394, 15810, 159089, 4134, 344, 2543739555] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1567 : certOK3 1409 [1567, 2394, 15810, 159089, 4134, 344, 2543739555] = true := ok1409_1567C.down
private def ok1409_1571C : PLift (certOK3 1409 [1571, 2391, 15769, 157878, 4138, 345, 2550224535] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1571 : certOK3 1409 [1571, 2391, 15769, 157878, 4138, 345, 2550224535] = true := ok1409_1571C.down
private def ok1409_1579C : PLift (certOK3 1409 [1579, 2385, 15690, 155494, 4146, 345, 2563194495] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1579 : certOK3 1409 [1579, 2385, 15690, 155494, 4146, 345, 2563194495] = true := ok1409_1579C.down
private def ok1409_1583C : PLift (certOK3 1409 [1583, 2382, 15650, 154320, 4150, 346, 2569679475] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1583 : certOK3 1409 [1583, 2382, 15650, 154320, 4150, 346, 2569679475] = true := ok1409_1583C.down
private def ok1409_1597C : PLift (certOK3 1409 [1597, 2372, 15513, 150302, 4164, 347, 2592376905] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1597 : certOK3 1409 [1597, 2372, 15513, 150302, 4164, 347, 2592376905] = true := ok1409_1597C.down
private def ok1409_1601C : PLift (certOK3 1409 [1601, 2369, 15474, 149179, 4168, 347, 2598861885] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1601 : certOK3 1409 [1601, 2369, 15474, 149179, 4168, 347, 2598861885] = true := ok1409_1601C.down
private def ok1409_1607C : PLift (certOK3 1409 [1607, 2364, 15416, 147517, 4174, 348, 2608589355, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1607 : certOK3 1409 [1607, 2364, 15416, 147517, 4174, 348, 2608589355, 4170] = true := ok1409_1607C.down
private def ok1409_1609C : PLift (certOK3 1409 [1609, 2363, 15397, 146968, 4176, 348, 2611831845] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1609 : certOK3 1409 [1609, 2363, 15397, 146968, 4176, 348, 2611831845] = true := ok1409_1609C.down
private def ok1409_1613C : PLift (certOK3 1409 [1613, 2360, 15359, 145879, 4180, 348, 2618316825] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1613 : certOK3 1409 [1613, 2360, 15359, 145879, 4180, 348, 2618316825] = true := ok1409_1613C.down
private def ok1409_1619C : PLift (certOK3 1409 [1619, 2356, 15302, 144265, 4186, 349, 2628044295] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1619 : certOK3 1409 [1619, 2356, 15302, 144265, 4186, 349, 2628044295] = true := ok1409_1619C.down
private def ok1409_1621C : PLift (certOK3 1409 [1621, 2354, 15283, 143732, 4188, 349, 2631286785] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1621 : certOK3 1409 [1621, 2354, 15283, 143732, 4188, 349, 2631286785] = true := ok1409_1621C.down
private def ok1409_1627C : PLift (certOK3 1409 [1627, 2350, 15227, 142150, 4194, 349, 2641014255] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1627 : certOK3 1409 [1627, 2350, 15227, 142150, 4194, 349, 2641014255] = true := ok1409_1627C.down
private def ok1409_1637C : PLift (certOK3 1409 [1637, 2343, 15134, 139564, 4204, 350, 2657226705] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1637 : certOK3 1409 [1637, 2343, 15134, 139564, 4204, 350, 2657226705] = true := ok1409_1637C.down
private def ok1409_1657C : PLift (certOK3 1409 [1657, 2330, 14951, 134577, 4224, 352, 2689651605] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1657 : certOK3 1409 [1657, 2330, 14951, 134577, 4224, 352, 2689651605] = true := ok1409_1657C.down
private def ok1409_1663C : PLift (certOK3 1409 [1663, 2326, 14898, 133127, 4230, 352, 2699379075] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1663 : certOK3 1409 [1663, 2326, 14898, 133127, 4230, 352, 2699379075] = true := ok1409_1663C.down
private def ok1409_1667C : PLift (certOK3 1409 [1667, 2323, 14862, 132172, 4230, 352, 2705864055] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1667 : certOK3 1409 [1667, 2323, 14862, 132172, 4230, 352, 2705864055] = true := ok1409_1667C.down
private def ok1409_1669C : PLift (certOK3 1409 [1669, 2322, 14844, 131698, 4230, 352, 2709106545] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1669 : certOK3 1409 [1669, 2322, 14844, 131698, 4230, 352, 2709106545] = true := ok1409_1669C.down
private def ok1409_1693C : PLift (certOK3 1409 [1693, 2307, 14634, 126183, 1158, 96, 2748016425] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1693 : certOK3 1409 [1693, 2307, 14634, 126183, 1158, 96, 2748016425] = true := ok1409_1693C.down
private def ok1409_1697C : PLift (certOK3 1409 [1697, 2304, 14599, 125294, 1158, 96, 2754501405] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1697 : certOK3 1409 [1697, 2304, 14599, 125294, 1158, 96, 2754501405] = true := ok1409_1697C.down
private def ok1409_1699C : PLift (certOK3 1409 [1699, 2303, 14582, 124852, 1158, 96, 2757743895] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1699 : certOK3 1409 [1699, 2303, 14582, 124852, 1158, 96, 2757743895] = true := ok1409_1699C.down
private def ok1409_1709C : PLift (certOK3 1409 [1709, 2297, 14497, 122676, 1158, 96, 2773956345] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1709 : certOK3 1409 [1709, 2297, 14497, 122676, 1158, 96, 2773956345] = true := ok1409_1709C.down
private def ok1409_1721C : PLift (certOK3 1409 [1721, 2290, 14396, 120131, 1158, 96, 2793411285] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1721 : certOK3 1409 [1721, 2290, 14396, 120131, 1158, 96, 2793411285] = true := ok1409_1721C.down
private def ok1409_1723C : PLift (certOK3 1409 [1723, 2289, 14379, 119713, 1158, 96, 2796653775] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1723 : certOK3 1409 [1723, 2289, 14379, 119713, 1158, 96, 2796653775] = true := ok1409_1723C.down
private def ok1409_1733C : PLift (certOK3 1409 [1733, 2283, 14296, 117655, 1158, 96, 2812866225] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1733 : certOK3 1409 [1733, 2283, 14296, 117655, 1158, 96, 2812866225] = true := ok1409_1733C.down
private def ok1409_1741C : PLift (certOK3 1409 [1741, 2278, 14231, 116043, 1158, 96, 2825836185] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1741 : certOK3 1409 [1741, 2278, 14231, 116043, 1158, 96, 2825836185] = true := ok1409_1741C.down
private def ok1409_1747C : PLift (certOK3 1409 [1747, 2275, 14182, 114852, 1158, 96, 2835563655] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1747 : certOK3 1409 [1747, 2275, 14182, 114852, 1158, 96, 2835563655] = true := ok1409_1747C.down
private def ok1409_1753C : PLift (certOK3 1409 [1753, 2271, 14133, 113678, 1158, 96, 2845291125] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1753 : certOK3 1409 [1753, 2271, 14133, 113678, 1158, 96, 2845291125] = true := ok1409_1753C.down
private def ok1409_1759C : PLift (certOK3 1409 [1759, 2268, 14085, 112520, 1158, 96, 2855018595] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1759 : certOK3 1409 [1759, 2268, 14085, 112520, 1158, 96, 2855018595] = true := ok1409_1759C.down
private def ok1409_1777C : PLift (certOK3 1409 [1777, 2258, 13942, 109139, 1158, 96, 2884201005] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1777 : certOK3 1409 [1777, 2258, 13942, 109139, 1158, 96, 2884201005] = true := ok1409_1777C.down
private def ok1409_1783C : PLift (certOK3 1409 [1783, 2255, 13896, 108043, 1158, 96, 2893928475] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1783 : certOK3 1409 [1783, 2255, 13896, 108043, 1158, 96, 2893928475] = true := ok1409_1783C.down
private def ok1409_1787C : PLift (certOK3 1409 [1787, 2253, 13864, 107319, 1158, 96, 2900413455] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1787 : certOK3 1409 [1787, 2253, 13864, 107319, 1158, 96, 2900413455] = true := ok1409_1787C.down
private def ok1409_1789C : PLift (certOK3 1409 [1789, 2252, 13849, 106960, 1158, 96, 2903655945] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1789 : certOK3 1409 [1789, 2252, 13849, 106960, 1158, 96, 2903655945] = true := ok1409_1789C.down
private def ok1409_1801C : PLift (certOK3 1409 [1801, 2246, 13757, 104839, 1158, 96, 2923110885] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1801 : certOK3 1409 [1801, 2246, 13757, 104839, 1158, 96, 2923110885] = true := ok1409_1801C.down
private def ok1409_1811C : PLift (certOK3 1409 [1811, 2240, 13681, 103114, 1158, 96, 2939323335] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1811 : certOK3 1409 [1811, 2240, 13681, 103114, 1158, 96, 2939323335] = true := ok1409_1811C.down
private def ok1409_1823C : PLift (certOK3 1409 [1823, 2234, 13591, 101093, 1158, 96, 2958778275] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1823 : certOK3 1409 [1823, 2234, 13591, 101093, 1158, 96, 2958778275] = true := ok1409_1823C.down
private def ok1409_1831C : PLift (certOK3 1409 [1831, 2230, 13531, 99775, 1158, 96, 2971748235] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1831 : certOK3 1409 [1831, 2230, 13531, 99775, 1158, 96, 2971748235] = true := ok1409_1831C.down
private def ok1409_1847C : PLift (certOK3 1409 [1847, 2222, 13414, 97207, 1158, 96, 2997688155] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1847 : certOK3 1409 [1847, 2222, 13414, 97207, 1158, 96, 2997688155] = true := ok1409_1847C.down
private def ok1409_1861C : PLift (certOK3 1409 [1861, 2216, 13313, 95032, 1158, 96, 3020385585] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1861 : certOK3 1409 [1861, 2216, 13313, 95032, 1158, 96, 3020385585] = true := ok1409_1861C.down
private def ok1409_1867C : PLift (certOK3 1409 [1867, 2213, 13271, 94120, 1158, 96, 3030113055] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1867 : certOK3 1409 [1867, 2213, 13271, 94120, 1158, 96, 3030113055] = true := ok1409_1867C.down
private def ok1409_1871C : PLift (certOK3 1409 [1871, 2211, 13242, 93518, 1158, 96, 3036598035] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1871 : certOK3 1409 [1871, 2211, 13242, 93518, 1158, 96, 3036598035] = true := ok1409_1871C.down
private def ok1409_1873C : PLift (certOK3 1409 [1873, 2210, 13228, 93219, 1158, 96, 3039840525] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1873 : certOK3 1409 [1873, 2210, 13228, 93219, 1158, 96, 3039840525] = true := ok1409_1873C.down
private def ok1409_1877C : PLift (certOK3 1409 [1877, 2208, 13200, 92625, 1158, 96, 3046325505] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1877 : certOK3 1409 [1877, 2208, 13200, 92625, 1158, 96, 3046325505] = true := ok1409_1877C.down
private def ok1409_1879C : PLift (certOK3 1409 [1879, 2207, 13186, 92330, 1158, 96, 3049567995] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1879 : certOK3 1409 [1879, 2207, 13186, 92330, 1158, 96, 3049567995] = true := ok1409_1879C.down
private def ok1409_1889C : PLift (certOK3 1409 [1889, 2203, 13116, 90873, 1158, 96, 3065780445] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1889 : certOK3 1409 [1889, 2203, 13116, 90873, 1158, 96, 3065780445] = true := ok1409_1889C.down
private def ok1409_1901C : PLift (certOK3 1409 [1901, 2197, 13033, 89165, 1158, 96, 3085235385] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1901 : certOK3 1409 [1901, 2197, 13033, 89165, 1158, 96, 3085235385] = true := ok1409_1901C.down
private def ok1409_1907C : PLift (certOK3 1409 [1907, 2195, 12992, 88327, 1158, 96, 3094962855] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1907 : certOK3 1409 [1907, 2195, 12992, 88327, 1158, 96, 3094962855] = true := ok1409_1907C.down
private def ok1409_1913C : PLift (certOK3 1409 [1913, 2192, 12952, 87499, 1158, 96, 3104690325] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1913 : certOK3 1409 [1913, 2192, 12952, 87499, 1158, 96, 3104690325] = true := ok1409_1913C.down
private def ok1409_1931C : PLift (certOK3 1409 [1931, 2184, 12831, 85077, 1158, 96, 3133872735] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1931 : certOK3 1409 [1931, 2184, 12831, 85077, 1158, 96, 3133872735] = true := ok1409_1931C.down
private def ok1409_1933C : PLift (certOK3 1409 [1933, 2183, 12818, 84814, 1158, 96, 3137115225] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1933 : certOK3 1409 [1933, 2183, 12818, 84814, 1158, 96, 3137115225] = true := ok1409_1933C.down
private def ok1409_1949C : PLift (certOK3 1409 [1949, 2177, 12713, 82744, 1158, 96, 3163055145] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1949 : certOK3 1409 [1949, 2177, 12713, 82744, 1158, 96, 3163055145] = true := ok1409_1949C.down
private def ok1409_1951C : PLift (certOK3 1409 [1951, 2176, 12700, 82490, 1158, 96, 3166297635] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1951 : certOK3 1409 [1951, 2176, 12700, 82490, 1158, 96, 3166297635] = true := ok1409_1951C.down
private def ok1409_1973C : PLift (certOK3 1409 [1973, 2167, 12558, 79764, 1158, 96, 3201965025] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1973 : certOK3 1409 [1973, 2167, 12558, 79764, 1158, 96, 3201965025] = true := ok1409_1973C.down
private def ok1409_1979C : PLift (certOK3 1409 [1979, 2164, 12520, 79042, 1158, 96, 3211692495] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1979 : certOK3 1409 [1979, 2164, 12520, 79042, 1158, 96, 3211692495] = true := ok1409_1979C.down
private def ok1409_1987C : PLift (certOK3 1409 [1987, 2161, 12470, 78092, 1158, 96, 3224662455] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1987 : certOK3 1409 [1987, 2161, 12470, 78092, 1158, 96, 3224662455] = true := ok1409_1987C.down
private def ok1409_1993C : PLift (certOK3 1409 [1993, 2159, 12432, 77389, 1158, 96, 3234389925] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1993 : certOK3 1409 [1993, 2159, 12432, 77389, 1158, 96, 3234389925] = true := ok1409_1993C.down
private def ok1409_1997C : PLift (certOK3 1409 [1997, 2157, 12407, 76926, 1158, 96, 3240874905] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1997 : certOK3 1409 [1997, 2157, 12407, 76926, 1158, 96, 3240874905] = true := ok1409_1997C.down
private def ok1409_1999C : PLift (certOK3 1409 [1999, 2157, 12395, 76695, 1158, 96, 3244117395] = true) := ⟨by decide +kernel⟩
private lemma ok1409_1999 : certOK3 1409 [1999, 2157, 12395, 76695, 1158, 96, 3244117395] = true := ok1409_1999C.down
private def ok1409_2003C : PLift (certOK3 1409 [2003, 2155, 12370, 76237, 1158, 96, 3250602375] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2003 : certOK3 1409 [2003, 2155, 12370, 76237, 1158, 96, 3250602375] = true := ok1409_2003C.down
private def ok1409_2011C : PLift (certOK3 1409 [2011, 2152, 12321, 75332, 1158, 96, 3263572335] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2011 : certOK3 1409 [2011, 2152, 12321, 75332, 1158, 96, 3263572335] = true := ok1409_2011C.down
private def ok1409_2017C : PLift (certOK3 1409 [2017, 2150, 12284, 74662, 1158, 96, 3273299805] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2017 : certOK3 1409 [2017, 2150, 12284, 74662, 1158, 96, 3273299805] = true := ok1409_2017C.down
private def ok1409_2027C : PLift (certOK3 1409 [2027, 2146, 12224, 73564, 1158, 96, 3289512255] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2027 : certOK3 1409 [2027, 2146, 12224, 73564, 1158, 96, 3289512255] = true := ok1409_2027C.down
private def ok1409_2029C : PLift (certOK3 1409 [2029, 2145, 12212, 73347, 1158, 96, 3292754745] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2029 : certOK3 1409 [2029, 2145, 12212, 73347, 1158, 96, 3292754745] = true := ok1409_2029C.down
private def ok1409_2039C : PLift (certOK3 1409 [2039, 2141, 12152, 72274, 1158, 96, 3308967195] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2039 : certOK3 1409 [2039, 2141, 12152, 72274, 1158, 96, 3308967195] = true := ok1409_2039C.down
private def ok1409_2053C : PLift (certOK3 1409 [2053, 2136, 12069, 70807, 1158, 96, 3331664625] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2053 : certOK3 1409 [2053, 2136, 12069, 70807, 1158, 96, 3331664625] = true := ok1409_2053C.down
private def ok1409_2063C : PLift (certOK3 1409 [2063, 2133, 12011, 69783, 1158, 96, 3347877075] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2063 : certOK3 1409 [2063, 2133, 12011, 69783, 1158, 96, 3347877075] = true := ok1409_2063C.down
private def ok1409_2069C : PLift (certOK3 1409 [2069, 2131, 11976, 69178, 1158, 96, 3357604545] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2069 : certOK3 1409 [2069, 2131, 11976, 69178, 1158, 96, 3357604545] = true := ok1409_2069C.down
private def ok1409_2081C : PLift (certOK3 1409 [2081, 2126, 11907, 67990, 1158, 96, 3377059485] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2081 : certOK3 1409 [2081, 2126, 11907, 67990, 1158, 96, 3377059485] = true := ok1409_2081C.down
private def ok1409_2083C : PLift (certOK3 1409 [2083, 2126, 11895, 67794, 1158, 96, 3380301975] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2083 : certOK3 1409 [2083, 2126, 11895, 67794, 1158, 96, 3380301975] = true := ok1409_2083C.down
private def ok1409_2087C : PLift (certOK3 1409 [2087, 2124, 11872, 67405, 1158, 96, 3386786955] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2087 : certOK3 1409 [2087, 2124, 11872, 67405, 1158, 96, 3386786955] = true := ok1409_2087C.down
private def ok1409_2089C : PLift (certOK3 1409 [2089, 2124, 11861, 67212, 1158, 96, 3390029445] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2089 : certOK3 1409 [2089, 2124, 11861, 67212, 1158, 96, 3390029445] = true := ok1409_2089C.down
private def ok1409_2099C : PLift (certOK3 1409 [2099, 2120, 11805, 66257, 1158, 96, 3406241895] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2099 : certOK3 1409 [2099, 2120, 11805, 66257, 1158, 96, 3406241895] = true := ok1409_2099C.down
private def ok1409_2111C : PLift (certOK3 1409 [2111, 2116, 11738, 65135, 1158, 96, 3425696835] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2111 : certOK3 1409 [2111, 2116, 11738, 65135, 1158, 96, 3425696835] = true := ok1409_2111C.down
private def ok1409_2113C : PLift (certOK3 1409 [2113, 2116, 11726, 64950, 1158, 96, 3428939325] = true) := ⟨by decide +kernel⟩
private lemma ok1409_2113 : certOK3 1409 [2113, 2116, 11726, 64950, 1158, 96, 3428939325] = true := ok1409_2113C.down

private def window1409C : PLift (windowOK4 1409 1411 2114 [1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113] = true) := ⟨by decide +kernel⟩

private lemma chain1409 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1409,1,false)] (1409 + 2) 4 (10^21) := by
  refine linkG4 window1409C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1409_1423, boxG3 ok1409_1427, boxG3 ok1409_1429, boxG3 ok1409_1433, boxG3 ok1409_1439, boxG3 ok1409_1447, boxG3 ok1409_1451, boxG3 ok1409_1453, boxG3 ok1409_1459, boxG3 ok1409_1471, boxG3 ok1409_1481, boxG3 ok1409_1483, boxG3 ok1409_1487, boxG3 ok1409_1489, boxG3 ok1409_1493, boxG3 ok1409_1499, boxG3 ok1409_1511, boxG3 ok1409_1523, boxG3 ok1409_1531, boxG3 ok1409_1543, boxG3 ok1409_1549, boxG3 ok1409_1553, boxG3 ok1409_1559, boxG3 ok1409_1567, boxG3 ok1409_1571, boxG3 ok1409_1579, boxG3 ok1409_1583, boxG3 ok1409_1597, boxG3 ok1409_1601, boxG3 ok1409_1607, boxG3 ok1409_1609, boxG3 ok1409_1613, boxG3 ok1409_1619, boxG3 ok1409_1621, boxG3 ok1409_1627, boxG3 ok1409_1637, boxG3 ok1409_1657, boxG3 ok1409_1663, boxG3 ok1409_1667, boxG3 ok1409_1669, boxG3 ok1409_1693, boxG3 ok1409_1697, boxG3 ok1409_1699, boxG3 ok1409_1709, boxG3 ok1409_1721, boxG3 ok1409_1723, boxG3 ok1409_1733, boxG3 ok1409_1741, boxG3 ok1409_1747, boxG3 ok1409_1753, boxG3 ok1409_1759, boxG3 ok1409_1777, boxG3 ok1409_1783, boxG3 ok1409_1787, boxG3 ok1409_1789, boxG3 ok1409_1801, boxG3 ok1409_1811, boxG3 ok1409_1823, boxG3 ok1409_1831, boxG3 ok1409_1847, boxG3 ok1409_1861, boxG3 ok1409_1867, boxG3 ok1409_1871, boxG3 ok1409_1873, boxG3 ok1409_1877, boxG3 ok1409_1879, boxG3 ok1409_1889, boxG3 ok1409_1901, boxG3 ok1409_1907, boxG3 ok1409_1913, boxG3 ok1409_1931, boxG3 ok1409_1933, boxG3 ok1409_1949, boxG3 ok1409_1951, boxG3 ok1409_1973, boxG3 ok1409_1979, boxG3 ok1409_1987, boxG3 ok1409_1993, boxG3 ok1409_1997, boxG3 ok1409_1999, boxG3 ok1409_2003, boxG3 ok1409_2011, boxG3 ok1409_2017, boxG3 ok1409_2027, boxG3 ok1409_2029, boxG3 ok1409_2039, boxG3 ok1409_2053, boxG3 ok1409_2063, boxG3 ok1409_2069, boxG3 ok1409_2081, boxG3 ok1409_2083, boxG3 ok1409_2087, boxG3 ok1409_2089, boxG3 ok1409_2099, boxG3 ok1409_2111, boxG3 ok1409_2113]

private def ok1423_1427C : PLift (certOK3 1423 [1427, 2506, 17274, 208506, 4008, 334, 2339752233] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1427 : certOK3 1423 [1427, 2506, 17274, 208506, 4008, 334, 2339752233] = true := ok1423_1427C.down
private def ok1423_1429C : PLift (certOK3 1423 [1429, 2504, 17250, 207633, 4010, 334, 2343026895] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1429 : certOK3 1423 [1429, 2504, 17250, 207633, 4010, 334, 2343026895] = true := ok1423_1429C.down
private def ok1423_1433C : PLift (certOK3 1423 [1433, 2500, 17202, 205901, 4014, 334, 2349576219] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1433 : certOK3 1423 [1433, 2500, 17202, 205901, 4014, 334, 2349576219] = true := ok1423_1433C.down
private def ok1423_1439C : PLift (certOK3 1423 [1439, 2494, 17130, 203340, 4020, 335, 2359400205] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1439 : certOK3 1423 [1439, 2494, 17130, 203340, 4020, 335, 2359400205] = true := ok1423_1439C.down
private def ok1423_1447C : PLift (certOK3 1423 [1447, 2486, 17035, 199991, 4028, 336, 2372498853] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1447 : certOK3 1423 [1447, 2486, 17035, 199991, 4028, 336, 2372498853] = true := ok1423_1447C.down
private def ok1423_1451C : PLift (certOK3 1423 [1451, 2482, 16988, 198344, 4032, 336, 2379048177, 4026] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1451 : certOK3 1423 [1451, 2482, 16988, 198344, 4032, 336, 2379048177, 4026] = true := ok1423_1451C.down
private def ok1423_1453C : PLift (certOK3 1423 [1453, 2480, 16965, 197527, 4034, 336, 2382322839, 4026] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1453 : certOK3 1423 [1453, 2480, 16965, 197527, 4034, 336, 2382322839, 4026] = true := ok1423_1453C.down
private def ok1423_1459C : PLift (certOK3 1423 [1459, 2474, 16895, 195103, 4040, 337, 2392146825] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1459 : certOK3 1423 [1459, 2474, 16895, 195103, 4040, 337, 2392146825] = true := ok1423_1459C.down
private def ok1423_1471C : PLift (certOK3 1423 [1471, 2463, 16758, 190374, 4052, 338, 2411794797] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1471 : certOK3 1423 [1471, 2463, 16758, 190374, 4052, 338, 2411794797] = true := ok1423_1471C.down
private def ok1423_1481C : PLift (certOK3 1423 [1481, 2453, 16645, 186548, 4062, 338, 2428168107] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1481 : certOK3 1423 [1481, 2453, 16645, 186548, 4062, 338, 2428168107] = true := ok1423_1481C.down
private def ok1423_1483C : PLift (certOK3 1423 [1483, 2451, 16622, 185796, 4064, 339, 2431442769] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1483 : certOK3 1423 [1483, 2451, 16622, 185796, 4064, 339, 2431442769] = true := ok1423_1483C.down
private def ok1423_1487C : PLift (certOK3 1423 [1487, 2448, 16577, 184302, 4068, 339, 2437992093, 4062] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1487 : certOK3 1423 [1487, 2448, 16577, 184302, 4068, 339, 2437992093, 4062] = true := ok1423_1487C.down
private def ok1423_1489C : PLift (certOK3 1423 [1489, 2446, 16555, 183562, 4070, 339, 2441266755] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1489 : certOK3 1423 [1489, 2446, 16555, 183562, 4070, 339, 2441266755] = true := ok1423_1489C.down
private def ok1423_1493C : PLift (certOK3 1423 [1493, 2442, 16511, 182092, 4074, 339, 2447816079] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1493 : certOK3 1423 [1493, 2442, 16511, 182092, 4074, 339, 2447816079] = true := ok1423_1493C.down
private def ok1423_1499C : PLift (certOK3 1423 [1499, 2437, 16445, 179917, 4080, 340, 2457640065] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1499 : certOK3 1423 [1499, 2437, 16445, 179917, 4080, 340, 2457640065] = true := ok1423_1499C.down
private def ok1423_1511C : PLift (certOK3 1423 [1511, 2427, 16314, 175670, 4092, 341, 2477288037] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1511 : certOK3 1423 [1511, 2427, 16314, 175670, 4092, 341, 2477288037] = true := ok1423_1511C.down
private def ok1423_1523C : PLift (certOK3 1423 [1523, 2416, 16186, 171556, 4104, 342, 2496936009, 4098] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1523 : certOK3 1423 [1523, 2416, 16186, 171556, 4104, 342, 2496936009, 4098] = true := ok1423_1523C.down
private def ok1423_1531C : PLift (certOK3 1423 [1531, 2410, 16101, 168884, 4112, 343, 2510034657] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1531 : certOK3 1423 [1531, 2410, 16101, 168884, 4112, 343, 2510034657] = true := ok1423_1531C.down
private def ok1423_1543C : PLift (certOK3 1423 [1543, 2400, 15976, 164979, 4124, 344, 2529682629] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1543 : certOK3 1423 [1543, 2400, 15976, 164979, 4124, 344, 2529682629] = true := ok1423_1543C.down
private def ok1423_1549C : PLift (certOK3 1423 [1549, 2395, 15914, 163072, 4130, 344, 2539506615] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1549 : certOK3 1423 [1549, 2395, 15914, 163072, 4130, 344, 2539506615] = true := ok1423_1549C.down
private def ok1423_1553C : PLift (certOK3 1423 [1553, 2392, 15873, 161817, 4134, 344, 2546055939] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1553 : certOK3 1423 [1553, 2392, 15873, 161817, 4134, 344, 2546055939] = true := ok1423_1553C.down
private def ok1423_1559C : PLift (certOK3 1423 [1559, 2387, 15812, 159958, 4140, 345, 2555879925] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1559 : certOK3 1423 [1559, 2387, 15812, 159958, 4140, 345, 2555879925] = true := ok1423_1559C.down
private def ok1423_1567C : PLift (certOK3 1423 [1567, 2381, 15732, 157524, 4148, 346, 2568978573] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1567 : certOK3 1423 [1567, 2381, 15732, 157524, 4148, 346, 2568978573] = true := ok1423_1567C.down
private def ok1423_1571C : PLift (certOK3 1423 [1571, 2378, 15692, 156325, 4152, 346, 2575527897, 4146] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1571 : certOK3 1423 [1571, 2378, 15692, 156325, 4152, 346, 2575527897, 4146] = true := ok1423_1571C.down
private def ok1423_1579C : PLift (certOK3 1423 [1579, 2372, 15612, 153964, 4160, 347, 2588626545] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1579 : certOK3 1423 [1579, 2372, 15612, 153964, 4160, 347, 2588626545] = true := ok1423_1579C.down
private def ok1423_1583C : PLift (certOK3 1423 [1583, 2369, 15573, 152801, 4164, 347, 2595175869] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1583 : certOK3 1423 [1583, 2369, 15573, 152801, 4164, 347, 2595175869] = true := ok1423_1583C.down
private def ok1423_1597C : PLift (certOK3 1423 [1597, 2359, 15436, 148823, 4178, 348, 2618098503, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1597 : certOK3 1423 [1597, 2359, 15436, 148823, 4178, 348, 2618098503, 4170] = true := ok1423_1597C.down
private def ok1423_1601C : PLift (certOK3 1423 [1601, 2356, 15398, 147712, 4182, 348, 2624647827] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1601 : certOK3 1423 [1601, 2356, 15398, 147712, 4182, 348, 2624647827] = true := ok1423_1601C.down
private def ok1423_1607C : PLift (certOK3 1423 [1607, 2351, 15340, 146065, 4188, 349, 2634471813, 4182] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1607 : certOK3 1423 [1607, 2351, 15340, 146065, 4188, 349, 2634471813, 4182] = true := ok1423_1607C.down
private def ok1423_1609C : PLift (certOK3 1423 [1609, 2350, 15321, 145522, 4190, 349, 2637746475] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1609 : certOK3 1423 [1609, 2350, 15321, 145522, 4190, 349, 2637746475] = true := ok1423_1609C.down
private def ok1423_1613C : PLift (certOK3 1423 [1613, 2347, 15283, 144443, 4194, 349, 2644295799] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1613 : certOK3 1423 [1613, 2347, 15283, 144443, 4194, 349, 2644295799] = true := ok1423_1613C.down
private def ok1423_1619C : PLift (certOK3 1423 [1619, 2343, 15227, 142845, 4200, 350, 2654119785] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1619 : certOK3 1423 [1619, 2343, 15227, 142845, 4200, 350, 2654119785] = true := ok1423_1619C.down
private def ok1423_1621C : PLift (certOK3 1423 [1621, 2341, 15208, 142318, 4202, 350, 2657394447] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1621 : certOK3 1423 [1621, 2341, 15208, 142318, 4202, 350, 2657394447] = true := ok1423_1621C.down
private def ok1423_1627C : PLift (certOK3 1423 [1627, 2337, 15152, 140751, 4208, 351, 2667218433] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1627 : certOK3 1423 [1627, 2337, 15152, 140751, 4208, 351, 2667218433] = true := ok1423_1627C.down
private def ok1423_1637C : PLift (certOK3 1423 [1637, 2330, 15059, 138191, 4218, 351, 2683591743] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1637 : certOK3 1423 [1637, 2330, 15059, 138191, 4218, 351, 2683591743] = true := ok1423_1637C.down
private def ok1423_1657C : PLift (certOK3 1423 [1657, 2317, 14878, 133253, 4238, 353, 2716338363] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1657 : certOK3 1423 [1657, 2317, 14878, 133253, 4238, 353, 2716338363] = true := ok1423_1657C.down
private def ok1423_1663C : PLift (certOK3 1423 [1663, 2313, 14824, 131817, 4244, 354, 2726162349] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1663 : certOK3 1423 [1663, 2313, 14824, 131817, 4244, 354, 2726162349] = true := ok1423_1663C.down
private def ok1423_1667C : PLift (certOK3 1423 [1667, 2311, 14789, 130872, 4248, 354, 2732711673, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1667 : certOK3 1423 [1667, 2311, 14789, 130872, 4248, 354, 2732711673, 4242] = true := ok1423_1667C.down
private def ok1423_1669C : PLift (certOK3 1423 [1669, 2309, 14771, 130403, 4250, 354, 2735986335] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1669 : certOK3 1423 [1669, 2309, 14771, 130403, 4250, 354, 2735986335] = true := ok1423_1669C.down
private def ok1423_1693C : PLift (certOK3 1423 [1693, 2294, 14562, 124941, 4269, 356, 2775282279] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1693 : certOK3 1423 [1693, 2294, 14562, 124941, 4269, 356, 2775282279] = true := ok1423_1693C.down
private def ok1423_1697C : PLift (certOK3 1423 [1697, 2292, 14527, 124061, 4272, 356, 2781831603] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1697 : certOK3 1423 [1697, 2292, 14527, 124061, 4272, 356, 2781831603] = true := ok1423_1697C.down
private def ok1423_1699C : PLift (certOK3 1423 [1699, 2291, 14510, 123624, 1158, 96, 2785106265] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1699 : certOK3 1423 [1699, 2291, 14510, 123624, 1158, 96, 2785106265] = true := ok1423_1699C.down
private def ok1423_1709C : PLift (certOK3 1423 [1709, 2285, 14425, 121469, 1158, 96, 2801479575] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1709 : certOK3 1423 [1709, 2285, 14425, 121469, 1158, 96, 2801479575] = true := ok1423_1709C.down
private def ok1423_1721C : PLift (certOK3 1423 [1721, 2278, 14325, 118949, 1158, 96, 2821127547] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1721 : certOK3 1423 [1721, 2278, 14325, 118949, 1158, 96, 2821127547] = true := ok1423_1721C.down
private def ok1423_1723C : PLift (certOK3 1423 [1723, 2276, 14308, 118535, 1158, 96, 2824402209] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1723 : certOK3 1423 [1723, 2276, 14308, 118535, 1158, 96, 2824402209] = true := ok1423_1723C.down
private def ok1423_1733C : PLift (certOK3 1423 [1733, 2271, 14226, 116498, 1158, 96, 2840775519] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1733 : certOK3 1423 [1733, 2271, 14226, 116498, 1158, 96, 2840775519] = true := ok1423_1733C.down
private def ok1423_1741C : PLift (certOK3 1423 [1741, 2266, 14160, 114901, 1158, 96, 2853874167] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1741 : certOK3 1423 [1741, 2266, 14160, 114901, 1158, 96, 2853874167] = true := ok1423_1741C.down
private def ok1423_1747C : PLift (certOK3 1423 [1747, 2263, 14112, 113722, 1158, 96, 2863698153] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1747 : certOK3 1423 [1747, 2263, 14112, 113722, 1158, 96, 2863698153] = true := ok1423_1747C.down
private def ok1423_1753C : PLift (certOK3 1423 [1753, 2259, 14063, 112560, 1158, 96, 2873522139] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1753 : certOK3 1423 [1753, 2259, 14063, 112560, 1158, 96, 2873522139] = true := ok1423_1753C.down
private def ok1423_1759C : PLift (certOK3 1423 [1759, 2256, 14016, 111413, 1158, 96, 2883346125] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1759 : certOK3 1423 [1759, 2256, 14016, 111413, 1158, 96, 2883346125] = true := ok1423_1759C.down
private def ok1423_1777C : PLift (certOK3 1423 [1777, 2246, 13874, 108066, 1158, 96, 2912818083] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1777 : certOK3 1423 [1777, 2246, 13874, 108066, 1158, 96, 2912818083] = true := ok1423_1777C.down
private def ok1423_1783C : PLift (certOK3 1423 [1783, 2243, 13827, 106980, 1158, 96, 2922642069] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1783 : certOK3 1423 [1783, 2243, 13827, 106980, 1158, 96, 2922642069] = true := ok1423_1783C.down
private def ok1423_1787C : PLift (certOK3 1423 [1787, 2241, 13796, 106264, 1158, 96, 2929191393] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1787 : certOK3 1423 [1787, 2241, 13796, 106264, 1158, 96, 2929191393] = true := ok1423_1787C.down
private def ok1423_1789C : PLift (certOK3 1423 [1789, 2240, 13781, 105908, 1158, 96, 2932466055] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1789 : certOK3 1423 [1789, 2240, 13781, 105908, 1158, 96, 2932466055] = true := ok1423_1789C.down
private def ok1423_1801C : PLift (certOK3 1423 [1801, 2234, 13689, 103807, 1158, 96, 2952114027] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1801 : certOK3 1423 [1801, 2234, 13689, 103807, 1158, 96, 2952114027] = true := ok1423_1801C.down
private def ok1423_1811C : PLift (certOK3 1423 [1811, 2229, 13613, 102099, 1158, 96, 2968487337] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1811 : certOK3 1423 [1811, 2229, 13613, 102099, 1158, 96, 2968487337] = true := ok1423_1811C.down
private def ok1423_1823C : PLift (certOK3 1423 [1823, 2223, 13524, 100098, 1158, 96, 2988135309] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1823 : certOK3 1423 [1823, 2223, 13524, 100098, 1158, 96, 2988135309] = true := ok1423_1823C.down
private def ok1423_1831C : PLift (certOK3 1423 [1831, 2219, 13465, 98794, 1158, 96, 3001233957] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1831 : certOK3 1423 [1831, 2219, 13465, 98794, 1158, 96, 3001233957] = true := ok1423_1831C.down
private def ok1423_1847C : PLift (certOK3 1423 [1847, 2211, 13348, 96251, 1158, 96, 3027431253] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1847 : certOK3 1423 [1847, 2211, 13348, 96251, 1158, 96, 3027431253] = true := ok1423_1847C.down
private def ok1423_1861C : PLift (certOK3 1423 [1861, 2204, 13248, 94097, 1158, 96, 3050353887] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1861 : certOK3 1423 [1861, 2204, 13248, 94097, 1158, 96, 3050353887] = true := ok1423_1861C.down
private def ok1423_1867C : PLift (certOK3 1423 [1867, 2202, 13205, 93194, 1158, 96, 3060177873] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1867 : certOK3 1423 [1867, 2202, 13205, 93194, 1158, 96, 3060177873] = true := ok1423_1867C.down
private def ok1423_1871C : PLift (certOK3 1423 [1871, 2200, 13177, 92598, 1158, 96, 3066727197] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1871 : certOK3 1423 [1871, 2200, 13177, 92598, 1158, 96, 3066727197] = true := ok1423_1871C.down
private def ok1423_1873C : PLift (certOK3 1423 [1873, 2199, 13163, 92302, 1158, 96, 3070001859] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1873 : certOK3 1423 [1873, 2199, 13163, 92302, 1158, 96, 3070001859] = true := ok1423_1873C.down
private def ok1423_1877C : PLift (certOK3 1423 [1877, 2197, 13135, 91714, 1158, 96, 3076551183] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1877 : certOK3 1423 [1877, 2197, 13135, 91714, 1158, 96, 3076551183] = true := ok1423_1877C.down
private def ok1423_1879C : PLift (certOK3 1423 [1879, 2196, 13121, 91422, 1158, 96, 3079825845] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1879 : certOK3 1423 [1879, 2196, 13121, 91422, 1158, 96, 3079825845] = true := ok1423_1879C.down
private def ok1423_1889C : PLift (certOK3 1423 [1889, 2192, 13052, 89979, 1158, 96, 3096199155] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1889 : certOK3 1423 [1889, 2192, 13052, 89979, 1158, 96, 3096199155] = true := ok1423_1889C.down
private def ok1423_1901C : PLift (certOK3 1423 [1901, 2186, 12969, 88288, 1158, 96, 3115847127] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1901 : certOK3 1423 [1901, 2186, 12969, 88288, 1158, 96, 3115847127] = true := ok1423_1901C.down
private def ok1423_1907C : PLift (certOK3 1423 [1907, 2184, 12928, 87458, 1158, 96, 3125671113] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1907 : certOK3 1423 [1907, 2184, 12928, 87458, 1158, 96, 3125671113] = true := ok1423_1907C.down
private def ok1423_1913C : PLift (certOK3 1423 [1913, 2181, 12888, 86638, 1158, 96, 3135495099] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1913 : certOK3 1423 [1913, 2181, 12888, 86638, 1158, 96, 3135495099] = true := ok1423_1913C.down
private def ok1423_1931C : PLift (certOK3 1423 [1931, 2173, 12768, 84240, 1158, 96, 3164967057] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1931 : certOK3 1423 [1931, 2173, 12768, 84240, 1158, 96, 3164967057] = true := ok1423_1931C.down
private def ok1423_1933C : PLift (certOK3 1423 [1933, 2172, 12755, 83979, 1158, 96, 3168241719] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1933 : certOK3 1423 [1933, 2172, 12755, 83979, 1158, 96, 3168241719] = true := ok1423_1933C.down
private def ok1423_1949C : PLift (certOK3 1423 [1949, 2166, 12650, 81930, 1158, 96, 3194439015] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1949 : certOK3 1423 [1949, 2166, 12650, 81930, 1158, 96, 3194439015] = true := ok1423_1949C.down
private def ok1423_1951C : PLift (certOK3 1423 [1951, 2165, 12637, 81679, 1158, 96, 3197713677] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1951 : certOK3 1423 [1951, 2165, 12637, 81679, 1158, 96, 3197713677] = true := ok1423_1951C.down
private def ok1423_1973C : PLift (certOK3 1423 [1973, 2156, 12496, 78980, 1158, 96, 3233734959] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1973 : certOK3 1423 [1973, 2156, 12496, 78980, 1158, 96, 3233734959] = true := ok1423_1973C.down
private def ok1423_1979C : PLift (certOK3 1423 [1979, 2154, 12458, 78264, 1158, 96, 3243558945] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1979 : certOK3 1423 [1979, 2154, 12458, 78264, 1158, 96, 3243558945] = true := ok1423_1979C.down
private def ok1423_1987C : PLift (certOK3 1423 [1987, 2150, 12408, 77324, 1158, 96, 3256657593] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1987 : certOK3 1423 [1987, 2150, 12408, 77324, 1158, 96, 3256657593] = true := ok1423_1987C.down
private def ok1423_1993C : PLift (certOK3 1423 [1993, 2148, 12371, 76628, 1158, 96, 3266481579] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1993 : certOK3 1423 [1993, 2148, 12371, 76628, 1158, 96, 3266481579] = true := ok1423_1993C.down
private def ok1423_1997C : PLift (certOK3 1423 [1997, 2147, 12346, 76169, 1158, 96, 3273030903] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1997 : certOK3 1423 [1997, 2147, 12346, 76169, 1158, 96, 3273030903] = true := ok1423_1997C.down
private def ok1423_1999C : PLift (certOK3 1423 [1999, 2146, 12334, 75941, 1158, 96, 3276305565] = true) := ⟨by decide +kernel⟩
private lemma ok1423_1999 : certOK3 1423 [1999, 2146, 12334, 75941, 1158, 96, 3276305565] = true := ok1423_1999C.down
private def ok1423_2003C : PLift (certOK3 1423 [2003, 2144, 12309, 75487, 1158, 96, 3282854889] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2003 : certOK3 1423 [2003, 2144, 12309, 75487, 1158, 96, 3282854889] = true := ok1423_2003C.down
private def ok1423_2011C : PLift (certOK3 1423 [2011, 2141, 12260, 74591, 1158, 96, 3295953537] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2011 : certOK3 1423 [2011, 2141, 12260, 74591, 1158, 96, 3295953537] = true := ok1423_2011C.down
private def ok1423_2017C : PLift (certOK3 1423 [2017, 2139, 12224, 73928, 1158, 96, 3305777523] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2017 : certOK3 1423 [2017, 2139, 12224, 73928, 1158, 96, 3305777523] = true := ok1423_2017C.down
private def ok1423_2027C : PLift (certOK3 1423 [2027, 2135, 12163, 72840, 1158, 96, 3322150833] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2027 : certOK3 1423 [2027, 2135, 12163, 72840, 1158, 96, 3322150833] = true := ok1423_2027C.down
private def ok1423_2029C : PLift (certOK3 1423 [2029, 2135, 12151, 72625, 1158, 96, 3325425495] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2029 : certOK3 1423 [2029, 2135, 12151, 72625, 1158, 96, 3325425495] = true := ok1423_2029C.down
private def ok1423_2039C : PLift (certOK3 1423 [2039, 2131, 12092, 71563, 1158, 96, 3341798805] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2039 : certOK3 1423 [2039, 2131, 12092, 71563, 1158, 96, 3341798805] = true := ok1423_2039C.down
private def ok1423_2053C : PLift (certOK3 1423 [2053, 2126, 12009, 70110, 1158, 96, 3364721439] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2053 : certOK3 1423 [2053, 2126, 12009, 70110, 1158, 96, 3364721439] = true := ok1423_2053C.down
private def ok1423_2063C : PLift (certOK3 1423 [2063, 2122, 11951, 69097, 1158, 96, 3381094749] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2063 : certOK3 1423 [2063, 2122, 11951, 69097, 1158, 96, 3381094749] = true := ok1423_2063C.down
private def ok1423_2069C : PLift (certOK3 1423 [2069, 2120, 11917, 68498, 1158, 96, 3390918735] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2069 : certOK3 1423 [2069, 2120, 11917, 68498, 1158, 96, 3390918735] = true := ok1423_2069C.down
private def ok1423_2081C : PLift (certOK3 1423 [2081, 2116, 11848, 67321, 1158, 96, 3410566707] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2081 : certOK3 1423 [2081, 2116, 11848, 67321, 1158, 96, 3410566707] = true := ok1423_2081C.down
private def ok1423_2083C : PLift (certOK3 1423 [2083, 2115, 11837, 67127, 1158, 96, 3413841369] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2083 : certOK3 1423 [2083, 2115, 11837, 67127, 1158, 96, 3413841369] = true := ok1423_2083C.down
private def ok1423_2087C : PLift (certOK3 1423 [2087, 2114, 11814, 66742, 1158, 96, 3420390693] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2087 : certOK3 1423 [2087, 2114, 11814, 66742, 1158, 96, 3420390693] = true := ok1423_2087C.down
private def ok1423_2089C : PLift (certOK3 1423 [2089, 2113, 11803, 66551, 1158, 96, 3423665355] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2089 : certOK3 1423 [2089, 2113, 11803, 66551, 1158, 96, 3423665355] = true := ok1423_2089C.down
private def ok1423_2099C : PLift (certOK3 1423 [2099, 2110, 11746, 65605, 1158, 96, 3440038665] = true) := ⟨by decide +kernel⟩
private lemma ok1423_2099 : certOK3 1423 [2099, 2110, 11746, 65605, 1158, 96, 3440038665] = true := ok1423_2099C.down

private def window1423C : PLift (windowOK4 1423 1425 2106 [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] = true) := ⟨by decide +kernel⟩

private lemma chain1423 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1423,1,false)] (1423 + 2) 4 (10^21) := by
  refine linkG4 window1423C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1423_1427, boxG3 ok1423_1429, boxG3 ok1423_1433, boxG3 ok1423_1439, boxG3 ok1423_1447, boxG3 ok1423_1451, boxG3 ok1423_1453, boxG3 ok1423_1459, boxG3 ok1423_1471, boxG3 ok1423_1481, boxG3 ok1423_1483, boxG3 ok1423_1487, boxG3 ok1423_1489, boxG3 ok1423_1493, boxG3 ok1423_1499, boxG3 ok1423_1511, boxG3 ok1423_1523, boxG3 ok1423_1531, boxG3 ok1423_1543, boxG3 ok1423_1549, boxG3 ok1423_1553, boxG3 ok1423_1559, boxG3 ok1423_1567, boxG3 ok1423_1571, boxG3 ok1423_1579, boxG3 ok1423_1583, boxG3 ok1423_1597, boxG3 ok1423_1601, boxG3 ok1423_1607, boxG3 ok1423_1609, boxG3 ok1423_1613, boxG3 ok1423_1619, boxG3 ok1423_1621, boxG3 ok1423_1627, boxG3 ok1423_1637, boxG3 ok1423_1657, boxG3 ok1423_1663, boxG3 ok1423_1667, boxG3 ok1423_1669, boxG3 ok1423_1693, boxG3 ok1423_1697, boxG3 ok1423_1699, boxG3 ok1423_1709, boxG3 ok1423_1721, boxG3 ok1423_1723, boxG3 ok1423_1733, boxG3 ok1423_1741, boxG3 ok1423_1747, boxG3 ok1423_1753, boxG3 ok1423_1759, boxG3 ok1423_1777, boxG3 ok1423_1783, boxG3 ok1423_1787, boxG3 ok1423_1789, boxG3 ok1423_1801, boxG3 ok1423_1811, boxG3 ok1423_1823, boxG3 ok1423_1831, boxG3 ok1423_1847, boxG3 ok1423_1861, boxG3 ok1423_1867, boxG3 ok1423_1871, boxG3 ok1423_1873, boxG3 ok1423_1877, boxG3 ok1423_1879, boxG3 ok1423_1889, boxG3 ok1423_1901, boxG3 ok1423_1907, boxG3 ok1423_1913, boxG3 ok1423_1931, boxG3 ok1423_1933, boxG3 ok1423_1949, boxG3 ok1423_1951, boxG3 ok1423_1973, boxG3 ok1423_1979, boxG3 ok1423_1987, boxG3 ok1423_1993, boxG3 ok1423_1997, boxG3 ok1423_1999, boxG3 ok1423_2003, boxG3 ok1423_2011, boxG3 ok1423_2017, boxG3 ok1423_2027, boxG3 ok1423_2029, boxG3 ok1423_2039, boxG3 ok1423_2053, boxG3 ok1423_2063, boxG3 ok1423_2069, boxG3 ok1423_2081, boxG3 ok1423_2083, boxG3 ok1423_2087, boxG3 ok1423_2089, boxG3 ok1423_2099]

private def ok1427_1429C : PLift (certOK3 1427 [1429, 2500, 17226, 207051, 5439, 453, 2349603795] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1429 : certOK3 1427 [1429, 2500, 17226, 207051, 5439, 453, 2349603795] = true := ok1427_1429C.down
private def ok1427_1433C : PLift (certOK3 1427 [1433, 2495, 17178, 205324, 4018, 335, 2356171503] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1433 : certOK3 1427 [1433, 2495, 17178, 205324, 4018, 335, 2356171503] = true := ok1427_1433C.down
private def ok1427_1439C : PLift (certOK3 1427 [1439, 2489, 17106, 202770, 4024, 335, 2366023065] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1439 : certOK3 1427 [1439, 2489, 17106, 202770, 4024, 335, 2366023065] = true := ok1427_1439C.down
private def ok1427_1447C : PLift (certOK3 1427 [1447, 2482, 17011, 199430, 4032, 336, 2379158481] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1447 : certOK3 1427 [1447, 2482, 17011, 199430, 4032, 336, 2379158481] = true := ok1427_1447C.down
private def ok1427_1451C : PLift (certOK3 1427 [1451, 2478, 16965, 197788, 4036, 336, 2385726189] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1451 : certOK3 1427 [1451, 2478, 16965, 197788, 4036, 336, 2385726189] = true := ok1427_1451C.down
private def ok1427_1453C : PLift (certOK3 1427 [1453, 2476, 16941, 196973, 4038, 336, 2389010043] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1453 : certOK3 1427 [1453, 2476, 16941, 196973, 4038, 336, 2389010043] = true := ok1427_1453C.down
private def ok1427_1459C : PLift (certOK3 1427 [1459, 2470, 16872, 194556, 4044, 337, 2398861605] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1459 : certOK3 1427 [1459, 2470, 16872, 194556, 4044, 337, 2398861605] = true := ok1427_1459C.down
private def ok1427_1471C : PLift (certOK3 1427 [1471, 2459, 16734, 189840, 4056, 338, 2418564729] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1471 : certOK3 1427 [1471, 2459, 16734, 189840, 4056, 338, 2418564729] = true := ok1427_1471C.down
private def ok1427_1481C : PLift (certOK3 1427 [1481, 2449, 16621, 186026, 4066, 339, 2434983999] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1481 : certOK3 1427 [1481, 2449, 16621, 186026, 4066, 339, 2434983999] = true := ok1427_1481C.down
private def ok1427_1483C : PLift (certOK3 1427 [1483, 2448, 16599, 185275, 4068, 339, 2438267853] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1483 : certOK3 1427 [1483, 2448, 16599, 185275, 4068, 339, 2438267853] = true := ok1427_1483C.down
private def ok1427_1487C : PLift (certOK3 1427 [1487, 2444, 16554, 183786, 4072, 339, 2444835561] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1487 : certOK3 1427 [1487, 2444, 16554, 183786, 4072, 339, 2444835561] = true := ok1427_1487C.down
private def ok1427_1489C : PLift (certOK3 1427 [1489, 2442, 16532, 183047, 4074, 339, 2448119415] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1489 : certOK3 1427 [1489, 2442, 16532, 183047, 4074, 339, 2448119415] = true := ok1427_1489C.down
private def ok1427_1493C : PLift (certOK3 1427 [1493, 2439, 16488, 181582, 4078, 340, 2454687123, 4074] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1493 : certOK3 1427 [1493, 2439, 16488, 181582, 4078, 340, 2454687123, 4074] = true := ok1427_1493C.down
private def ok1427_1499C : PLift (certOK3 1427 [1499, 2433, 16422, 179413, 4084, 340, 2464538685] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1499 : certOK3 1427 [1499, 2433, 16422, 179413, 4084, 340, 2464538685] = true := ok1427_1499C.down
private def ok1427_1511C : PLift (certOK3 1427 [1511, 2423, 16291, 175178, 4096, 341, 2484241809] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1511 : certOK3 1427 [1511, 2423, 16291, 175178, 4096, 341, 2484241809] = true := ok1427_1511C.down
private def ok1427_1523C : PLift (certOK3 1427 [1523, 2413, 16163, 171075, 4108, 342, 2503944933] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1523 : certOK3 1427 [1523, 2413, 16163, 171075, 4108, 342, 2503944933] = true := ok1427_1523C.down
private def ok1427_1531C : PLift (certOK3 1427 [1531, 2406, 16079, 168411, 4116, 343, 2517080349] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1531 : certOK3 1427 [1531, 2406, 16079, 168411, 4116, 343, 2517080349] = true := ok1427_1531C.down
private def ok1427_1543C : PLift (certOK3 1427 [1543, 2396, 15954, 164517, 4128, 344, 2536783473] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1543 : certOK3 1427 [1543, 2396, 15954, 164517, 4128, 344, 2536783473] = true := ok1427_1543C.down
private def ok1427_1549C : PLift (certOK3 1427 [1549, 2391, 15892, 162615, 4134, 344, 2546635035] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1549 : certOK3 1427 [1549, 2391, 15892, 162615, 4134, 344, 2546635035] = true := ok1427_1549C.down
private def ok1427_1553C : PLift (certOK3 1427 [1553, 2388, 15851, 161363, 4138, 345, 2553202743] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1553 : certOK3 1427 [1553, 2388, 15851, 161363, 4138, 345, 2553202743] = true := ok1427_1553C.down
private def ok1427_1559C : PLift (certOK3 1427 [1559, 2384, 15790, 159510, 4144, 345, 2563054305] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1559 : certOK3 1427 [1559, 2384, 15790, 159510, 4144, 345, 2563054305] = true := ok1427_1559C.down
private def ok1427_1567C : PLift (certOK3 1427 [1567, 2377, 15710, 157082, 4152, 346, 2576189721] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1567 : certOK3 1427 [1567, 2377, 15710, 157082, 4152, 346, 2576189721] = true := ok1427_1567C.down
private def ok1427_1571C : PLift (certOK3 1427 [1571, 2374, 15670, 155887, 4156, 346, 2582757429] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1571 : certOK3 1427 [1571, 2374, 15670, 155887, 4156, 346, 2582757429] = true := ok1427_1571C.down
private def ok1427_1579C : PLift (certOK3 1427 [1579, 2368, 15590, 153533, 4164, 347, 2595892845] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1579 : certOK3 1427 [1579, 2368, 15590, 153533, 4164, 347, 2595892845] = true := ok1427_1579C.down
private def ok1427_1583C : PLift (certOK3 1427 [1583, 2365, 15551, 152373, 4168, 347, 2602460553] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1583 : certOK3 1427 [1583, 2365, 15551, 152373, 4168, 347, 2602460553] = true := ok1427_1583C.down
private def ok1427_1597C : PLift (certOK3 1427 [1597, 2355, 15415, 148406, 4182, 348, 2625447531] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1597 : certOK3 1427 [1597, 2355, 15415, 148406, 4182, 348, 2625447531] = true := ok1427_1597C.down
private def ok1427_1601C : PLift (certOK3 1427 [1601, 2352, 15376, 147298, 4186, 349, 2632015239] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1601 : certOK3 1427 [1601, 2352, 15376, 147298, 4186, 349, 2632015239] = true := ok1427_1601C.down
private def ok1427_1607C : PLift (certOK3 1427 [1607, 2348, 15319, 145656, 4192, 349, 2641866801] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1607 : certOK3 1427 [1607, 2348, 15319, 145656, 4192, 349, 2641866801] = true := ok1427_1607C.down
private def ok1427_1609C : PLift (certOK3 1427 [1609, 2346, 15300, 145114, 4194, 349, 2645150655] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1609 : certOK3 1427 [1609, 2346, 15300, 145114, 4194, 349, 2645150655] = true := ok1427_1609C.down
private def ok1427_1613C : PLift (certOK3 1427 [1613, 2343, 15262, 144039, 4198, 350, 2651718363] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1613 : certOK3 1427 [1613, 2343, 15262, 144039, 4198, 350, 2651718363] = true := ok1427_1613C.down
private def ok1427_1619C : PLift (certOK3 1427 [1619, 2339, 15205, 142445, 4204, 350, 2661569925] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1619 : certOK3 1427 [1619, 2339, 15205, 142445, 4204, 350, 2661569925] = true := ok1427_1619C.down
private def ok1427_1621C : PLift (certOK3 1427 [1621, 2338, 15187, 141919, 4206, 350, 2664853779] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1621 : certOK3 1427 [1621, 2338, 15187, 141919, 4206, 350, 2664853779] = true := ok1427_1621C.down
private def ok1427_1627C : PLift (certOK3 1427 [1627, 2334, 15131, 140357, 4212, 351, 2674705341] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1627 : certOK3 1427 [1627, 2334, 15131, 140357, 4212, 351, 2674705341] = true := ok1427_1627C.down
private def ok1427_1637C : PLift (certOK3 1427 [1637, 2327, 15038, 137803, 4222, 352, 2691124611] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1637 : certOK3 1427 [1637, 2327, 15038, 137803, 4222, 352, 2691124611] = true := ok1427_1637C.down
private def ok1427_1657C : PLift (certOK3 1427 [1657, 2314, 14857, 132879, 4242, 353, 2723963151] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1657 : certOK3 1427 [1657, 2314, 14857, 132879, 4242, 353, 2723963151] = true := ok1427_1657C.down
private def ok1427_1663C : PLift (certOK3 1427 [1663, 2310, 14803, 131448, 4248, 354, 2733814713, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1663 : certOK3 1427 [1663, 2310, 14803, 131448, 4248, 354, 2733814713, 4242] = true := ok1427_1663C.down
private def ok1427_1667C : PLift (certOK3 1427 [1667, 2307, 14768, 130505, 4252, 354, 2740382421] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1667 : certOK3 1427 [1667, 2307, 14768, 130505, 4252, 354, 2740382421] = true := ok1427_1667C.down
private def ok1427_1669C : PLift (certOK3 1427 [1669, 2306, 14750, 130037, 4254, 354, 2743666275] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1669 : certOK3 1427 [1669, 2306, 14750, 130037, 4254, 354, 2743666275] = true := ok1427_1669C.down
private def ok1427_1693C : PLift (certOK3 1427 [1693, 2291, 14541, 124591, 4278, 356, 2783072523] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1693 : certOK3 1427 [1693, 2291, 14541, 124591, 4278, 356, 2783072523] = true := ok1427_1693C.down
private def ok1427_1697C : PLift (certOK3 1427 [1697, 2289, 14507, 123713, 4279, 357, 2789640231] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1697 : certOK3 1427 [1697, 2289, 14507, 123713, 4279, 357, 2789640231] = true := ok1427_1697C.down
private def ok1427_1699C : PLift (certOK3 1427 [1699, 2287, 14490, 123277, 4284, 357, 2792924085] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1699 : certOK3 1427 [1699, 2287, 14490, 123277, 4284, 357, 2792924085] = true := ok1427_1699C.down
private def ok1427_1709C : PLift (certOK3 1427 [1709, 2281, 14405, 121129, 4284, 357, 2809343355] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1709 : certOK3 1427 [1709, 2281, 14405, 121129, 4284, 357, 2809343355] = true := ok1427_1709C.down
private def ok1427_1721C : PLift (certOK3 1427 [1721, 2274, 14305, 118615, 1158, 96, 2829046479] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1721 : certOK3 1427 [1721, 2274, 14305, 118615, 1158, 96, 2829046479] = true := ok1427_1721C.down
private def ok1427_1723C : PLift (certOK3 1427 [1723, 2273, 14288, 118203, 1158, 96, 2832330333] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1723 : certOK3 1427 [1723, 2273, 14288, 118203, 1158, 96, 2832330333] = true := ok1427_1723C.down
private def ok1427_1733C : PLift (certOK3 1427 [1733, 2267, 14206, 116171, 1158, 96, 2848749603] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1733 : certOK3 1427 [1733, 2267, 14206, 116171, 1158, 96, 2848749603] = true := ok1427_1733C.down
private def ok1427_1741C : PLift (certOK3 1427 [1741, 2263, 14140, 114579, 1158, 96, 2861885019] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1741 : certOK3 1427 [1741, 2263, 14140, 114579, 1158, 96, 2861885019] = true := ok1427_1741C.down
private def ok1427_1747C : PLift (certOK3 1427 [1747, 2259, 14092, 113404, 1158, 96, 2871736581] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1747 : certOK3 1427 [1747, 2259, 14092, 113404, 1158, 96, 2871736581] = true := ok1427_1747C.down
private def ok1427_1753C : PLift (certOK3 1427 [1753, 2256, 14044, 112245, 1158, 96, 2881588143] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1753 : certOK3 1427 [1753, 2256, 14044, 112245, 1158, 96, 2881588143] = true := ok1427_1753C.down
private def ok1427_1759C : PLift (certOK3 1427 [1759, 2253, 13996, 111101, 1158, 96, 2891439705] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1759 : certOK3 1427 [1759, 2253, 13996, 111101, 1158, 96, 2891439705] = true := ok1427_1759C.down
private def ok1427_1777C : PLift (certOK3 1427 [1777, 2243, 13854, 107763, 1158, 96, 2920994391] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1777 : certOK3 1427 [1777, 2243, 13854, 107763, 1158, 96, 2920994391] = true := ok1427_1777C.down
private def ok1427_1783C : PLift (certOK3 1427 [1783, 2240, 13808, 106680, 1158, 96, 2930845953] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1783 : certOK3 1427 [1783, 2240, 13808, 106680, 1158, 96, 2930845953] = true := ok1427_1783C.down
private def ok1427_1787C : PLift (certOK3 1427 [1787, 2238, 13777, 105966, 1158, 96, 2937413661] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1787 : certOK3 1427 [1787, 2238, 13777, 105966, 1158, 96, 2937413661] = true := ok1427_1787C.down
private def ok1427_1789C : PLift (certOK3 1427 [1789, 2237, 13761, 105611, 1158, 96, 2940697515] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1789 : certOK3 1427 [1789, 2237, 13761, 105611, 1158, 96, 2940697515] = true := ok1427_1789C.down
private def ok1427_1801C : PLift (certOK3 1427 [1801, 2231, 13670, 103516, 1158, 96, 2960400639] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1801 : certOK3 1427 [1801, 2231, 13670, 103516, 1158, 96, 2960400639] = true := ok1427_1801C.down
private def ok1427_1811C : PLift (certOK3 1427 [1811, 2225, 13594, 101813, 1158, 96, 2976819909] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1811 : certOK3 1427 [1811, 2225, 13594, 101813, 1158, 96, 2976819909] = true := ok1427_1811C.down
private def ok1427_1823C : PLift (certOK3 1427 [1823, 2219, 13505, 99818, 1158, 96, 2996523033] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1823 : certOK3 1427 [1823, 2219, 13505, 99818, 1158, 96, 2996523033] = true := ok1427_1823C.down
private def ok1427_1831C : PLift (certOK3 1427 [1831, 2216, 13446, 98517, 1158, 96, 3009658449] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1831 : certOK3 1427 [1831, 2216, 13446, 98517, 1158, 96, 3009658449] = true := ok1427_1831C.down
private def ok1427_1847C : PLift (certOK3 1427 [1847, 2208, 13329, 95981, 1158, 96, 3035929281] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1847 : certOK3 1427 [1847, 2208, 13329, 95981, 1158, 96, 3035929281] = true := ok1427_1847C.down
private def ok1427_1861C : PLift (certOK3 1427 [1861, 2201, 13229, 93834, 1158, 96, 3058916259] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1861 : certOK3 1427 [1861, 2201, 13229, 93834, 1158, 96, 3058916259] = true := ok1427_1861C.down
private def ok1427_1867C : PLift (certOK3 1427 [1867, 2198, 13187, 92933, 1158, 96, 3068767821] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1867 : certOK3 1427 [1867, 2198, 13187, 92933, 1158, 96, 3068767821] = true := ok1427_1867C.down
private def ok1427_1871C : PLift (certOK3 1427 [1871, 2197, 13159, 92339, 1158, 96, 3075335529] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1871 : certOK3 1427 [1871, 2197, 13159, 92339, 1158, 96, 3075335529] = true := ok1427_1871C.down
private def ok1427_1873C : PLift (certOK3 1427 [1873, 2196, 13144, 92043, 1158, 96, 3078619383] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1873 : certOK3 1427 [1873, 2196, 13144, 92043, 1158, 96, 3078619383] = true := ok1427_1873C.down
private def ok1427_1877C : PLift (certOK3 1427 [1877, 2194, 13117, 91457, 1158, 96, 3085187091] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1877 : certOK3 1427 [1877, 2194, 13117, 91457, 1158, 96, 3085187091] = true := ok1427_1877C.down
private def ok1427_1879C : PLift (certOK3 1427 [1879, 2193, 13103, 91166, 1158, 96, 3088470945] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1879 : certOK3 1427 [1879, 2193, 13103, 91166, 1158, 96, 3088470945] = true := ok1427_1879C.down
private def ok1427_1889C : PLift (certOK3 1427 [1889, 2188, 13033, 89727, 1158, 96, 3104890215] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1889 : certOK3 1427 [1889, 2188, 13033, 89727, 1158, 96, 3104890215] = true := ok1427_1889C.down
private def ok1427_1901C : PLift (certOK3 1427 [1901, 2183, 12951, 88040, 1158, 96, 3124593339] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1901 : certOK3 1427 [1901, 2183, 12951, 88040, 1158, 96, 3124593339] = true := ok1427_1901C.down
private def ok1427_1907C : PLift (certOK3 1427 [1907, 2180, 12910, 87213, 1158, 96, 3134444901] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1907 : certOK3 1427 [1907, 2180, 12910, 87213, 1158, 96, 3134444901] = true := ok1427_1907C.down
private def ok1427_1913C : PLift (certOK3 1427 [1913, 2178, 12870, 86395, 1158, 96, 3144296463] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1913 : certOK3 1427 [1913, 2178, 12870, 86395, 1158, 96, 3144296463] = true := ok1427_1913C.down
private def ok1427_1931C : PLift (certOK3 1427 [1931, 2170, 12750, 84004, 1158, 96, 3173851149] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1931 : certOK3 1427 [1931, 2170, 12750, 84004, 1158, 96, 3173851149] = true := ok1427_1931C.down
private def ok1427_1933C : PLift (certOK3 1427 [1933, 2169, 12737, 83744, 1158, 96, 3177135003] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1933 : certOK3 1427 [1933, 2169, 12737, 83744, 1158, 96, 3177135003] = true := ok1427_1933C.down
private def ok1427_1949C : PLift (certOK3 1427 [1949, 2163, 12632, 81701, 1158, 96, 3203405835] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1949 : certOK3 1427 [1949, 2163, 12632, 81701, 1158, 96, 3203405835] = true := ok1427_1949C.down
private def ok1427_1951C : PLift (certOK3 1427 [1951, 2162, 12619, 81450, 1158, 96, 3206689689] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1951 : certOK3 1427 [1951, 2162, 12619, 81450, 1158, 96, 3206689689] = true := ok1427_1951C.down
private def ok1427_1973C : PLift (certOK3 1427 [1973, 2153, 12479, 78758, 1158, 96, 3242812083] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1973 : certOK3 1427 [1973, 2153, 12479, 78758, 1158, 96, 3242812083] = true := ok1427_1973C.down
private def ok1427_1979C : PLift (certOK3 1427 [1979, 2151, 12441, 78045, 1158, 96, 3252663645] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1979 : certOK3 1427 [1979, 2151, 12441, 78045, 1158, 96, 3252663645] = true := ok1427_1979C.down
private def ok1427_1987C : PLift (certOK3 1427 [1987, 2147, 12391, 77107, 1158, 96, 3265799061] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1987 : certOK3 1427 [1987, 2147, 12391, 77107, 1158, 96, 3265799061] = true := ok1427_1987C.down
private def ok1427_1993C : PLift (certOK3 1427 [1993, 2145, 12353, 76413, 1158, 96, 3275650623] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1993 : certOK3 1427 [1993, 2145, 12353, 76413, 1158, 96, 3275650623] = true := ok1427_1993C.down
private def ok1427_1997C : PLift (certOK3 1427 [1997, 2144, 12329, 75955, 1158, 96, 3282218331] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1997 : certOK3 1427 [1997, 2144, 12329, 75955, 1158, 96, 3282218331] = true := ok1427_1997C.down
private def ok1427_1999C : PLift (certOK3 1427 [1999, 2143, 12316, 75728, 1158, 96, 3285502185] = true) := ⟨by decide +kernel⟩
private lemma ok1427_1999 : certOK3 1427 [1999, 2143, 12316, 75728, 1158, 96, 3285502185] = true := ok1427_1999C.down
private def ok1427_2003C : PLift (certOK3 1427 [2003, 2141, 12292, 75276, 1158, 96, 3292069893] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2003 : certOK3 1427 [2003, 2141, 12292, 75276, 1158, 96, 3292069893] = true := ok1427_2003C.down
private def ok1427_2011C : PLift (certOK3 1427 [2011, 2138, 12243, 74382, 1158, 96, 3305205309] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2011 : certOK3 1427 [2011, 2138, 12243, 74382, 1158, 96, 3305205309] = true := ok1427_2011C.down
private def ok1427_2017C : PLift (certOK3 1427 [2017, 2136, 12207, 73721, 1158, 96, 3315056871] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2017 : certOK3 1427 [2017, 2136, 12207, 73721, 1158, 96, 3315056871] = true := ok1427_2017C.down
private def ok1427_2027C : PLift (certOK3 1427 [2027, 2132, 12146, 72636, 1158, 96, 3331476141] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2027 : certOK3 1427 [2027, 2132, 12146, 72636, 1158, 96, 3331476141] = true := ok1427_2027C.down
private def ok1427_2029C : PLift (certOK3 1427 [2029, 2132, 12134, 72422, 1158, 96, 3334759995] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2029 : certOK3 1427 [2029, 2132, 12134, 72422, 1158, 96, 3334759995] = true := ok1427_2029C.down
private def ok1427_2039C : PLift (certOK3 1427 [2039, 2128, 12075, 71362, 1158, 96, 3351179265] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2039 : certOK3 1427 [2039, 2128, 12075, 71362, 1158, 96, 3351179265] = true := ok1427_2039C.down
private def ok1427_2053C : PLift (certOK3 1427 [2053, 2123, 11993, 69914, 1158, 96, 3374166243] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2053 : certOK3 1427 [2053, 2123, 11993, 69914, 1158, 96, 3374166243] = true := ok1427_2053C.down
private def ok1427_2063C : PLift (certOK3 1427 [2063, 2119, 11935, 68903, 1158, 96, 3390585513] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2063 : certOK3 1427 [2063, 2119, 11935, 68903, 1158, 96, 3390585513] = true := ok1427_2063C.down
private def ok1427_2069C : PLift (certOK3 1427 [2069, 2117, 11900, 68306, 1158, 96, 3400437075] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2069 : certOK3 1427 [2069, 2117, 11900, 68306, 1158, 96, 3400437075] = true := ok1427_2069C.down
private def ok1427_2081C : PLift (certOK3 1427 [2081, 2113, 11831, 67132, 1158, 96, 3420140199] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2081 : certOK3 1427 [2081, 2113, 11831, 67132, 1158, 96, 3420140199] = true := ok1427_2081C.down
private def ok1427_2083C : PLift (certOK3 1427 [2083, 2112, 11820, 66939, 1158, 96, 3423424053] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2083 : certOK3 1427 [2083, 2112, 11820, 66939, 1158, 96, 3423424053] = true := ok1427_2083C.down
private def ok1427_2087C : PLift (certOK3 1427 [2087, 2111, 11797, 66555, 1158, 96, 3429991761] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2087 : certOK3 1427 [2087, 2111, 11797, 66555, 1158, 96, 3429991761] = true := ok1427_2087C.down
private def ok1427_2089C : PLift (certOK3 1427 [2089, 2110, 11786, 66364, 1158, 96, 3433275615] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2089 : certOK3 1427 [2089, 2110, 11786, 66364, 1158, 96, 3433275615] = true := ok1427_2089C.down
private def ok1427_2099C : PLift (certOK3 1427 [2099, 2107, 11730, 65421, 1158, 96, 3449694885] = true) := ⟨by decide +kernel⟩
private lemma ok1427_2099 : certOK3 1427 [2099, 2107, 11730, 65421, 1158, 96, 3449694885] = true := ok1427_2099C.down

private def window1427C : PLift (windowOK4 1427 1429 2104 [1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] = true) := ⟨by decide +kernel⟩

private lemma chain1427 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1427,1,false)] (1427 + 2) 4 (10^21) := by
  refine linkG4 window1427C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1427_1429, boxG3 ok1427_1433, boxG3 ok1427_1439, boxG3 ok1427_1447, boxG3 ok1427_1451, boxG3 ok1427_1453, boxG3 ok1427_1459, boxG3 ok1427_1471, boxG3 ok1427_1481, boxG3 ok1427_1483, boxG3 ok1427_1487, boxG3 ok1427_1489, boxG3 ok1427_1493, boxG3 ok1427_1499, boxG3 ok1427_1511, boxG3 ok1427_1523, boxG3 ok1427_1531, boxG3 ok1427_1543, boxG3 ok1427_1549, boxG3 ok1427_1553, boxG3 ok1427_1559, boxG3 ok1427_1567, boxG3 ok1427_1571, boxG3 ok1427_1579, boxG3 ok1427_1583, boxG3 ok1427_1597, boxG3 ok1427_1601, boxG3 ok1427_1607, boxG3 ok1427_1609, boxG3 ok1427_1613, boxG3 ok1427_1619, boxG3 ok1427_1621, boxG3 ok1427_1627, boxG3 ok1427_1637, boxG3 ok1427_1657, boxG3 ok1427_1663, boxG3 ok1427_1667, boxG3 ok1427_1669, boxG3 ok1427_1693, boxG3 ok1427_1697, boxG3 ok1427_1699, boxG3 ok1427_1709, boxG3 ok1427_1721, boxG3 ok1427_1723, boxG3 ok1427_1733, boxG3 ok1427_1741, boxG3 ok1427_1747, boxG3 ok1427_1753, boxG3 ok1427_1759, boxG3 ok1427_1777, boxG3 ok1427_1783, boxG3 ok1427_1787, boxG3 ok1427_1789, boxG3 ok1427_1801, boxG3 ok1427_1811, boxG3 ok1427_1823, boxG3 ok1427_1831, boxG3 ok1427_1847, boxG3 ok1427_1861, boxG3 ok1427_1867, boxG3 ok1427_1871, boxG3 ok1427_1873, boxG3 ok1427_1877, boxG3 ok1427_1879, boxG3 ok1427_1889, boxG3 ok1427_1901, boxG3 ok1427_1907, boxG3 ok1427_1913, boxG3 ok1427_1931, boxG3 ok1427_1933, boxG3 ok1427_1949, boxG3 ok1427_1951, boxG3 ok1427_1973, boxG3 ok1427_1979, boxG3 ok1427_1987, boxG3 ok1427_1993, boxG3 ok1427_1997, boxG3 ok1427_1999, boxG3 ok1427_2003, boxG3 ok1427_2011, boxG3 ok1427_2017, boxG3 ok1427_2027, boxG3 ok1427_2029, boxG3 ok1427_2039, boxG3 ok1427_2053, boxG3 ok1427_2063, boxG3 ok1427_2069, boxG3 ok1427_2081, boxG3 ok1427_2083, boxG3 ok1427_2087, boxG3 ok1427_2089, boxG3 ok1427_2099]


private def band_okC : PLift (bandOK 1409 1429 [1409, 1423, 1427] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1409, 1423, 1427], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  exacts [chain1409, chain1423, chain1427]

end Erdos470Band1409

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := Erdos470Band1409.bandG5 Erdos470Band1409.band_okC.down Erdos470Band1409.chains
