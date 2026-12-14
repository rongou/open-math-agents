import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1231, 1249).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1231 ≤ A < 1249 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1231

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

private def ok1231_1237C : PLift (certOK3 1231 [1237, 3062, 21422, 369784, 3626, 302, 1755324879] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1237 : certOK3 1231 [1237, 3062, 21422, 369784, 3626, 302, 1755324879] = true := ok1231_1237C.down
private def ok1231_1249C : PLift (certOK3 1231 [1249, 3038, 21217, 359244, 3638, 303, 1772325555] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1249 : certOK3 1231 [1249, 3038, 21217, 359244, 3638, 303, 1772325555] = true := ok1231_1249C.down
private def ok1231_1259C : PLift (certOK3 1231 [1259, 3019, 21048, 350765, 3648, 304, 1786492785] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1259 : certOK3 1231 [1259, 3019, 21048, 350765, 3648, 304, 1786492785] = true := ok1231_1259C.down
private def ok1231_1277C : PLift (certOK3 1231 [1277, 2985, 20752, 336163, 3666, 305, 1811993799] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1277 : certOK3 1231 [1277, 2985, 20752, 336163, 3666, 305, 1811993799] = true := ok1231_1277C.down
private def ok1231_1279C : PLift (certOK3 1231 [1279, 2981, 20720, 334591, 3668, 306, 1814827245] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1279 : certOK3 1231 [1279, 2981, 20720, 334591, 3668, 306, 1814827245] = true := ok1231_1279C.down
private def ok1231_1283C : PLift (certOK3 1231 [1283, 2974, 20655, 331476, 3672, 306, 1820494137] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1283 : certOK3 1231 [1283, 2974, 20655, 331476, 3672, 306, 1820494137] = true := ok1231_1283C.down
private def ok1231_1289C : PLift (certOK3 1231 [1289, 2963, 20559, 326876, 3678, 306, 1828994475] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1289 : certOK3 1231 [1289, 2963, 20559, 326876, 3678, 306, 1828994475] = true := ok1231_1289C.down
private def ok1231_1291C : PLift (certOK3 1231 [1291, 2960, 20527, 325361, 3680, 307, 1831827921] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1291 : certOK3 1231 [1291, 2960, 20527, 325361, 3680, 307, 1831827921] = true := ok1231_1291C.down
private def ok1231_1297C : PLift (certOK3 1231 [1297, 2949, 20432, 320874, 3686, 307, 1840328259] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1297 : certOK3 1231 [1297, 2949, 20432, 320874, 3686, 307, 1840328259] = true := ok1231_1297C.down
private def ok1231_1301C : PLift (certOK3 1231 [1301, 2943, 20369, 317928, 3690, 307, 1845995151] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1301 : certOK3 1231 [1301, 2943, 20369, 317928, 3690, 307, 1845995151] = true := ok1231_1301C.down
private def ok1231_1303C : PLift (certOK3 1231 [1303, 2939, 20338, 316468, 3692, 308, 1848828597] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1303 : certOK3 1231 [1303, 2939, 20338, 316468, 3692, 308, 1848828597] = true := ok1231_1303C.down
private def ok1231_1307C : PLift (certOK3 1231 [1307, 2932, 20276, 313576, 3696, 308, 1854495489] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1307 : certOK3 1231 [1307, 2932, 20276, 313576, 3696, 308, 1854495489] = true := ok1231_1307C.down
private def ok1231_1319C : PLift (certOK3 1231 [1319, 2913, 20092, 305108, 1158, 96, 1871496165] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1319 : certOK3 1231 [1319, 2913, 20092, 305108, 1158, 96, 1871496165] = true := ok1231_1319C.down
private def ok1231_1321C : PLift (certOK3 1231 [1321, 2909, 20061, 303726, 1158, 96, 1874329611] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1321 : certOK3 1231 [1321, 2909, 20061, 303726, 1158, 96, 1874329611] = true := ok1231_1321C.down
private def ok1231_1327C : PLift (certOK3 1231 [1327, 2900, 19971, 299631, 1158, 96, 1882829949] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1327 : certOK3 1231 [1327, 2900, 19971, 299631, 1158, 96, 1882829949] = true := ok1231_1327C.down
private def ok1231_1361C : PLift (certOK3 1231 [1361, 2848, 19472, 277763, 1158, 96, 1930998531] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1361 : certOK3 1231 [1361, 2848, 19472, 277763, 1158, 96, 1930998531] = true := ok1231_1361C.down
private def ok1231_1367C : PLift (certOK3 1231 [1367, 2839, 19387, 274127, 1158, 96, 1939498869] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1367 : certOK3 1231 [1367, 2839, 19387, 274127, 1158, 96, 1939498869] = true := ok1231_1367C.down
private def ok1231_1373C : PLift (certOK3 1231 [1373, 2831, 19302, 270554, 1158, 96, 1947999207] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1373 : certOK3 1231 [1373, 2831, 19302, 270554, 1158, 96, 1947999207] = true := ok1231_1373C.down
private def ok1231_1381C : PLift (certOK3 1231 [1381, 2819, 19190, 265886, 1158, 96, 1959332991] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1381 : certOK3 1231 [1381, 2819, 19190, 265886, 1158, 96, 1959332991] = true := ok1231_1381C.down
private def ok1231_1399C : PLift (certOK3 1231 [1399, 2795, 18944, 255769, 1158, 96, 1984834005] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1399 : certOK3 1231 [1399, 2795, 18944, 255769, 1158, 96, 1984834005] = true := ok1231_1399C.down
private def ok1231_1409C : PLift (certOK3 1231 [1409, 2782, 18809, 250369, 1158, 96, 1999001235] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1409 : certOK3 1231 [1409, 2782, 18809, 250369, 1158, 96, 1999001235] = true := ok1231_1409C.down
private def ok1231_1423C : PLift (certOK3 1231 [1423, 2764, 18624, 243062, 1158, 96, 2018835357] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1423 : certOK3 1231 [1423, 2764, 18624, 243062, 1158, 96, 2018835357] = true := ok1231_1423C.down
private def ok1231_1427C : PLift (certOK3 1231 [1427, 2759, 18572, 241027, 1158, 96, 2024502249] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1427 : certOK3 1231 [1427, 2759, 18572, 241027, 1158, 96, 2024502249] = true := ok1231_1427C.down
private def ok1231_1429C : PLift (certOK3 1231 [1429, 2756, 18546, 240017, 1158, 96, 2027335695] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1429 : certOK3 1231 [1429, 2756, 18546, 240017, 1158, 96, 2027335695] = true := ok1231_1429C.down
private def ok1231_1433C : PLift (certOK3 1231 [1433, 2751, 18495, 238016, 1158, 96, 2033002587] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1433 : certOK3 1231 [1433, 2751, 18495, 238016, 1158, 96, 2033002587] = true := ok1231_1433C.down
private def ok1231_1439C : PLift (certOK3 1231 [1439, 2744, 18417, 235055, 1158, 96, 2041502925] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1439 : certOK3 1231 [1439, 2744, 18417, 235055, 1158, 96, 2041502925] = true := ok1231_1439C.down
private def ok1231_1447C : PLift (certOK3 1231 [1447, 2734, 18316, 231183, 1158, 96, 2052836709] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1447 : certOK3 1231 [1447, 2734, 18316, 231183, 1158, 96, 2052836709] = true := ok1231_1447C.down
private def ok1231_1451C : PLift (certOK3 1231 [1451, 2730, 18265, 229279, 1158, 96, 2058503601] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1451 : certOK3 1231 [1451, 2730, 18265, 229279, 1158, 96, 2058503601] = true := ok1231_1451C.down
private def ok1231_1453C : PLift (certOK3 1231 [1453, 2727, 18240, 228335, 1158, 96, 2061337047] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1453 : certOK3 1231 [1453, 2727, 18240, 228335, 1158, 96, 2061337047] = true := ok1231_1453C.down
private def ok1231_1459C : PLift (certOK3 1231 [1459, 2720, 18165, 225534, 1158, 96, 2069837385] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1459 : certOK3 1231 [1459, 2720, 18165, 225534, 1158, 96, 2069837385] = true := ok1231_1459C.down
private def ok1231_1471C : PLift (certOK3 1231 [1471, 2706, 18017, 220066, 1158, 96, 2086838061] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1471 : certOK3 1231 [1471, 2706, 18017, 220066, 1158, 96, 2086838061] = true := ok1231_1471C.down
private def ok1231_1481C : PLift (certOK3 1231 [1481, 2695, 17896, 215644, 1158, 96, 2101005291] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1481 : certOK3 1231 [1481, 2695, 17896, 215644, 1158, 96, 2101005291] = true := ok1231_1481C.down
private def ok1231_1483C : PLift (certOK3 1231 [1483, 2693, 17871, 214774, 1158, 96, 2103838737] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1483 : certOK3 1231 [1483, 2693, 17871, 214774, 1158, 96, 2103838737] = true := ok1231_1483C.down
private def ok1231_1487C : PLift (certOK3 1231 [1487, 2689, 17823, 213048, 1158, 96, 2109505629] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1487 : certOK3 1231 [1487, 2689, 17823, 213048, 1158, 96, 2109505629] = true := ok1231_1487C.down
private def ok1231_1489C : PLift (certOK3 1231 [1489, 2686, 17799, 212192, 1158, 96, 2112339075] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1489 : certOK3 1231 [1489, 2686, 17799, 212192, 1158, 96, 2112339075] = true := ok1231_1489C.down
private def ok1231_1493C : PLift (certOK3 1231 [1493, 2682, 17752, 210493, 1158, 96, 2118005967] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1493 : certOK3 1231 [1493, 2682, 17752, 210493, 1158, 96, 2118005967] = true := ok1231_1493C.down
private def ok1231_1499C : PLift (certOK3 1231 [1499, 2676, 17681, 207979, 1158, 96, 2126506305] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1499 : certOK3 1231 [1499, 2676, 17681, 207979, 1158, 96, 2126506305] = true := ok1231_1499C.down
private def ok1231_1511C : PLift (certOK3 1231 [1511, 2663, 17540, 203070, 1158, 96, 2143506981] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1511 : certOK3 1231 [1511, 2663, 17540, 203070, 1158, 96, 2143506981] = true := ok1231_1511C.down
private def ok1231_1523C : PLift (certOK3 1231 [1523, 2651, 17402, 198313, 1158, 96, 2160507657] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1523 : certOK3 1231 [1523, 2651, 17402, 198313, 1158, 96, 2160507657] = true := ok1231_1523C.down
private def ok1231_1531C : PLift (certOK3 1231 [1531, 2643, 17311, 195225, 1158, 96, 2171841441] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1531 : certOK3 1231 [1531, 2643, 17311, 195225, 1158, 96, 2171841441] = true := ok1231_1531C.down
private def ok1231_1543C : PLift (certOK3 1231 [1543, 2631, 17177, 190711, 1158, 96, 2188842117] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1543 : certOK3 1231 [1543, 2631, 17177, 190711, 1158, 96, 2188842117] = true := ok1231_1543C.down
private def ok1231_1549C : PLift (certOK3 1231 [1549, 2625, 17110, 188507, 1158, 96, 2197342455] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1549 : certOK3 1231 [1549, 2625, 17110, 188507, 1158, 96, 2197342455] = true := ok1231_1549C.down
private def ok1231_1553C : PLift (certOK3 1231 [1553, 2621, 17066, 187056, 1158, 96, 2203009347] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1553 : certOK3 1231 [1553, 2621, 17066, 187056, 1158, 96, 2203009347] = true := ok1231_1553C.down
private def ok1231_1559C : PLift (certOK3 1231 [1559, 2616, 17001, 184907, 1158, 96, 2211509685] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1559 : certOK3 1231 [1559, 2616, 17001, 184907, 1158, 96, 2211509685] = true := ok1231_1559C.down
private def ok1231_1567C : PLift (certOK3 1231 [1567, 2608, 16914, 182093, 1158, 96, 2222843469] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1567 : certOK3 1231 [1567, 2608, 16914, 182093, 1158, 96, 2222843469] = true := ok1231_1567C.down
private def ok1231_1571C : PLift (certOK3 1231 [1571, 2605, 16871, 180707, 1158, 96, 2228510361] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1571 : certOK3 1231 [1571, 2605, 16871, 180707, 1158, 96, 2228510361] = true := ok1231_1571C.down
private def ok1231_1579C : PLift (certOK3 1231 [1579, 2597, 16786, 177978, 1158, 96, 2239844145] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1579 : certOK3 1231 [1579, 2597, 16786, 177978, 1158, 96, 2239844145] = true := ok1231_1579C.down
private def ok1231_1583C : PLift (certOK3 1231 [1583, 2594, 16743, 176634, 1158, 96, 2245511037] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1583 : certOK3 1231 [1583, 2594, 16743, 176634, 1158, 96, 2245511037] = true := ok1231_1583C.down
private def ok1231_1597C : PLift (certOK3 1231 [1597, 2581, 16596, 172035, 1158, 96, 2265345159] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1597 : certOK3 1231 [1597, 2581, 16596, 172035, 1158, 96, 2265345159] = true := ok1231_1597C.down
private def ok1231_1601C : PLift (certOK3 1231 [1601, 2578, 16555, 170750, 1158, 96, 2271012051] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1601 : certOK3 1231 [1601, 2578, 16555, 170750, 1158, 96, 2271012051] = true := ok1231_1601C.down
private def ok1231_1607C : PLift (certOK3 1231 [1607, 2573, 16493, 168847, 1158, 96, 2279512389] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1607 : certOK3 1231 [1607, 2573, 16493, 168847, 1158, 96, 2279512389] = true := ok1231_1607C.down
private def ok1231_1609C : PLift (certOK3 1231 [1609, 2571, 16473, 168219, 1158, 96, 2282345835] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1609 : certOK3 1231 [1609, 2571, 16473, 168219, 1158, 96, 2282345835] = true := ok1231_1609C.down
private def ok1231_1613C : PLift (certOK3 1231 [1613, 2568, 16432, 166972, 1158, 96, 2288012727] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1613 : certOK3 1231 [1613, 2568, 16432, 166972, 1158, 96, 2288012727] = true := ok1231_1613C.down
private def ok1231_1619C : PLift (certOK3 1231 [1619, 2563, 16371, 165125, 1158, 96, 2296513065] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1619 : certOK3 1231 [1619, 2563, 16371, 165125, 1158, 96, 2296513065] = true := ok1231_1619C.down
private def ok1231_1621C : PLift (certOK3 1231 [1621, 2561, 16351, 164515, 1158, 96, 2299346511] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1621 : certOK3 1231 [1621, 2561, 16351, 164515, 1158, 96, 2299346511] = true := ok1231_1621C.down
private def ok1231_1627C : PLift (certOK3 1231 [1627, 2556, 16291, 162704, 1158, 96, 2307846849] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1627 : certOK3 1231 [1627, 2556, 16291, 162704, 1158, 96, 2307846849] = true := ok1231_1627C.down
private def ok1231_1637C : PLift (certOK3 1231 [1637, 2548, 16191, 159744, 1158, 96, 2322014079] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1637 : certOK3 1231 [1637, 2548, 16191, 159744, 1158, 96, 2322014079] = true := ok1231_1637C.down
private def ok1231_1657C : PLift (certOK3 1231 [1657, 2532, 15996, 154036, 1158, 96, 2350348539] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1657 : certOK3 1231 [1657, 2532, 15996, 154036, 1158, 96, 2350348539] = true := ok1231_1657C.down
private def ok1231_1663C : PLift (certOK3 1231 [1663, 2527, 15938, 152377, 1158, 96, 2358848877] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1663 : certOK3 1231 [1663, 2527, 15938, 152377, 1158, 96, 2358848877] = true := ok1231_1663C.down
private def ok1231_1667C : PLift (certOK3 1231 [1667, 2524, 15900, 151284, 1158, 96, 2364515769] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1667 : certOK3 1231 [1667, 2524, 15900, 151284, 1158, 96, 2364515769] = true := ok1231_1667C.down
private def ok1231_1669C : PLift (certOK3 1231 [1669, 2523, 15881, 150741, 1158, 96, 2367349215] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1669 : certOK3 1231 [1669, 2523, 15881, 150741, 1158, 96, 2367349215] = true := ok1231_1669C.down
private def ok1231_1693C : PLift (certOK3 1231 [1693, 2505, 15656, 144429, 1158, 96, 2401350567] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1693 : certOK3 1231 [1693, 2505, 15656, 144429, 1158, 96, 2401350567] = true := ok1231_1693C.down
private def ok1231_1697C : PLift (certOK3 1231 [1697, 2502, 15619, 143411, 1158, 96, 2407017459] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1697 : certOK3 1231 [1697, 2502, 15619, 143411, 1158, 96, 2407017459] = true := ok1231_1697C.down
private def ok1231_1699C : PLift (certOK3 1231 [1699, 2500, 15601, 142906, 1158, 96, 2409850905] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1699 : certOK3 1231 [1699, 2500, 15601, 142906, 1158, 96, 2409850905] = true := ok1231_1699C.down
private def ok1231_1709C : PLift (certOK3 1231 [1709, 2493, 15510, 140415, 1158, 96, 2424018135] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1709 : certOK3 1231 [1709, 2493, 15510, 140415, 1158, 96, 2424018135] = true := ok1231_1709C.down
private def ok1231_1721C : PLift (certOK3 1231 [1721, 2485, 15401, 137501, 1158, 96, 2441018811] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1721 : certOK3 1231 [1721, 2485, 15401, 137501, 1158, 96, 2441018811] = true := ok1231_1721C.down
private def ok1231_1723C : PLift (certOK3 1231 [1723, 2483, 15384, 137023, 1158, 96, 2443852257] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1723 : certOK3 1231 [1723, 2483, 15384, 137023, 1158, 96, 2443852257] = true := ok1231_1723C.down
private def ok1231_1733C : PLift (certOK3 1231 [1733, 2476, 15295, 134668, 1158, 96, 2458019487] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1733 : certOK3 1231 [1733, 2476, 15295, 134668, 1158, 96, 2458019487] = true := ok1231_1733C.down
private def ok1231_1741C : PLift (certOK3 1231 [1741, 2471, 15225, 132822, 1158, 96, 2469353271] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1741 : certOK3 1231 [1741, 2471, 15225, 132822, 1158, 96, 2469353271] = true := ok1231_1741C.down
private def ok1231_1747C : PLift (certOK3 1231 [1747, 2467, 15172, 131460, 1158, 96, 2477853609] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1747 : certOK3 1231 [1747, 2467, 15172, 131460, 1158, 96, 2477853609] = true := ok1231_1747C.down
private def ok1231_1753C : PLift (certOK3 1231 [1753, 2463, 15120, 130116, 1158, 96, 2486353947] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1753 : certOK3 1231 [1753, 2463, 15120, 130116, 1158, 96, 2486353947] = true := ok1231_1753C.down
private def ok1231_1759C : PLift (certOK3 1231 [1759, 2459, 15069, 128791, 1158, 96, 2494854285] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1759 : certOK3 1231 [1759, 2459, 15069, 128791, 1158, 96, 2494854285] = true := ok1231_1759C.down
private def ok1231_1777C : PLift (certOK3 1231 [1777, 2448, 14916, 124921, 1158, 96, 2520355299] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1777 : certOK3 1231 [1777, 2448, 14916, 124921, 1158, 96, 2520355299] = true := ok1231_1777C.down
private def ok1231_1783C : PLift (certOK3 1231 [1783, 2444, 14866, 123665, 1158, 96, 2528855637] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1783 : certOK3 1231 [1783, 2444, 14866, 123665, 1158, 96, 2528855637] = true := ok1231_1783C.down
private def ok1231_1787C : PLift (certOK3 1231 [1787, 2441, 14833, 122838, 1158, 96, 2534522529] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1787 : certOK3 1231 [1787, 2441, 14833, 122838, 1158, 96, 2534522529] = true := ok1231_1787C.down
private def ok1231_1789C : PLift (certOK3 1231 [1789, 2440, 14816, 122427, 1158, 96, 2537355975] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1789 : certOK3 1231 [1789, 2440, 14816, 122427, 1158, 96, 2537355975] = true := ok1231_1789C.down
private def ok1231_1801C : PLift (certOK3 1231 [1801, 2433, 14718, 119998, 1158, 96, 2554356651] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1801 : certOK3 1231 [1801, 2433, 14718, 119998, 1158, 96, 2554356651] = true := ok1231_1801C.down
private def ok1231_1811C : PLift (certOK3 1231 [1811, 2427, 14636, 118024, 1158, 96, 2568523881] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1811 : certOK3 1231 [1811, 2427, 14636, 118024, 1158, 96, 2568523881] = true := ok1231_1811C.down
private def ok1231_1823C : PLift (certOK3 1231 [1823, 2420, 14540, 115711, 1158, 96, 2585524557] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1823 : certOK3 1231 [1823, 2420, 14540, 115711, 1158, 96, 2585524557] = true := ok1231_1823C.down
private def ok1231_1831C : PLift (certOK3 1231 [1831, 2415, 14477, 114202, 1158, 96, 2596858341] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1831 : certOK3 1231 [1831, 2415, 14477, 114202, 1158, 96, 2596858341] = true := ok1231_1831C.down
private def ok1231_1847C : PLift (certOK3 1231 [1847, 2406, 14351, 111263, 1158, 96, 2619525909] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1847 : certOK3 1231 [1847, 2406, 14351, 111263, 1158, 96, 2619525909] = true := ok1231_1847C.down
private def ok1231_1861C : PLift (certOK3 1231 [1861, 2398, 14243, 108774, 1158, 96, 2639360031] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1861 : certOK3 1231 [1861, 2398, 14243, 108774, 1158, 96, 2639360031] = true := ok1231_1861C.down
private def ok1231_1867C : PLift (certOK3 1231 [1867, 2395, 14198, 107729, 1158, 96, 2647860369] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1867 : certOK3 1231 [1867, 2395, 14198, 107729, 1158, 96, 2647860369] = true := ok1231_1867C.down
private def ok1231_1871C : PLift (certOK3 1231 [1871, 2392, 14167, 107041, 1158, 96, 2653527261] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1871 : certOK3 1231 [1871, 2392, 14167, 107041, 1158, 96, 2653527261] = true := ok1231_1871C.down
private def ok1231_1873C : PLift (certOK3 1231 [1873, 2391, 14152, 106699, 1158, 96, 2656360707] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1873 : certOK3 1231 [1873, 2391, 14152, 106699, 1158, 96, 2656360707] = true := ok1231_1873C.down
private def ok1231_1877C : PLift (certOK3 1231 [1877, 2389, 14122, 106019, 1158, 96, 2662027599] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1877 : certOK3 1231 [1877, 2389, 14122, 106019, 1158, 96, 2662027599] = true := ok1231_1877C.down
private def ok1231_1879C : PLift (certOK3 1231 [1879, 2388, 14107, 105681, 1158, 96, 2664861045] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1879 : certOK3 1231 [1879, 2388, 14107, 105681, 1158, 96, 2664861045] = true := ok1231_1879C.down
private def ok1231_1889C : PLift (certOK3 1231 [1889, 2383, 14032, 104013, 1158, 96, 2679028275] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1889 : certOK3 1231 [1889, 2383, 14032, 104013, 1158, 96, 2679028275] = true := ok1231_1889C.down
private def ok1231_1901C : PLift (certOK3 1231 [1901, 2376, 13944, 102058, 1158, 96, 2696028951] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1901 : certOK3 1231 [1901, 2376, 13944, 102058, 1158, 96, 2696028951] = true := ok1231_1901C.down
private def ok1231_1907C : PLift (certOK3 1231 [1907, 2373, 13900, 101099, 1158, 96, 2704529289] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1907 : certOK3 1231 [1907, 2373, 13900, 101099, 1158, 96, 2704529289] = true := ok1231_1907C.down
private def ok1231_1913C : PLift (certOK3 1231 [1913, 2370, 13857, 100151, 1158, 96, 2713029627] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1913 : certOK3 1231 [1913, 2370, 13857, 100151, 1158, 96, 2713029627] = true := ok1231_1913C.down
private def ok1231_1931C : PLift (certOK3 1231 [1931, 2361, 13727, 97379, 1158, 96, 2738530641] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1931 : certOK3 1231 [1931, 2361, 13727, 97379, 1158, 96, 2738530641] = true := ok1231_1931C.down
private def ok1231_1933C : PLift (certOK3 1231 [1933, 2360, 13713, 97078, 1158, 96, 2741364087] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1933 : certOK3 1231 [1933, 2360, 13713, 97078, 1158, 96, 2741364087] = true := ok1231_1933C.down
private def ok1231_1949C : PLift (certOK3 1231 [1949, 2352, 13601, 94709, 1158, 96, 2764031655] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1949 : certOK3 1231 [1949, 2352, 13601, 94709, 1158, 96, 2764031655] = true := ok1231_1949C.down
private def ok1231_1951C : PLift (certOK3 1231 [1951, 2351, 13587, 94418, 1158, 96, 2766865101] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1951 : certOK3 1231 [1951, 2351, 13587, 94418, 1158, 96, 2766865101] = true := ok1231_1951C.down
private def ok1231_1973C : PLift (certOK3 1231 [1973, 2341, 13435, 91298, 1158, 96, 2798033007] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1973 : certOK3 1231 [1973, 2341, 13435, 91298, 1158, 96, 2798033007] = true := ok1231_1973C.down
private def ok1231_1979C : PLift (certOK3 1231 [1979, 2338, 13395, 90471, 1158, 96, 2806533345] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1979 : certOK3 1231 [1979, 2338, 13395, 90471, 1158, 96, 2806533345] = true := ok1231_1979C.down
private def ok1231_1987C : PLift (certOK3 1231 [1987, 2334, 13341, 89384, 1158, 96, 2817867129] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1987 : certOK3 1231 [1987, 2334, 13341, 89384, 1158, 96, 2817867129] = true := ok1231_1987C.down
private def ok1231_1993C : PLift (certOK3 1231 [1993, 2331, 13301, 88580, 1158, 96, 2826367467] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1993 : certOK3 1231 [1993, 2331, 13301, 88580, 1158, 96, 2826367467] = true := ok1231_1993C.down
private def ok1231_1997C : PLift (certOK3 1231 [1997, 2330, 13274, 88049, 1158, 96, 2832034359] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1997 : certOK3 1231 [1997, 2330, 13274, 88049, 1158, 96, 2832034359] = true := ok1231_1997C.down
private def ok1231_1999C : PLift (certOK3 1231 [1999, 2329, 13261, 87785, 1158, 96, 2834867805] = true) := ⟨by decide +kernel⟩
private lemma ok1231_1999 : certOK3 1231 [1999, 2329, 13261, 87785, 1158, 96, 2834867805] = true := ok1231_1999C.down
private def ok1231_2003C : PLift (certOK3 1231 [2003, 2327, 13234, 87261, 1158, 96, 2840534697] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2003 : certOK3 1231 [2003, 2327, 13234, 87261, 1158, 96, 2840534697] = true := ok1231_2003C.down
private def ok1231_2011C : PLift (certOK3 1231 [2011, 2323, 13182, 86225, 1158, 96, 2851868481] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2011 : certOK3 1231 [2011, 2323, 13182, 86225, 1158, 96, 2851868481] = true := ok1231_2011C.down
private def ok1231_2017C : PLift (certOK3 1231 [2017, 2321, 13142, 85458, 1158, 96, 2860368819] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2017 : certOK3 1231 [2017, 2321, 13142, 85458, 1158, 96, 2860368819] = true := ok1231_2017C.down
private def ok1231_2027C : PLift (certOK3 1231 [2027, 2316, 13078, 84201, 1158, 96, 2874536049] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2027 : certOK3 1231 [2027, 2316, 13078, 84201, 1158, 96, 2874536049] = true := ok1231_2027C.down
private def ok1231_2029C : PLift (certOK3 1231 [2029, 2315, 13065, 83952, 1158, 96, 2877369495] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2029 : certOK3 1231 [2029, 2315, 13065, 83952, 1158, 96, 2877369495] = true := ok1231_2029C.down
private def ok1231_2039C : PLift (certOK3 1231 [2039, 2311, 13001, 82724, 1158, 96, 2891536725] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2039 : certOK3 1231 [2039, 2311, 13001, 82724, 1158, 96, 2891536725] = true := ok1231_2039C.down
private def ok1231_2053C : PLift (certOK3 1231 [2053, 2305, 12912, 81045, 1158, 96, 2911370847] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2053 : certOK3 1231 [2053, 2305, 12912, 81045, 1158, 96, 2911370847] = true := ok1231_2053C.down
private def ok1231_2063C : PLift (certOK3 1231 [2063, 2301, 12850, 79874, 1158, 96, 2925538077] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2063 : certOK3 1231 [2063, 2301, 12850, 79874, 1158, 96, 2925538077] = true := ok1231_2063C.down
private def ok1231_2069C : PLift (certOK3 1231 [2069, 2298, 12812, 79181, 1158, 96, 2934038415] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2069 : certOK3 1231 [2069, 2298, 12812, 79181, 1158, 96, 2934038415] = true := ok1231_2069C.down
private def ok1231_2081C : PLift (certOK3 1231 [2081, 2294, 12738, 77821, 1158, 96, 2951039091] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2081 : certOK3 1231 [2081, 2294, 12738, 77821, 1158, 96, 2951039091] = true := ok1231_2081C.down
private def ok1231_2083C : PLift (certOK3 1231 [2083, 2293, 12726, 77597, 1158, 96, 2953872537] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2083 : certOK3 1231 [2083, 2293, 12726, 77597, 1158, 96, 2953872537] = true := ok1231_2083C.down
private def ok1231_2087C : PLift (certOK3 1231 [2087, 2291, 12702, 77152, 1158, 96, 2959539429] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2087 : certOK3 1231 [2087, 2291, 12702, 77152, 1158, 96, 2959539429] = true := ok1231_2087C.down
private def ok1231_2089C : PLift (certOK3 1231 [2089, 2290, 12690, 76931, 1158, 96, 2962372875] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2089 : certOK3 1231 [2089, 2290, 12690, 76931, 1158, 96, 2962372875] = true := ok1231_2089C.down
private def ok1231_2099C : PLift (certOK3 1231 [2099, 2286, 12629, 75838, 1158, 96, 2976540105] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2099 : certOK3 1231 [2099, 2286, 12629, 75838, 1158, 96, 2976540105] = true := ok1231_2099C.down
private def ok1231_2111C : PLift (certOK3 1231 [2111, 2282, 12558, 74553, 1158, 96, 2993540781] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2111 : certOK3 1231 [2111, 2282, 12558, 74553, 1158, 96, 2993540781] = true := ok1231_2111C.down
private def ok1231_2113C : PLift (certOK3 1231 [2113, 2281, 12546, 74342, 1158, 96, 2996374227] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2113 : certOK3 1231 [2113, 2281, 12546, 74342, 1158, 96, 2996374227] = true := ok1231_2113C.down
private def ok1231_2129C : PLift (certOK3 1231 [2129, 2275, 12451, 72680, 1158, 96, 3019041795] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2129 : certOK3 1231 [2129, 2275, 12451, 72680, 1158, 96, 3019041795] = true := ok1231_2129C.down
private def ok1231_2131C : PLift (certOK3 1231 [2131, 2274, 12440, 72475, 1158, 96, 3021875241] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2131 : certOK3 1231 [2131, 2274, 12440, 72475, 1158, 96, 3021875241] = true := ok1231_2131C.down
private def ok1231_2137C : PLift (certOK3 1231 [2137, 2272, 12405, 71867, 1158, 96, 3030375579] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2137 : certOK3 1231 [2137, 2272, 12405, 71867, 1158, 96, 3030375579] = true := ok1231_2137C.down
private def ok1231_2141C : PLift (certOK3 1231 [2141, 2270, 12382, 71466, 1158, 96, 3036042471] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2141 : certOK3 1231 [2141, 2270, 12382, 71466, 1158, 96, 3036042471] = true := ok1231_2141C.down
private def ok1231_2143C : PLift (certOK3 1231 [2143, 2269, 12370, 71266, 1158, 96, 3038875917] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2143 : certOK3 1231 [2143, 2269, 12370, 71266, 1158, 96, 3038875917] = true := ok1231_2143C.down
private def ok1231_2153C : PLift (certOK3 1231 [2153, 2266, 12313, 70278, 1158, 96, 3053043147] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2153 : certOK3 1231 [2153, 2266, 12313, 70278, 1158, 96, 3053043147] = true := ok1231_2153C.down
private def ok1231_2161C : PLift (certOK3 1231 [2161, 2263, 12267, 69501, 1158, 96, 3064376931] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2161 : certOK3 1231 [2161, 2263, 12267, 69501, 1158, 96, 3064376931] = true := ok1231_2161C.down
private def ok1231_2179C : PLift (certOK3 1231 [2179, 2256, 12166, 67795, 1158, 96, 3089877945] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2179 : certOK3 1231 [2179, 2256, 12166, 67795, 1158, 96, 3089877945] = true := ok1231_2179C.down
private def ok1231_2203C : PLift (certOK3 1231 [2203, 2248, 12033, 65605, 1158, 96, 3123879297] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2203 : certOK3 1231 [2203, 2248, 12033, 65605, 1158, 96, 3123879297] = true := ok1231_2203C.down
private def ok1231_2207C : PLift (certOK3 1231 [2207, 2246, 12012, 65249, 1158, 96, 3129546189] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2207 : certOK3 1231 [2207, 2246, 12012, 65249, 1158, 96, 3129546189] = true := ok1231_2207C.down
private def ok1231_2213C : PLift (certOK3 1231 [2213, 2244, 11979, 64721, 1158, 96, 3138046527] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2213 : certOK3 1231 [2213, 2244, 11979, 64721, 1158, 96, 3138046527] = true := ok1231_2213C.down
private def ok1231_2221C : PLift (certOK3 1231 [2221, 2242, 11936, 64024, 1158, 96, 3149380311] = true) := ⟨by decide +kernel⟩
private lemma ok1231_2221 : certOK3 1231 [2221, 2242, 11936, 64024, 1158, 96, 3149380311] = true := ok1231_2221C.down

private def window1231C : PLift (windowOK4 1231 1233 2235 [1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221] = true) := ⟨by decide +kernel⟩

private lemma chain1231 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] (1231 + 2) 4 (10^21) := by
  refine linkG4 window1231C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1231_1237, boxG3 ok1231_1249, boxG3 ok1231_1259, boxG3 ok1231_1277, boxG3 ok1231_1279, boxG3 ok1231_1283, boxG3 ok1231_1289, boxG3 ok1231_1291, boxG3 ok1231_1297, boxG3 ok1231_1301, boxG3 ok1231_1303, boxG3 ok1231_1307, boxG3 ok1231_1319, boxG3 ok1231_1321, boxG3 ok1231_1327, boxG3 ok1231_1361, boxG3 ok1231_1367, boxG3 ok1231_1373, boxG3 ok1231_1381, boxG3 ok1231_1399, boxG3 ok1231_1409, boxG3 ok1231_1423, boxG3 ok1231_1427, boxG3 ok1231_1429, boxG3 ok1231_1433, boxG3 ok1231_1439, boxG3 ok1231_1447, boxG3 ok1231_1451, boxG3 ok1231_1453, boxG3 ok1231_1459, boxG3 ok1231_1471, boxG3 ok1231_1481, boxG3 ok1231_1483, boxG3 ok1231_1487, boxG3 ok1231_1489, boxG3 ok1231_1493, boxG3 ok1231_1499, boxG3 ok1231_1511, boxG3 ok1231_1523, boxG3 ok1231_1531, boxG3 ok1231_1543, boxG3 ok1231_1549, boxG3 ok1231_1553, boxG3 ok1231_1559, boxG3 ok1231_1567, boxG3 ok1231_1571, boxG3 ok1231_1579, boxG3 ok1231_1583, boxG3 ok1231_1597, boxG3 ok1231_1601, boxG3 ok1231_1607, boxG3 ok1231_1609, boxG3 ok1231_1613, boxG3 ok1231_1619, boxG3 ok1231_1621, boxG3 ok1231_1627, boxG3 ok1231_1637, boxG3 ok1231_1657, boxG3 ok1231_1663, boxG3 ok1231_1667, boxG3 ok1231_1669, boxG3 ok1231_1693, boxG3 ok1231_1697, boxG3 ok1231_1699, boxG3 ok1231_1709, boxG3 ok1231_1721, boxG3 ok1231_1723, boxG3 ok1231_1733, boxG3 ok1231_1741, boxG3 ok1231_1747, boxG3 ok1231_1753, boxG3 ok1231_1759, boxG3 ok1231_1777, boxG3 ok1231_1783, boxG3 ok1231_1787, boxG3 ok1231_1789, boxG3 ok1231_1801, boxG3 ok1231_1811, boxG3 ok1231_1823, boxG3 ok1231_1831, boxG3 ok1231_1847, boxG3 ok1231_1861, boxG3 ok1231_1867, boxG3 ok1231_1871, boxG3 ok1231_1873, boxG3 ok1231_1877, boxG3 ok1231_1879, boxG3 ok1231_1889, boxG3 ok1231_1901, boxG3 ok1231_1907, boxG3 ok1231_1913, boxG3 ok1231_1931, boxG3 ok1231_1933, boxG3 ok1231_1949, boxG3 ok1231_1951, boxG3 ok1231_1973, boxG3 ok1231_1979, boxG3 ok1231_1987, boxG3 ok1231_1993, boxG3 ok1231_1997, boxG3 ok1231_1999, boxG3 ok1231_2003, boxG3 ok1231_2011, boxG3 ok1231_2017, boxG3 ok1231_2027, boxG3 ok1231_2029, boxG3 ok1231_2039, boxG3 ok1231_2053, boxG3 ok1231_2063, boxG3 ok1231_2069, boxG3 ok1231_2081, boxG3 ok1231_2083, boxG3 ok1231_2087, boxG3 ok1231_2089, boxG3 ok1231_2099, boxG3 ok1231_2111, boxG3 ok1231_2113, boxG3 ok1231_2129, boxG3 ok1231_2131, boxG3 ok1231_2137, boxG3 ok1231_2141, boxG3 ok1231_2143, boxG3 ok1231_2153, boxG3 ok1231_2161, boxG3 ok1231_2179, boxG3 ok1231_2203, boxG3 ok1231_2207, boxG3 ok1231_2213, boxG3 ok1231_2221]

private def ok1237_1249C : PLift (certOK3 1237 [1249, 3026, 21165, 357502, 3644, 304, 1780949985] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1249 : certOK3 1237 [1249, 3026, 21165, 357502, 3644, 304, 1780949985] = true := ok1237_1249C.down
private def ok1237_1259C : PLift (certOK3 1237 [1259, 3007, 20997, 349064, 3654, 304, 1795186155] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1259 : certOK3 1237 [1259, 3007, 20997, 349064, 3654, 304, 1795186155] = true := ok1237_1259C.down
private def ok1237_1277C : PLift (certOK3 1237 [1277, 2973, 20702, 334533, 3672, 306, 1820811261, 3666] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1277 : certOK3 1237 [1277, 2973, 20702, 334533, 3672, 306, 1820811261, 3666] = true := ok1237_1277C.down
private def ok1237_1279C : PLift (certOK3 1237 [1279, 2970, 20669, 332968, 3674, 306, 1823658495] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1279 : certOK3 1237 [1279, 2970, 20669, 332968, 3674, 306, 1823658495] = true := ok1237_1279C.down
private def ok1237_1283C : PLift (certOK3 1237 [1283, 2962, 20605, 329868, 3678, 306, 1829352963] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1283 : certOK3 1237 [1283, 2962, 20605, 329868, 3678, 306, 1829352963] = true := ok1237_1283C.down
private def ok1237_1289C : PLift (certOK3 1237 [1289, 2952, 20509, 325290, 3684, 307, 1837894665] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1289 : certOK3 1237 [1289, 2952, 20509, 325290, 3684, 307, 1837894665] = true := ok1237_1289C.down
private def eq1237_1291_0C : PLift ([2521, 2531].all (fun x =>
    eqXPQ (2304 * (1237 + 1) * (1291 + 1) * (x + 1)) (2 * (1155 * 1237 * 1291) * x) 20477 3678 x) = true) := ⟨by decide +kernel⟩
private lemma eq1237_1291 : ∀ xs ∈ [[2521, 2531]], xs.all (fun x =>
    eqXPQ (2304 * (1237 + 1) * (1291 + 1) * (x + 1)) (2 * (1155 * 1237 * 1291) * x) 20477 3678 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1237_1291_0C.down]
private def ok1237_1291C : PLift (certOK3E 1237 3678 [[2521, 2531]] [1291, 2948, 20477, 323783, 3686, 307, 1840741899, 3678] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1291 : certOK3E 1237 3678 [[2521, 2531]] [1291, 2948, 20477, 323783, 3686, 307, 1840741899, 3678] = true := ok1237_1291C.down
private def ok1237_1297C : PLift (certOK3 1237 [1297, 2938, 20383, 319317, 3692, 308, 1849283601] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1297 : certOK3 1237 [1297, 2938, 20383, 319317, 3692, 308, 1849283601] = true := ok1237_1297C.down
private def ok1237_1301C : PLift (certOK3 1237 [1301, 2931, 20320, 316386, 3696, 308, 1854978069] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1301 : certOK3 1237 [1301, 2931, 20320, 316386, 3696, 308, 1854978069] = true := ok1237_1301C.down
private def ok1237_1303C : PLift (certOK3 1237 [1303, 2928, 20289, 314933, 3698, 308, 1857825303] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1303 : certOK3 1237 [1303, 2928, 20289, 314933, 3698, 308, 1857825303] = true := ok1237_1303C.down
private def ok1237_1307C : PLift (certOK3 1237 [1307, 2921, 20227, 312055, 3702, 308, 1863519771] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1307 : certOK3 1237 [1307, 2921, 20227, 312055, 3702, 308, 1863519771] = true := ok1237_1307C.down
private def ok1237_1319C : PLift (certOK3 1237 [1319, 2901, 20043, 303628, 3714, 309, 1880603175] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1319 : certOK3 1237 [1319, 2901, 20043, 303628, 3714, 309, 1880603175] = true := ok1237_1319C.down
private def ok1237_1321C : PLift (certOK3 1237 [1321, 2898, 20013, 302253, 3711, 309, 1883450409] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1321 : certOK3 1237 [1321, 2898, 20013, 302253, 3711, 309, 1883450409] = true := ok1237_1321C.down
private def ok1237_1327C : PLift (certOK3 1237 [1327, 2889, 19922, 298178, 1158, 96, 1891992111] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1327 : certOK3 1237 [1327, 2889, 19922, 298178, 1158, 96, 1891992111] = true := ok1237_1327C.down
private def ok1237_1361C : PLift (certOK3 1237 [1361, 2837, 19425, 276416, 1158, 96, 1940395089] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1361 : certOK3 1237 [1361, 2837, 19425, 276416, 1158, 96, 1940395089] = true := ok1237_1361C.down
private def ok1237_1367C : PLift (certOK3 1237 [1367, 2829, 19340, 272797, 1158, 96, 1948936791] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1367 : certOK3 1237 [1367, 2829, 19340, 272797, 1158, 96, 1948936791] = true := ok1237_1367C.down
private def ok1237_1373C : PLift (certOK3 1237 [1373, 2820, 19255, 269241, 1158, 96, 1957478493] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1373 : certOK3 1237 [1373, 2820, 19255, 269241, 1158, 96, 1957478493] = true := ok1237_1373C.down
private def ok1237_1381C : PLift (certOK3 1237 [1381, 2809, 19144, 264596, 1158, 96, 1968867429] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1381 : certOK3 1237 [1381, 2809, 19144, 264596, 1158, 96, 1968867429] = true := ok1237_1381C.down
private def ok1237_1399C : PLift (certOK3 1237 [1399, 2785, 18898, 254528, 1158, 96, 1994492535] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1399 : certOK3 1237 [1399, 2785, 18898, 254528, 1158, 96, 1994492535] = true := ok1237_1399C.down
private def ok1237_1409C : PLift (certOK3 1237 [1409, 2771, 18764, 249155, 1158, 96, 2008728705] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1409 : certOK3 1237 [1409, 2771, 18764, 249155, 1158, 96, 2008728705] = true := ok1237_1409C.down
private def ok1237_1423C : PLift (certOK3 1237 [1423, 2754, 18579, 241883, 1158, 96, 2028659343] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1423 : certOK3 1237 [1423, 2754, 18579, 241883, 1158, 96, 2028659343] = true := ok1237_1423C.down
private def ok1237_1427C : PLift (certOK3 1237 [1427, 2749, 18527, 239858, 1158, 96, 2034353811] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1427 : certOK3 1237 [1427, 2749, 18527, 239858, 1158, 96, 2034353811] = true := ok1237_1427C.down
private def ok1237_1429C : PLift (certOK3 1237 [1429, 2746, 18501, 238853, 1158, 96, 2037201045] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1429 : certOK3 1237 [1429, 2746, 18501, 238853, 1158, 96, 2037201045] = true := ok1237_1429C.down
private def ok1237_1433C : PLift (certOK3 1237 [1433, 2741, 18450, 236861, 1158, 96, 2042895513] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1433 : certOK3 1237 [1433, 2741, 18450, 236861, 1158, 96, 2042895513] = true := ok1237_1433C.down
private def ok1237_1439C : PLift (certOK3 1237 [1439, 2734, 18373, 233915, 1158, 96, 2051437215] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1439 : certOK3 1237 [1439, 2734, 18373, 233915, 1158, 96, 2051437215] = true := ok1237_1439C.down
private def ok1237_1447C : PLift (certOK3 1237 [1447, 2724, 18271, 230062, 1158, 96, 2062826151] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1447 : certOK3 1237 [1447, 2724, 18271, 230062, 1158, 96, 2062826151] = true := ok1237_1447C.down
private def ok1237_1451C : PLift (certOK3 1237 [1451, 2720, 18221, 228167, 1158, 96, 2068520619] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1451 : certOK3 1237 [1451, 2720, 18221, 228167, 1158, 96, 2068520619] = true := ok1237_1451C.down
private def ok1237_1453C : PLift (certOK3 1237 [1453, 2717, 18196, 227228, 1158, 96, 2071367853] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1453 : certOK3 1237 [1453, 2717, 18196, 227228, 1158, 96, 2071367853] = true := ok1237_1453C.down
private def ok1237_1459C : PLift (certOK3 1237 [1459, 2710, 18121, 224440, 1158, 96, 2079909555] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1459 : certOK3 1237 [1459, 2710, 18121, 224440, 1158, 96, 2079909555] = true := ok1237_1459C.down
private def ok1237_1471C : PLift (certOK3 1237 [1471, 2697, 17973, 218999, 1158, 96, 2096992959] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1471 : certOK3 1237 [1471, 2697, 17973, 218999, 1158, 96, 2096992959] = true := ok1237_1471C.down
private def ok1237_1481C : PLift (certOK3 1237 [1481, 2686, 17852, 214598, 1158, 96, 2111229129] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1481 : certOK3 1237 [1481, 2686, 17852, 214598, 1158, 96, 2111229129] = true := ok1237_1481C.down
private def ok1237_1483C : PLift (certOK3 1237 [1483, 2684, 17828, 213733, 1158, 96, 2114076363] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1483 : certOK3 1237 [1483, 2684, 17828, 213733, 1158, 96, 2114076363] = true := ok1237_1483C.down
private def ok1237_1487C : PLift (certOK3 1237 [1487, 2679, 17780, 212015, 1158, 96, 2119770831] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1487 : certOK3 1237 [1487, 2679, 17780, 212015, 1158, 96, 2119770831] = true := ok1237_1487C.down
private def ok1237_1489C : PLift (certOK3 1237 [1489, 2677, 17756, 211163, 1158, 96, 2122618065] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1489 : certOK3 1237 [1489, 2677, 17756, 211163, 1158, 96, 2122618065] = true := ok1237_1489C.down
private def ok1237_1493C : PLift (certOK3 1237 [1493, 2673, 17709, 209472, 1158, 96, 2128312533] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1493 : certOK3 1237 [1493, 2673, 17709, 209472, 1158, 96, 2128312533] = true := ok1237_1493C.down
private def ok1237_1499C : PLift (certOK3 1237 [1499, 2666, 17638, 206970, 1158, 96, 2136854235] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1499 : certOK3 1237 [1499, 2666, 17638, 206970, 1158, 96, 2136854235] = true := ok1237_1499C.down
private def ok1237_1511C : PLift (certOK3 1237 [1511, 2654, 17498, 202085, 1158, 96, 2153937639] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1511 : certOK3 1237 [1511, 2654, 17498, 202085, 1158, 96, 2153937639] = true := ok1237_1511C.down
private def ok1237_1523C : PLift (certOK3 1237 [1523, 2642, 17360, 197352, 1158, 96, 2171021043] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1523 : certOK3 1237 [1523, 2642, 17360, 197352, 1158, 96, 2171021043] = true := ok1237_1523C.down
private def ok1237_1531C : PLift (certOK3 1237 [1531, 2634, 17269, 194278, 1158, 96, 2182409979] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1531 : certOK3 1237 [1531, 2634, 17269, 194278, 1158, 96, 2182409979] = true := ok1237_1531C.down
private def ok1237_1543C : PLift (certOK3 1237 [1543, 2622, 17135, 189786, 1158, 96, 2199493383] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1543 : certOK3 1237 [1543, 2622, 17135, 189786, 1158, 96, 2199493383] = true := ok1237_1543C.down
private def ok1237_1549C : PLift (certOK3 1237 [1549, 2616, 17069, 187592, 1158, 96, 2208035085] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1549 : certOK3 1237 [1549, 2616, 17069, 187592, 1158, 96, 2208035085] = true := ok1237_1549C.down
private def ok1237_1553C : PLift (certOK3 1237 [1553, 2612, 17025, 186148, 1158, 96, 2213729553] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1553 : certOK3 1237 [1553, 2612, 17025, 186148, 1158, 96, 2213729553] = true := ok1237_1553C.down
private def ok1237_1559C : PLift (certOK3 1237 [1559, 2607, 16959, 184010, 1158, 96, 2222271255] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1559 : certOK3 1237 [1559, 2607, 16959, 184010, 1158, 96, 2222271255] = true := ok1237_1559C.down
private def ok1237_1567C : PLift (certOK3 1237 [1567, 2599, 16873, 181210, 1158, 96, 2233660191] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1567 : certOK3 1237 [1567, 2599, 16873, 181210, 1158, 96, 2233660191] = true := ok1237_1567C.down
private def ok1237_1571C : PLift (certOK3 1237 [1571, 2596, 16830, 179831, 1158, 96, 2239354659] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1571 : certOK3 1237 [1571, 2596, 16830, 179831, 1158, 96, 2239354659] = true := ok1237_1571C.down
private def ok1237_1579C : PLift (certOK3 1237 [1579, 2588, 16745, 177115, 1158, 96, 2250743595] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1579 : certOK3 1237 [1579, 2588, 16745, 177115, 1158, 96, 2250743595] = true := ok1237_1579C.down
private def ok1237_1583C : PLift (certOK3 1237 [1583, 2585, 16703, 175777, 1158, 96, 2256438063] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1583 : certOK3 1237 [1583, 2585, 16703, 175777, 1158, 96, 2256438063] = true := ok1237_1583C.down
private def ok1237_1597C : PLift (certOK3 1237 [1597, 2573, 16556, 171200, 1158, 96, 2276368701] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1597 : certOK3 1237 [1597, 2573, 16556, 171200, 1158, 96, 2276368701] = true := ok1237_1597C.down
private def ok1237_1601C : PLift (certOK3 1237 [1601, 2569, 16515, 169922, 1158, 96, 2282063169] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1601 : certOK3 1237 [1601, 2569, 16515, 169922, 1158, 96, 2282063169] = true := ok1237_1601C.down
private def ok1237_1607C : PLift (certOK3 1237 [1607, 2564, 16453, 168028, 1158, 96, 2290604871] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1607 : certOK3 1237 [1607, 2564, 16453, 168028, 1158, 96, 2290604871] = true := ok1237_1607C.down
private def ok1237_1609C : PLift (certOK3 1237 [1609, 2562, 16433, 167403, 1158, 96, 2293452105] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1609 : certOK3 1237 [1609, 2562, 16433, 167403, 1158, 96, 2293452105] = true := ok1237_1609C.down
private def ok1237_1613C : PLift (certOK3 1237 [1613, 2559, 16392, 166162, 1158, 96, 2299146573] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1613 : certOK3 1237 [1613, 2559, 16392, 166162, 1158, 96, 2299146573] = true := ok1237_1613C.down
private def ok1237_1619C : PLift (certOK3 1237 [1619, 2554, 16331, 164324, 1158, 96, 2307688275] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1619 : certOK3 1237 [1619, 2554, 16331, 164324, 1158, 96, 2307688275] = true := ok1237_1619C.down
private def ok1237_1621C : PLift (certOK3 1237 [1621, 2552, 16311, 163717, 1158, 96, 2310535509] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1621 : certOK3 1237 [1621, 2552, 16311, 163717, 1158, 96, 2310535509] = true := ok1237_1621C.down
private def ok1237_1627C : PLift (certOK3 1237 [1627, 2547, 16251, 161915, 1158, 96, 2319077211] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1627 : certOK3 1237 [1627, 2547, 16251, 161915, 1158, 96, 2319077211] = true := ok1237_1627C.down
private def ok1237_1637C : PLift (certOK3 1237 [1637, 2539, 16152, 158969, 1158, 96, 2333313381] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1637 : certOK3 1237 [1637, 2539, 16152, 158969, 1158, 96, 2333313381] = true := ok1237_1637C.down
private def ok1237_1657C : PLift (certOK3 1237 [1657, 2523, 15957, 153289, 1158, 96, 2361785721] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1657 : certOK3 1237 [1657, 2523, 15957, 153289, 1158, 96, 2361785721] = true := ok1237_1657C.down
private def ok1237_1663C : PLift (certOK3 1237 [1663, 2519, 15900, 151638, 1158, 96, 2370327423] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1663 : certOK3 1237 [1663, 2519, 15900, 151638, 1158, 96, 2370327423] = true := ok1237_1663C.down
private def ok1237_1667C : PLift (certOK3 1237 [1667, 2516, 15861, 150550, 1158, 96, 2376021891] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1667 : certOK3 1237 [1667, 2516, 15861, 150550, 1158, 96, 2376021891] = true := ok1237_1667C.down
private def ok1237_1669C : PLift (certOK3 1237 [1669, 2514, 15842, 150010, 1158, 96, 2378869125] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1669 : certOK3 1237 [1669, 2514, 15842, 150010, 1158, 96, 2378869125] = true := ok1237_1669C.down
private def ok1237_1693C : PLift (certOK3 1237 [1693, 2496, 15618, 143728, 1158, 96, 2413035933] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1693 : certOK3 1237 [1693, 2496, 15618, 143728, 1158, 96, 2413035933] = true := ok1237_1693C.down
private def ok1237_1697C : PLift (certOK3 1237 [1697, 2494, 15581, 142715, 1158, 96, 2418730401] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1697 : certOK3 1237 [1697, 2494, 15581, 142715, 1158, 96, 2418730401] = true := ok1237_1697C.down
private def ok1237_1699C : PLift (certOK3 1237 [1699, 2492, 15563, 142212, 1158, 96, 2421577635] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1699 : certOK3 1237 [1699, 2492, 15563, 142212, 1158, 96, 2421577635] = true := ok1237_1699C.down
private def ok1237_1709C : PLift (certOK3 1237 [1709, 2485, 15472, 139733, 1158, 96, 2435813805] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1709 : certOK3 1237 [1709, 2485, 15472, 139733, 1158, 96, 2435813805] = true := ok1237_1709C.down
private def ok1237_1721C : PLift (certOK3 1237 [1721, 2477, 15364, 136834, 1158, 96, 2452897209] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1721 : certOK3 1237 [1721, 2477, 15364, 136834, 1158, 96, 2452897209] = true := ok1237_1721C.down
private def ok1237_1723C : PLift (certOK3 1237 [1723, 2475, 15346, 136359, 1158, 96, 2455744443] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1723 : certOK3 1237 [1723, 2475, 15346, 136359, 1158, 96, 2455744443] = true := ok1237_1723C.down
private def ok1237_1733C : PLift (certOK3 1237 [1733, 2468, 15258, 134015, 1158, 96, 2469980613] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1733 : certOK3 1237 [1733, 2468, 15258, 134015, 1158, 96, 2469980613] = true := ok1237_1733C.down
private def ok1237_1741C : PLift (certOK3 1237 [1741, 2463, 15188, 132178, 1158, 96, 2481369549] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1741 : certOK3 1237 [1741, 2463, 15188, 132178, 1158, 96, 2481369549] = true := ok1237_1741C.down
private def ok1237_1747C : PLift (certOK3 1237 [1747, 2459, 15136, 130822, 1158, 96, 2489911251] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1747 : certOK3 1237 [1747, 2459, 15136, 130822, 1158, 96, 2489911251] = true := ok1237_1747C.down
private def ok1237_1753C : PLift (certOK3 1237 [1753, 2455, 15084, 129485, 1158, 96, 2498452953] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1753 : certOK3 1237 [1753, 2455, 15084, 129485, 1158, 96, 2498452953] = true := ok1237_1753C.down
private def ok1237_1759C : PLift (certOK3 1237 [1759, 2451, 15032, 128166, 1158, 96, 2506994655] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1759 : certOK3 1237 [1759, 2451, 15032, 128166, 1158, 96, 2506994655] = true := ok1237_1759C.down
private def ok1237_1777C : PLift (certOK3 1237 [1777, 2440, 14880, 124315, 1158, 96, 2532619761] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1777 : certOK3 1237 [1777, 2440, 14880, 124315, 1158, 96, 2532619761] = true := ok1237_1777C.down
private def ok1237_1783C : PLift (certOK3 1237 [1783, 2436, 14830, 123065, 1158, 96, 2541161463] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1783 : certOK3 1237 [1783, 2436, 14830, 123065, 1158, 96, 2541161463] = true := ok1237_1783C.down
private def ok1237_1787C : PLift (certOK3 1237 [1787, 2433, 14797, 122242, 1158, 96, 2546855931] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1787 : certOK3 1237 [1787, 2433, 14797, 122242, 1158, 96, 2546855931] = true := ok1237_1787C.down
private def ok1237_1789C : PLift (certOK3 1237 [1789, 2432, 14780, 121833, 1158, 96, 2549703165] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1789 : certOK3 1237 [1789, 2432, 14780, 121833, 1158, 96, 2549703165] = true := ok1237_1789C.down
private def ok1237_1801C : PLift (certOK3 1237 [1801, 2425, 14682, 119416, 1158, 96, 2566786569] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1801 : certOK3 1237 [1801, 2425, 14682, 119416, 1158, 96, 2566786569] = true := ok1237_1801C.down
private def ok1237_1811C : PLift (certOK3 1237 [1811, 2419, 14601, 117451, 1158, 96, 2581022739] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1811 : certOK3 1237 [1811, 2419, 14601, 117451, 1158, 96, 2581022739] = true := ok1237_1811C.down
private def ok1237_1823C : PLift (certOK3 1237 [1823, 2412, 14505, 115150, 1158, 96, 2598106143] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1823 : certOK3 1237 [1823, 2412, 14505, 115150, 1158, 96, 2598106143] = true := ok1237_1823C.down
private def ok1237_1831C : PLift (certOK3 1237 [1831, 2407, 14442, 113648, 1158, 96, 2609495079] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1831 : certOK3 1237 [1831, 2407, 14442, 113648, 1158, 96, 2609495079] = true := ok1237_1831C.down
private def ok1237_1847C : PLift (certOK3 1237 [1847, 2398, 14317, 110724, 1158, 96, 2632272951] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1847 : certOK3 1237 [1847, 2398, 14317, 110724, 1158, 96, 2632272951] = true := ok1237_1847C.down
private def ok1237_1861C : PLift (certOK3 1237 [1861, 2390, 14209, 108246, 1158, 96, 2652203589] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1861 : certOK3 1237 [1861, 2390, 14209, 108246, 1158, 96, 2652203589] = true := ok1237_1861C.down
private def ok1237_1867C : PLift (certOK3 1237 [1867, 2387, 14163, 107207, 1158, 96, 2660745291] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1867 : certOK3 1237 [1867, 2387, 14163, 107207, 1158, 96, 2660745291] = true := ok1237_1867C.down
private def ok1237_1871C : PLift (certOK3 1237 [1871, 2385, 14133, 106522, 1158, 96, 2666439759] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1871 : certOK3 1237 [1871, 2385, 14133, 106522, 1158, 96, 2666439759] = true := ok1237_1871C.down
private def ok1237_1873C : PLift (certOK3 1237 [1873, 2384, 14118, 106181, 1158, 96, 2669286993] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1873 : certOK3 1237 [1873, 2384, 14118, 106181, 1158, 96, 2669286993] = true := ok1237_1873C.down
private def ok1237_1877C : PLift (certOK3 1237 [1877, 2382, 14088, 105504, 1158, 96, 2674981461] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1877 : certOK3 1237 [1877, 2382, 14088, 105504, 1158, 96, 2674981461] = true := ok1237_1877C.down
private def ok1237_1879C : PLift (certOK3 1237 [1879, 2381, 14073, 105168, 1158, 96, 2677828695] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1879 : certOK3 1237 [1879, 2381, 14073, 105168, 1158, 96, 2677828695] = true := ok1237_1879C.down
private def ok1237_1889C : PLift (certOK3 1237 [1889, 2375, 13998, 103509, 1158, 96, 2692064865] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1889 : certOK3 1237 [1889, 2375, 13998, 103509, 1158, 96, 2692064865] = true := ok1237_1889C.down
private def ok1237_1901C : PLift (certOK3 1237 [1901, 2369, 13910, 101563, 1158, 96, 2709148269] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1901 : certOK3 1237 [1901, 2369, 13910, 101563, 1158, 96, 2709148269] = true := ok1237_1901C.down
private def ok1237_1907C : PLift (certOK3 1237 [1907, 2366, 13866, 100608, 1158, 96, 2717689971] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1907 : certOK3 1237 [1907, 2366, 13866, 100608, 1158, 96, 2717689971] = true := ok1237_1907C.down
private def ok1237_1913C : PLift (certOK3 1237 [1913, 2363, 13823, 99665, 1158, 96, 2726231673] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1913 : certOK3 1237 [1913, 2363, 13823, 99665, 1158, 96, 2726231673] = true := ok1237_1913C.down
private def ok1237_1931C : PLift (certOK3 1237 [1931, 2354, 13694, 96907, 1158, 96, 2751856779] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1931 : certOK3 1237 [1931, 2354, 13694, 96907, 1158, 96, 2751856779] = true := ok1237_1931C.down
private def ok1237_1933C : PLift (certOK3 1237 [1933, 2353, 13680, 96607, 1158, 96, 2754704013] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1933 : certOK3 1237 [1933, 2353, 13680, 96607, 1158, 96, 2754704013] = true := ok1237_1933C.down
private def ok1237_1949C : PLift (certOK3 1237 [1949, 2345, 13568, 94250, 1158, 96, 2777481885] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1949 : certOK3 1237 [1949, 2345, 13568, 94250, 1158, 96, 2777481885] = true := ok1237_1949C.down
private def ok1237_1951C : PLift (certOK3 1237 [1951, 2344, 13554, 93960, 1158, 96, 2780329119] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1951 : certOK3 1237 [1951, 2344, 13554, 93960, 1158, 96, 2780329119] = true := ok1237_1951C.down
private def ok1237_1973C : PLift (certOK3 1237 [1973, 2333, 13403, 90855, 1158, 96, 2811648693] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1973 : certOK3 1237 [1973, 2333, 13403, 90855, 1158, 96, 2811648693] = true := ok1237_1973C.down
private def ok1237_1979C : PLift (certOK3 1237 [1979, 2331, 13362, 90032, 1158, 96, 2820190395] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1979 : certOK3 1237 [1979, 2331, 13362, 90032, 1158, 96, 2820190395] = true := ok1237_1979C.down
private def ok1237_1987C : PLift (certOK3 1237 [1987, 2327, 13308, 88950, 1158, 96, 2831579331] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1987 : certOK3 1237 [1987, 2327, 13308, 88950, 1158, 96, 2831579331] = true := ok1237_1987C.down
private def ok1237_1993C : PLift (certOK3 1237 [1993, 2324, 13268, 88150, 1158, 96, 2840121033] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1993 : certOK3 1237 [1993, 2324, 13268, 88150, 1158, 96, 2840121033] = true := ok1237_1993C.down
private def ok1237_1997C : PLift (certOK3 1237 [1997, 2322, 13242, 87622, 1158, 96, 2845815501] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1997 : certOK3 1237 [1997, 2322, 13242, 87622, 1158, 96, 2845815501] = true := ok1237_1997C.down
private def ok1237_1999C : PLift (certOK3 1237 [1999, 2322, 13229, 87359, 1158, 96, 2848662735] = true) := ⟨by decide +kernel⟩
private lemma ok1237_1999 : certOK3 1237 [1999, 2322, 13229, 87359, 1158, 96, 2848662735] = true := ok1237_1999C.down
private def ok1237_2003C : PLift (certOK3 1237 [2003, 2320, 13202, 86838, 1158, 96, 2854357203] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2003 : certOK3 1237 [2003, 2320, 13202, 86838, 1158, 96, 2854357203] = true := ok1237_2003C.down
private def ok1237_2011C : PLift (certOK3 1237 [2011, 2316, 13150, 85806, 1158, 96, 2865746139] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2011 : certOK3 1237 [2011, 2316, 13150, 85806, 1158, 96, 2865746139] = true := ok1237_2011C.down
private def ok1237_2017C : PLift (certOK3 1237 [2017, 2314, 13111, 85044, 1158, 96, 2874287841] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2017 : certOK3 1237 [2017, 2314, 13111, 85044, 1158, 96, 2874287841] = true := ok1237_2017C.down
private def ok1237_2027C : PLift (certOK3 1237 [2027, 2309, 13046, 83793, 1158, 96, 2888524011] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2027 : certOK3 1237 [2027, 2309, 13046, 83793, 1158, 96, 2888524011] = true := ok1237_2027C.down
private def ok1237_2029C : PLift (certOK3 1237 [2029, 2308, 13033, 83545, 1158, 96, 2891371245] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2029 : certOK3 1237 [2029, 2308, 13033, 83545, 1158, 96, 2891371245] = true := ok1237_2029C.down
private def ok1237_2039C : PLift (certOK3 1237 [2039, 2304, 12969, 82323, 1158, 96, 2905607415] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2039 : certOK3 1237 [2039, 2304, 12969, 82323, 1158, 96, 2905607415] = true := ok1237_2039C.down
private def ok1237_2053C : PLift (certOK3 1237 [2053, 2298, 12881, 80652, 1158, 96, 2925538053] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2053 : certOK3 1237 [2053, 2298, 12881, 80652, 1158, 96, 2925538053] = true := ok1237_2053C.down
private def ok1237_2063C : PLift (certOK3 1237 [2063, 2294, 12818, 79486, 1158, 96, 2939774223] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2063 : certOK3 1237 [2063, 2294, 12818, 79486, 1158, 96, 2939774223] = true := ok1237_2063C.down
private def ok1237_2069C : PLift (certOK3 1237 [2069, 2292, 12781, 78797, 1158, 96, 2948315925] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2069 : certOK3 1237 [2069, 2292, 12781, 78797, 1158, 96, 2948315925] = true := ok1237_2069C.down
private def ok1237_2081C : PLift (certOK3 1237 [2081, 2287, 12708, 77443, 1158, 96, 2965399329] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2081 : certOK3 1237 [2081, 2287, 12708, 77443, 1158, 96, 2965399329] = true := ok1237_2081C.down
private def ok1237_2083C : PLift (certOK3 1237 [2083, 2286, 12695, 77221, 1158, 96, 2968246563] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2083 : certOK3 1237 [2083, 2286, 12695, 77221, 1158, 96, 2968246563] = true := ok1237_2083C.down
private def ok1237_2087C : PLift (certOK3 1237 [2087, 2284, 12671, 76778, 1158, 96, 2973941031] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2087 : certOK3 1237 [2087, 2284, 12671, 76778, 1158, 96, 2973941031] = true := ok1237_2087C.down
private def ok1237_2089C : PLift (certOK3 1237 [2089, 2283, 12659, 76558, 1158, 96, 2976788265] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2089 : certOK3 1237 [2089, 2283, 12659, 76558, 1158, 96, 2976788265] = true := ok1237_2089C.down
private def ok1237_2099C : PLift (certOK3 1237 [2099, 2279, 12599, 75470, 1158, 96, 2991024435] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2099 : certOK3 1237 [2099, 2279, 12599, 75470, 1158, 96, 2991024435] = true := ok1237_2099C.down
private def ok1237_2111C : PLift (certOK3 1237 [2111, 2275, 12527, 74191, 1158, 96, 3008107839] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2111 : certOK3 1237 [2111, 2275, 12527, 74191, 1158, 96, 3008107839] = true := ok1237_2111C.down
private def ok1237_2113C : PLift (certOK3 1237 [2113, 2274, 12515, 73981, 1158, 96, 3010955073] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2113 : certOK3 1237 [2113, 2274, 12515, 73981, 1158, 96, 3010955073] = true := ok1237_2113C.down
private def ok1237_2129C : PLift (certOK3 1237 [2129, 2268, 12421, 72327, 1158, 96, 3033732945] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2129 : certOK3 1237 [2129, 2268, 12421, 72327, 1158, 96, 3033732945] = true := ok1237_2129C.down
private def ok1237_2131C : PLift (certOK3 1237 [2131, 2267, 12410, 72124, 1158, 96, 3036580179] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2131 : certOK3 1237 [2131, 2267, 12410, 72124, 1158, 96, 3036580179] = true := ok1237_2131C.down
private def ok1237_2137C : PLift (certOK3 1237 [2137, 2265, 12375, 71519, 1158, 96, 3045121881] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2137 : certOK3 1237 [2137, 2265, 12375, 71519, 1158, 96, 3045121881] = true := ok1237_2137C.down
private def ok1237_2141C : PLift (certOK3 1237 [2141, 2263, 12352, 71119, 1158, 96, 3050816349] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2141 : certOK3 1237 [2141, 2263, 12352, 71119, 1158, 96, 3050816349] = true := ok1237_2141C.down
private def ok1237_2143C : PLift (certOK3 1237 [2143, 2263, 12340, 70920, 1158, 96, 3053663583] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2143 : certOK3 1237 [2143, 2263, 12340, 70920, 1158, 96, 3053663583] = true := ok1237_2143C.down
private def ok1237_2153C : PLift (certOK3 1237 [2153, 2259, 12283, 69937, 1158, 96, 3067899753] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2153 : certOK3 1237 [2153, 2259, 12283, 69937, 1158, 96, 3067899753] = true := ok1237_2153C.down
private def ok1237_2161C : PLift (certOK3 1237 [2161, 2256, 12237, 69164, 1158, 96, 3079288689] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2161 : certOK3 1237 [2161, 2256, 12237, 69164, 1158, 96, 3079288689] = true := ok1237_2161C.down
private def ok1237_2179C : PLift (certOK3 1237 [2179, 2250, 12136, 67466, 1158, 96, 3104913795] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2179 : certOK3 1237 [2179, 2250, 12136, 67466, 1158, 96, 3104913795] = true := ok1237_2179C.down
private def ok1237_2203C : PLift (certOK3 1237 [2203, 2241, 12004, 65287, 1158, 96, 3139080603] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2203 : certOK3 1237 [2203, 2241, 12004, 65287, 1158, 96, 3139080603] = true := ok1237_2203C.down
private def ok1237_2207C : PLift (certOK3 1237 [2207, 2240, 11982, 64933, 1158, 96, 3144775071] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2207 : certOK3 1237 [2207, 2240, 11982, 64933, 1158, 96, 3144775071] = true := ok1237_2207C.down
private def ok1237_2213C : PLift (certOK3 1237 [2213, 2238, 11950, 64407, 1158, 96, 3153316773] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2213 : certOK3 1237 [2213, 2238, 11950, 64407, 1158, 96, 3153316773] = true := ok1237_2213C.down
private def ok1237_2221C : PLift (certOK3 1237 [2221, 2235, 11907, 63714, 1158, 96, 3164705709] = true) := ⟨by decide +kernel⟩
private lemma ok1237_2221 : certOK3 1237 [2221, 2235, 11907, 63714, 1158, 96, 3164705709] = true := ok1237_2221C.down

private def window1237C : PLift (windowOK4 1237 1239 2230 [1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221] = true) := ⟨by decide +kernel⟩

private lemma chain1237 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1237,1,false)] (1237 + 2) 4 (10^21) := by
  refine linkG4 window1237C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1237_1249, boxG3 ok1237_1259, boxG3 ok1237_1277, boxG3 ok1237_1279, boxG3 ok1237_1283, boxG3 ok1237_1289, boxG3E ok1237_1291 eq1237_1291, boxG3 ok1237_1297, boxG3 ok1237_1301, boxG3 ok1237_1303, boxG3 ok1237_1307, boxG3 ok1237_1319, boxG3 ok1237_1321, boxG3 ok1237_1327, boxG3 ok1237_1361, boxG3 ok1237_1367, boxG3 ok1237_1373, boxG3 ok1237_1381, boxG3 ok1237_1399, boxG3 ok1237_1409, boxG3 ok1237_1423, boxG3 ok1237_1427, boxG3 ok1237_1429, boxG3 ok1237_1433, boxG3 ok1237_1439, boxG3 ok1237_1447, boxG3 ok1237_1451, boxG3 ok1237_1453, boxG3 ok1237_1459, boxG3 ok1237_1471, boxG3 ok1237_1481, boxG3 ok1237_1483, boxG3 ok1237_1487, boxG3 ok1237_1489, boxG3 ok1237_1493, boxG3 ok1237_1499, boxG3 ok1237_1511, boxG3 ok1237_1523, boxG3 ok1237_1531, boxG3 ok1237_1543, boxG3 ok1237_1549, boxG3 ok1237_1553, boxG3 ok1237_1559, boxG3 ok1237_1567, boxG3 ok1237_1571, boxG3 ok1237_1579, boxG3 ok1237_1583, boxG3 ok1237_1597, boxG3 ok1237_1601, boxG3 ok1237_1607, boxG3 ok1237_1609, boxG3 ok1237_1613, boxG3 ok1237_1619, boxG3 ok1237_1621, boxG3 ok1237_1627, boxG3 ok1237_1637, boxG3 ok1237_1657, boxG3 ok1237_1663, boxG3 ok1237_1667, boxG3 ok1237_1669, boxG3 ok1237_1693, boxG3 ok1237_1697, boxG3 ok1237_1699, boxG3 ok1237_1709, boxG3 ok1237_1721, boxG3 ok1237_1723, boxG3 ok1237_1733, boxG3 ok1237_1741, boxG3 ok1237_1747, boxG3 ok1237_1753, boxG3 ok1237_1759, boxG3 ok1237_1777, boxG3 ok1237_1783, boxG3 ok1237_1787, boxG3 ok1237_1789, boxG3 ok1237_1801, boxG3 ok1237_1811, boxG3 ok1237_1823, boxG3 ok1237_1831, boxG3 ok1237_1847, boxG3 ok1237_1861, boxG3 ok1237_1867, boxG3 ok1237_1871, boxG3 ok1237_1873, boxG3 ok1237_1877, boxG3 ok1237_1879, boxG3 ok1237_1889, boxG3 ok1237_1901, boxG3 ok1237_1907, boxG3 ok1237_1913, boxG3 ok1237_1931, boxG3 ok1237_1933, boxG3 ok1237_1949, boxG3 ok1237_1951, boxG3 ok1237_1973, boxG3 ok1237_1979, boxG3 ok1237_1987, boxG3 ok1237_1993, boxG3 ok1237_1997, boxG3 ok1237_1999, boxG3 ok1237_2003, boxG3 ok1237_2011, boxG3 ok1237_2017, boxG3 ok1237_2027, boxG3 ok1237_2029, boxG3 ok1237_2039, boxG3 ok1237_2053, boxG3 ok1237_2063, boxG3 ok1237_2069, boxG3 ok1237_2081, boxG3 ok1237_2083, boxG3 ok1237_2087, boxG3 ok1237_2089, boxG3 ok1237_2099, boxG3 ok1237_2111, boxG3 ok1237_2113, boxG3 ok1237_2129, boxG3 ok1237_2131, boxG3 ok1237_2137, boxG3 ok1237_2141, boxG3 ok1237_2143, boxG3 ok1237_2153, boxG3 ok1237_2161, boxG3 ok1237_2179, boxG3 ok1237_2203, boxG3 ok1237_2207, boxG3 ok1237_2213, boxG3 ok1237_2221]


private def band_okC : PLift (bandOK 1231 1249 [1231, 1237] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1231, 1237], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [chain1231, chain1237]

end Erdos470Band1231

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := Erdos470Band1231.bandG5 Erdos470Band1231.band_okC.down Erdos470Band1231.chains
