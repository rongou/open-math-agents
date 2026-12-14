import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4:
-- hypothesis H4 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1279, 1307).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1279 ≤ A < 1307 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1279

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

private def ok1279_1283C : PLift (certOK3 1279 [1283, 2887, 20264, 319036, 3720, 310, 1891364745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1283 : certOK3 1279 [1283, 2887, 20264, 319036, 3720, 310, 1891364745] = true := ok1279_1283C.down
private def ok1279_1289C : PLift (certOK3 1279 [1289, 2877, 20169, 314609, 3726, 310, 1900195995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1289 : certOK3 1279 [1289, 2877, 20169, 314609, 3726, 310, 1900195995] = true := ok1279_1289C.down
private def ok1279_1291C : PLift (certOK3 1279 [1291, 2873, 20138, 313151, 3728, 311, 1903139745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1291 : certOK3 1279 [1291, 2873, 20138, 313151, 3728, 311, 1903139745] = true := ok1279_1291C.down
private def ok1279_1297C : PLift (certOK3 1279 [1297, 2863, 20045, 308832, 3734, 311, 1911970995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1297 : certOK3 1279 [1297, 2863, 20045, 308832, 3734, 311, 1911970995] = true := ok1279_1297C.down
private def ok1279_1301C : PLift (certOK3 1279 [1301, 2857, 19984, 305996, 3738, 311, 1917858495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1301 : certOK3 1279 [1301, 2857, 19984, 305996, 3738, 311, 1917858495] = true := ok1279_1301C.down
private def ok1279_1303C : PLift (certOK3 1279 [1303, 2854, 19953, 304591, 3740, 312, 1920802245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1303 : certOK3 1279 [1303, 2854, 19953, 304591, 3740, 312, 1920802245] = true := ok1279_1303C.down
private def ok1279_1307C : PLift (certOK3 1279 [1307, 2847, 19892, 301808, 3744, 312, 1926689745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1307 : certOK3 1279 [1307, 2847, 19892, 301808, 3744, 312, 1926689745] = true := ok1279_1307C.down
private def ok1279_1319C : PLift (certOK3 1279 [1319, 2829, 19711, 293657, 3756, 313, 1944352245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1319 : certOK3 1279 [1319, 2829, 19711, 293657, 3756, 313, 1944352245] = true := ok1279_1319C.down
private def eq1279_1321_0C : PLift ([2593].all (fun x =>
    eqXPQ (2304 * (1279 + 1) * (1321 + 1) * (x + 1)) (2 * (1155 * 1279 * 1321) * x) 19681 3750 x) = true) := ⟨by decide +kernel⟩
private lemma eq1279_1321 : ∀ xs ∈ [[2593]], xs.all (fun x =>
    eqXPQ (2304 * (1279 + 1) * (1321 + 1) * (x + 1)) (2 * (1155 * 1279 * 1321) * x) 19681 3750 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1279_1321_0C.down]
private def ok1279_1321C : PLift (certOK3E 1279 3750 [[2593]] [1321, 2826, 19681, 292328, 3758, 313, 1947295995, 3750] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1321 : certOK3E 1279 3750 [[2593]] [1321, 2826, 19681, 292328, 3758, 313, 1947295995, 3750] = true := ok1279_1321C.down
private def ok1279_1327C : PLift (certOK3 1279 [1327, 2817, 19592, 288386, 3764, 314, 1956127245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1327 : certOK3 1279 [1327, 2817, 19592, 288386, 3764, 314, 1956127245] = true := ok1279_1327C.down
private def ok1279_1361C : PLift (certOK3 1279 [1361, 2768, 19103, 267339, 3798, 316, 2006170995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1361 : certOK3 1279 [1361, 2768, 19103, 267339, 3798, 316, 2006170995] = true := ok1279_1361C.down
private def ok1279_1367C : PLift (certOK3 1279 [1367, 2759, 19020, 263839, 3804, 317, 2015002245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1367 : certOK3 1279 [1367, 2759, 19020, 263839, 3804, 317, 2015002245] = true := ok1279_1367C.down
private def ok1279_1373C : PLift (certOK3 1279 [1373, 2751, 18936, 260400, 3810, 317, 2023833495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1373 : certOK3 1279 [1373, 2751, 18936, 260400, 3810, 317, 2023833495] = true := ok1279_1373C.down
private def eq1279_1381_0C : PLift ([2657, 2659, 2663].all (fun x =>
    eqXPQ (2304 * (1279 + 1) * (1381 + 1) * (x + 1)) (2 * (1155 * 1279 * 1381) * x) 18827 3810 x) = true) := ⟨by decide +kernel⟩
private lemma eq1279_1381 : ∀ xs ∈ [[2657, 2659, 2663]], xs.all (fun x =>
    eqXPQ (2304 * (1279 + 1) * (1381 + 1) * (x + 1)) (2 * (1155 * 1279 * 1381) * x) 18827 3810 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1279_1381_0C.down]
private def ok1279_1381C : PLift (certOK3E 1279 3810 [[2657, 2659, 2663]] [1381, 2741, 18827, 255907, 3818, 318, 2035608495, 3810] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1381 : certOK3E 1279 3810 [[2657, 2659, 2663]] [1381, 2741, 18827, 255907, 3818, 318, 2035608495, 3810] = true := ok1279_1381C.down
private def ok1279_1399C : PLift (certOK3 1279 [1399, 2717, 18585, 246170, 3836, 320, 2062102245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1399 : certOK3 1279 [1399, 2717, 18585, 246170, 3836, 320, 2062102245] = true := ok1279_1399C.down
private def ok1279_1409C : PLift (certOK3 1279 [1409, 2705, 18453, 240973, 3840, 320, 2076820995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1409 : certOK3 1279 [1409, 2705, 18453, 240973, 3840, 320, 2076820995] = true := ok1279_1409C.down
private def ok1279_1423C : PLift (certOK3 1279 [1423, 2688, 18272, 233940, 1158, 96, 2097427245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1423 : certOK3 1279 [1423, 2688, 18272, 233940, 1158, 96, 2097427245] = true := ok1279_1423C.down
private def ok1279_1427C : PLift (certOK3 1279 [1427, 2683, 18220, 231981, 1158, 96, 2103314745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1427 : certOK3 1279 [1427, 2683, 18220, 231981, 1158, 96, 2103314745] = true := ok1279_1427C.down
private def ok1279_1429C : PLift (certOK3 1279 [1429, 2681, 18195, 231010, 1158, 96, 2106258495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1429 : certOK3 1279 [1429, 2681, 18195, 231010, 1158, 96, 2106258495] = true := ok1279_1429C.down
private def ok1279_1433C : PLift (certOK3 1279 [1433, 2676, 18144, 229083, 1158, 96, 2112145995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1433 : certOK3 1279 [1433, 2676, 18144, 229083, 1158, 96, 2112145995] = true := ok1279_1433C.down
private def ok1279_1439C : PLift (certOK3 1279 [1439, 2669, 18069, 226234, 1158, 96, 2120977245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1439 : certOK3 1279 [1439, 2669, 18069, 226234, 1158, 96, 2120977245] = true := ok1279_1439C.down
private def ok1279_1447C : PLift (certOK3 1279 [1447, 2660, 17969, 222507, 1158, 96, 2132752245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1447 : certOK3 1279 [1447, 2660, 17969, 222507, 1158, 96, 2132752245] = true := ok1279_1447C.down
private def ok1279_1451C : PLift (certOK3 1279 [1451, 2656, 17919, 220675, 1158, 96, 2138639745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1451 : certOK3 1279 [1451, 2656, 17919, 220675, 1158, 96, 2138639745] = true := ok1279_1451C.down
private def ok1279_1453C : PLift (certOK3 1279 [1453, 2654, 17895, 219766, 1158, 96, 2141583495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1453 : certOK3 1279 [1453, 2654, 17895, 219766, 1158, 96, 2141583495] = true := ok1279_1453C.down
private def ok1279_1459C : PLift (certOK3 1279 [1459, 2647, 17821, 217069, 1158, 96, 2150414745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1459 : certOK3 1279 [1459, 2647, 17821, 217069, 1158, 96, 2150414745] = true := ok1279_1459C.down
private def ok1279_1471C : PLift (certOK3 1279 [1471, 2634, 17676, 211807, 1158, 96, 2168077245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1471 : certOK3 1279 [1471, 2634, 17676, 211807, 1158, 96, 2168077245] = true := ok1279_1471C.down
private def ok1279_1481C : PLift (certOK3 1279 [1481, 2623, 17557, 207551, 1158, 96, 2182795995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1481 : certOK3 1279 [1481, 2623, 17557, 207551, 1158, 96, 2182795995] = true := ok1279_1481C.down
private def ok1279_1483C : PLift (certOK3 1279 [1483, 2621, 17533, 206714, 1158, 96, 2185739745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1483 : certOK3 1279 [1483, 2621, 17533, 206714, 1158, 96, 2185739745] = true := ok1279_1483C.down
private def ok1279_1487C : PLift (certOK3 1279 [1487, 2617, 17486, 205053, 1158, 96, 2191627245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1487 : certOK3 1279 [1487, 2617, 17486, 205053, 1158, 96, 2191627245] = true := ok1279_1487C.down
private def ok1279_1489C : PLift (certOK3 1279 [1489, 2615, 17462, 204229, 1158, 96, 2194570995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1489 : certOK3 1279 [1489, 2615, 17462, 204229, 1158, 96, 2194570995] = true := ok1279_1489C.down
private def ok1279_1493C : PLift (certOK3 1279 [1493, 2611, 17415, 202594, 1158, 96, 2200458495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1493 : certOK3 1279 [1493, 2611, 17415, 202594, 1158, 96, 2200458495] = true := ok1279_1493C.down
private def ok1279_1499C : PLift (certOK3 1279 [1499, 2605, 17346, 200174, 1158, 96, 2209289745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1499 : certOK3 1279 [1499, 2605, 17346, 200174, 1158, 96, 2209289745] = true := ok1279_1499C.down
private def ok1279_1511C : PLift (certOK3 1279 [1511, 2593, 17208, 195449, 1158, 96, 2226952245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1511 : certOK3 1279 [1511, 2593, 17208, 195449, 1158, 96, 2226952245] = true := ok1279_1511C.down
private def ok1279_1523C : PLift (certOK3 1279 [1523, 2581, 17073, 190871, 1158, 96, 2244614745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1523 : certOK3 1279 [1523, 2581, 17073, 190871, 1158, 96, 2244614745] = true := ok1279_1523C.down
private def ok1279_1531C : PLift (certOK3 1279 [1531, 2574, 16984, 187898, 1158, 96, 2256389745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1531 : certOK3 1279 [1531, 2574, 16984, 187898, 1158, 96, 2256389745] = true := ok1279_1531C.down
private def ok1279_1543C : PLift (certOK3 1279 [1543, 2562, 16852, 183554, 1158, 96, 2274052245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1543 : certOK3 1279 [1543, 2562, 16852, 183554, 1158, 96, 2274052245] = true := ok1279_1543C.down
private def ok1279_1549C : PLift (certOK3 1279 [1549, 2557, 16786, 181432, 1158, 96, 2282883495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1549 : certOK3 1279 [1549, 2557, 16786, 181432, 1158, 96, 2282883495] = true := ok1279_1549C.down
private def ok1279_1553C : PLift (certOK3 1279 [1553, 2553, 16743, 180036, 1158, 96, 2288770995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1553 : certOK3 1279 [1553, 2553, 16743, 180036, 1158, 96, 2288770995] = true := ok1279_1553C.down
private def ok1279_1559C : PLift (certOK3 1279 [1559, 2548, 16679, 177967, 1158, 96, 2297602245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1559 : certOK3 1279 [1559, 2548, 16679, 177967, 1158, 96, 2297602245] = true := ok1279_1559C.down
private def ok1279_1567C : PLift (certOK3 1279 [1567, 2541, 16594, 175259, 1158, 96, 2309377245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1567 : certOK3 1279 [1567, 2541, 16594, 175259, 1158, 96, 2309377245] = true := ok1279_1567C.down
private def ok1279_1571C : PLift (certOK3 1279 [1571, 2537, 16551, 173925, 1158, 96, 2315264745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1571 : certOK3 1279 [1571, 2537, 16551, 173925, 1158, 96, 2315264745] = true := ok1279_1571C.down
private def ok1279_1579C : PLift (certOK3 1279 [1579, 2530, 16468, 171299, 1158, 96, 2327039745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1579 : certOK3 1279 [1579, 2530, 16468, 171299, 1158, 96, 2327039745] = true := ok1279_1579C.down
private def ok1279_1583C : PLift (certOK3 1279 [1583, 2527, 16426, 170005, 1158, 96, 2332927245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1583 : certOK3 1279 [1583, 2527, 16426, 170005, 1158, 96, 2332927245] = true := ok1279_1583C.down
private def ok1279_1597C : PLift (certOK3 1279 [1597, 2515, 16282, 165579, 1158, 96, 2353533495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1597 : certOK3 1279 [1597, 2515, 16282, 165579, 1158, 96, 2353533495] = true := ok1279_1597C.down
private def ok1279_1601C : PLift (certOK3 1279 [1601, 2512, 16241, 164342, 1158, 96, 2359420995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1601 : certOK3 1279 [1601, 2512, 16241, 164342, 1158, 96, 2359420995] = true := ok1279_1601C.down
private def ok1279_1607C : PLift (certOK3 1279 [1607, 2507, 16181, 162510, 1158, 96, 2368252245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1607 : certOK3 1279 [1607, 2507, 16181, 162510, 1158, 96, 2368252245] = true := ok1279_1607C.down
private def ok1279_1609C : PLift (certOK3 1279 [1609, 2505, 16161, 161906, 1158, 96, 2371195995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1609 : certOK3 1279 [1609, 2505, 16161, 161906, 1158, 96, 2371195995] = true := ok1279_1609C.down
private def ok1279_1613C : PLift (certOK3 1279 [1613, 2502, 16121, 160706, 1158, 96, 2377083495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1613 : certOK3 1279 [1613, 2502, 16121, 160706, 1158, 96, 2377083495] = true := ok1279_1613C.down
private def ok1279_1619C : PLift (certOK3 1279 [1619, 2497, 16061, 158928, 1158, 96, 2385914745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1619 : certOK3 1279 [1619, 2497, 16061, 158928, 1158, 96, 2385914745] = true := ok1279_1619C.down
private def ok1279_1621C : PLift (certOK3 1279 [1621, 2496, 16041, 158341, 1158, 96, 2388858495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1621 : certOK3 1279 [1621, 2496, 16041, 158341, 1158, 96, 2388858495] = true := ok1279_1621C.down
private def ok1279_1627C : PLift (certOK3 1279 [1627, 2491, 15982, 156598, 1158, 96, 2397689745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1627 : certOK3 1279 [1627, 2491, 15982, 156598, 1158, 96, 2397689745] = true := ok1279_1627C.down
private def ok1279_1637C : PLift (certOK3 1279 [1637, 2483, 15885, 153749, 1158, 96, 2412408495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1637 : certOK3 1279 [1637, 2483, 15885, 153749, 1158, 96, 2412408495] = true := ok1279_1637C.down
private def ok1279_1657C : PLift (certOK3 1279 [1657, 2468, 15693, 148255, 1158, 96, 2441845995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1657 : certOK3 1279 [1657, 2468, 15693, 148255, 1158, 96, 2441845995] = true := ok1279_1657C.down
private def ok1279_1663C : PLift (certOK3 1279 [1663, 2464, 15636, 146658, 1158, 96, 2450677245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1663 : certOK3 1279 [1663, 2464, 15636, 146658, 1158, 96, 2450677245] = true := ok1279_1663C.down
private def ok1279_1667C : PLift (certOK3 1279 [1667, 2461, 15599, 145606, 1158, 96, 2456564745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1667 : certOK3 1279 [1667, 2461, 15599, 145606, 1158, 96, 2456564745] = true := ok1279_1667C.down
private def ok1279_1669C : PLift (certOK3 1279 [1669, 2459, 15580, 145084, 1158, 96, 2459508495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1669 : certOK3 1279 [1669, 2459, 15580, 145084, 1158, 96, 2459508495] = true := ok1279_1669C.down
private def ok1279_1693C : PLift (certOK3 1279 [1693, 2442, 15359, 139008, 1158, 96, 2494833495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1693 : certOK3 1279 [1693, 2442, 15359, 139008, 1158, 96, 2494833495] = true := ok1279_1693C.down
private def ok1279_1697C : PLift (certOK3 1279 [1697, 2440, 15323, 138029, 1158, 96, 2500720995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1697 : certOK3 1279 [1697, 2440, 15323, 138029, 1158, 96, 2500720995] = true := ok1279_1697C.down
private def ok1279_1699C : PLift (certOK3 1279 [1699, 2438, 15305, 137542, 1158, 96, 2503664745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1699 : certOK3 1279 [1699, 2438, 15305, 137542, 1158, 96, 2503664745] = true := ok1279_1699C.down
private def ok1279_1709C : PLift (certOK3 1279 [1709, 2431, 15216, 135145, 1158, 96, 2518383495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1709 : certOK3 1279 [1709, 2431, 15216, 135145, 1158, 96, 2518383495] = true := ok1279_1709C.down
private def ok1279_1721C : PLift (certOK3 1279 [1721, 2423, 15110, 132341, 1158, 96, 2536045995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1721 : certOK3 1279 [1721, 2423, 15110, 132341, 1158, 96, 2536045995] = true := ok1279_1721C.down
private def ok1279_1723C : PLift (certOK3 1279 [1723, 2422, 15092, 131881, 1158, 96, 2538989745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1723 : certOK3 1279 [1723, 2422, 15092, 131881, 1158, 96, 2538989745] = true := ok1279_1723C.down
private def ok1279_1733C : PLift (certOK3 1279 [1733, 2416, 15005, 129614, 1158, 96, 2553708495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1733 : certOK3 1279 [1733, 2416, 15005, 129614, 1158, 96, 2553708495] = true := ok1279_1733C.down
private def ok1279_1741C : PLift (certOK3 1279 [1741, 2410, 14936, 127837, 1158, 96, 2565483495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1741 : certOK3 1279 [1741, 2410, 14936, 127837, 1158, 96, 2565483495] = true := ok1279_1741C.down
private def ok1279_1747C : PLift (certOK3 1279 [1747, 2407, 14885, 126526, 1158, 96, 2574314745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1747 : certOK3 1279 [1747, 2407, 14885, 126526, 1158, 96, 2574314745] = true := ok1279_1747C.down
private def ok1279_1753C : PLift (certOK3 1279 [1753, 2403, 14834, 125233, 1158, 96, 2583145995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1753 : certOK3 1279 [1753, 2403, 14834, 125233, 1158, 96, 2583145995] = true := ok1279_1753C.down
private def ok1279_1759C : PLift (certOK3 1279 [1759, 2399, 14783, 123957, 1158, 96, 2591977245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1759 : certOK3 1279 [1759, 2399, 14783, 123957, 1158, 96, 2591977245] = true := ok1279_1759C.down
private def ok1279_1777C : PLift (certOK3 1279 [1777, 2388, 14634, 120233, 1158, 96, 2618470995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1777 : certOK3 1279 [1777, 2388, 14634, 120233, 1158, 96, 2618470995] = true := ok1279_1777C.down
private def ok1279_1783C : PLift (certOK3 1279 [1783, 2384, 14585, 119024, 1158, 96, 2627302245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1783 : certOK3 1279 [1783, 2384, 14585, 119024, 1158, 96, 2627302245] = true := ok1279_1783C.down
private def ok1279_1787C : PLift (certOK3 1279 [1787, 2382, 14552, 118228, 1158, 96, 2633189745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1787 : certOK3 1279 [1787, 2382, 14552, 118228, 1158, 96, 2633189745] = true := ok1279_1787C.down
private def ok1279_1789C : PLift (certOK3 1279 [1789, 2381, 14536, 117832, 1158, 96, 2636133495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1789 : certOK3 1279 [1789, 2381, 14536, 117832, 1158, 96, 2636133495] = true := ok1279_1789C.down
private def ok1279_1801C : PLift (certOK3 1279 [1801, 2374, 14439, 115495, 1158, 96, 2653795995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1801 : certOK3 1279 [1801, 2374, 14439, 115495, 1158, 96, 2653795995] = true := ok1279_1801C.down
private def ok1279_1811C : PLift (certOK3 1279 [1811, 2368, 14359, 113594, 1158, 96, 2668514745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1811 : certOK3 1279 [1811, 2368, 14359, 113594, 1158, 96, 2668514745] = true := ok1279_1811C.down
private def ok1279_1823C : PLift (certOK3 1279 [1823, 2361, 14265, 111368, 1158, 96, 2686177245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1823 : certOK3 1279 [1823, 2361, 14265, 111368, 1158, 96, 2686177245] = true := ok1279_1823C.down
private def ok1279_1831C : PLift (certOK3 1279 [1831, 2357, 14202, 109916, 1158, 96, 2697952245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1831 : certOK3 1279 [1831, 2357, 14202, 109916, 1158, 96, 2697952245] = true := ok1279_1831C.down
private def ok1279_1847C : PLift (certOK3 1279 [1847, 2348, 14080, 107088, 1158, 96, 2721502245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1847 : certOK3 1279 [1847, 2348, 14080, 107088, 1158, 96, 2721502245] = true := ok1279_1847C.down
private def ok1279_1861C : PLift (certOK3 1279 [1861, 2341, 13974, 104692, 1158, 96, 2742108495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1861 : certOK3 1279 [1861, 2341, 13974, 104692, 1158, 96, 2742108495] = true := ok1279_1861C.down
private def ok1279_1867C : PLift (certOK3 1279 [1867, 2338, 13929, 103686, 1158, 96, 2750939745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1867 : certOK3 1279 [1867, 2338, 13929, 103686, 1158, 96, 2750939745] = true := ok1279_1867C.down
private def ok1279_1871C : PLift (certOK3 1279 [1871, 2335, 13899, 103024, 1158, 96, 2756827245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1871 : certOK3 1279 [1871, 2335, 13899, 103024, 1158, 96, 2756827245] = true := ok1279_1871C.down
private def ok1279_1873C : PLift (certOK3 1279 [1873, 2334, 13884, 102694, 1158, 96, 2759770995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1873 : certOK3 1279 [1873, 2334, 13884, 102694, 1158, 96, 2759770995] = true := ok1279_1873C.down
private def ok1279_1877C : PLift (certOK3 1279 [1877, 2332, 13855, 102040, 1158, 96, 2765658495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1877 : certOK3 1279 [1877, 2332, 13855, 102040, 1158, 96, 2765658495] = true := ok1279_1877C.down
private def ok1279_1879C : PLift (certOK3 1279 [1879, 2331, 13840, 101715, 1158, 96, 2768602245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1879 : certOK3 1279 [1879, 2331, 13840, 101715, 1158, 96, 2768602245] = true := ok1279_1879C.down
private def ok1279_1889C : PLift (certOK3 1279 [1889, 2326, 13767, 100110, 1158, 96, 2783320995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1889 : certOK3 1279 [1889, 2326, 13767, 100110, 1158, 96, 2783320995] = true := ok1279_1889C.down
private def ok1279_1901C : PLift (certOK3 1279 [1901, 2320, 13680, 98228, 1158, 96, 2800983495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1901 : certOK3 1279 [1901, 2320, 13680, 98228, 1158, 96, 2800983495] = true := ok1279_1901C.down
private def ok1279_1907C : PLift (certOK3 1279 [1907, 2317, 13637, 97304, 1158, 96, 2809814745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1907 : certOK3 1279 [1907, 2317, 13637, 97304, 1158, 96, 2809814745] = true := ok1279_1907C.down
private def ok1279_1913C : PLift (certOK3 1279 [1913, 2314, 13594, 96393, 1158, 96, 2818645995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1913 : certOK3 1279 [1913, 2314, 13594, 96393, 1158, 96, 2818645995] = true := ok1279_1913C.down
private def ok1279_1931C : PLift (certOK3 1279 [1931, 2306, 13467, 93725, 1158, 96, 2845139745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1931 : certOK3 1279 [1931, 2306, 13467, 93725, 1158, 96, 2845139745] = true := ok1279_1931C.down
private def ok1279_1933C : PLift (certOK3 1279 [1933, 2305, 13453, 93435, 1158, 96, 2848083495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1933 : certOK3 1279 [1933, 2305, 13453, 93435, 1158, 96, 2848083495] = true := ok1279_1933C.down
private def ok1279_1949C : PLift (certOK3 1279 [1949, 2297, 13343, 91155, 1158, 96, 2871633495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1949 : certOK3 1279 [1949, 2297, 13343, 91155, 1158, 96, 2871633495] = true := ok1279_1949C.down
private def ok1279_1951C : PLift (certOK3 1279 [1951, 2296, 13329, 90875, 1158, 96, 2874577245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1951 : certOK3 1279 [1951, 2296, 13329, 90875, 1158, 96, 2874577245] = true := ok1279_1951C.down
private def ok1279_1973C : PLift (certOK3 1279 [1973, 2286, 13181, 87872, 1158, 96, 2906958495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1973 : certOK3 1279 [1973, 2286, 13181, 87872, 1158, 96, 2906958495] = true := ok1279_1973C.down
private def ok1279_1979C : PLift (certOK3 1279 [1979, 2284, 13141, 87076, 1158, 96, 2915789745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1979 : certOK3 1279 [1979, 2284, 13141, 87076, 1158, 96, 2915789745] = true := ok1279_1979C.down
private def ok1279_1987C : PLift (certOK3 1279 [1987, 2280, 13088, 86029, 1158, 96, 2927564745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1987 : certOK3 1279 [1987, 2280, 13088, 86029, 1158, 96, 2927564745] = true := ok1279_1987C.down
private def ok1279_1993C : PLift (certOK3 1279 [1993, 2277, 13049, 85255, 1158, 96, 2936395995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1993 : certOK3 1279 [1993, 2277, 13049, 85255, 1158, 96, 2936395995] = true := ok1279_1993C.down
private def ok1279_1997C : PLift (certOK3 1279 [1997, 2276, 13023, 84745, 1158, 96, 2942283495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1997 : certOK3 1279 [1997, 2276, 13023, 84745, 1158, 96, 2942283495] = true := ok1279_1997C.down
private def ok1279_1999C : PLift (certOK3 1279 [1999, 2275, 13009, 84491, 1158, 96, 2945227245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_1999 : certOK3 1279 [1999, 2275, 13009, 84491, 1158, 96, 2945227245] = true := ok1279_1999C.down
private def ok1279_2003C : PLift (certOK3 1279 [2003, 2273, 12984, 83986, 1158, 96, 2951114745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2003 : certOK3 1279 [2003, 2273, 12984, 83986, 1158, 96, 2951114745] = true := ok1279_2003C.down
private def ok1279_2011C : PLift (certOK3 1279 [2011, 2270, 12932, 82989, 1158, 96, 2962889745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2011 : certOK3 1279 [2011, 2270, 12932, 82989, 1158, 96, 2962889745] = true := ok1279_2011C.down
private def ok1279_2017C : PLift (certOK3 1279 [2017, 2267, 12893, 82251, 1158, 96, 2971720995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2017 : certOK3 1279 [2017, 2267, 12893, 82251, 1158, 96, 2971720995] = true := ok1279_2017C.down
private def ok1279_2027C : PLift (certOK3 1279 [2027, 2263, 12830, 81041, 1158, 96, 2986439745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2027 : certOK3 1279 [2027, 2263, 12830, 81041, 1158, 96, 2986439745] = true := ok1279_2027C.down
private def ok1279_2029C : PLift (certOK3 1279 [2029, 2262, 12817, 80802, 1158, 96, 2989383495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2029 : certOK3 1279 [2029, 2262, 12817, 80802, 1158, 96, 2989383495] = true := ok1279_2029C.down
private def ok1279_2039C : PLift (certOK3 1279 [2039, 2258, 12754, 79620, 1158, 96, 3004102245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2039 : certOK3 1279 [2039, 2258, 12754, 79620, 1158, 96, 3004102245] = true := ok1279_2039C.down
private def ok1279_2053C : PLift (certOK3 1279 [2053, 2252, 12667, 78004, 1158, 96, 3024708495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2053 : certOK3 1279 [2053, 2252, 12667, 78004, 1158, 96, 3024708495] = true := ok1279_2053C.down
private def ok1279_2063C : PLift (certOK3 1279 [2063, 2248, 12606, 76876, 1158, 96, 3039427245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2063 : certOK3 1279 [2063, 2248, 12606, 76876, 1158, 96, 3039427245] = true := ok1279_2063C.down
private def ok1279_2069C : PLift (certOK3 1279 [2069, 2246, 12570, 76210, 1158, 96, 3048258495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2069 : certOK3 1279 [2069, 2246, 12570, 76210, 1158, 96, 3048258495] = true := ok1279_2069C.down
private def ok1279_2081C : PLift (certOK3 1279 [2081, 2241, 12497, 74900, 1158, 96, 3065920995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2081 : certOK3 1279 [2081, 2241, 12497, 74900, 1158, 96, 3065920995] = true := ok1279_2081C.down
private def ok1279_2083C : PLift (certOK3 1279 [2083, 2240, 12485, 74685, 1158, 96, 3068864745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2083 : certOK3 1279 [2083, 2240, 12485, 74685, 1158, 96, 3068864745] = true := ok1279_2083C.down
private def ok1279_2087C : PLift (certOK3 1279 [2087, 2239, 12461, 74257, 1158, 96, 3074752245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2087 : certOK3 1279 [2087, 2239, 12461, 74257, 1158, 96, 3074752245] = true := ok1279_2087C.down
private def ok1279_2089C : PLift (certOK3 1279 [2089, 2238, 12449, 74044, 1158, 96, 3077695995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2089 : certOK3 1279 [2089, 2238, 12449, 74044, 1158, 96, 3077695995] = true := ok1279_2089C.down
private def ok1279_2099C : PLift (certOK3 1279 [2099, 2234, 12390, 72992, 1158, 96, 3092414745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2099 : certOK3 1279 [2099, 2234, 12390, 72992, 1158, 96, 3092414745] = true := ok1279_2099C.down
private def ok1279_2111C : PLift (certOK3 1279 [2111, 2230, 12320, 71755, 1158, 96, 3110077245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2111 : certOK3 1279 [2111, 2230, 12320, 71755, 1158, 96, 3110077245] = true := ok1279_2111C.down
private def ok1279_2113C : PLift (certOK3 1279 [2113, 2229, 12308, 71552, 1158, 96, 3113020995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2113 : certOK3 1279 [2113, 2229, 12308, 71552, 1158, 96, 3113020995] = true := ok1279_2113C.down
private def ok1279_2129C : PLift (certOK3 1279 [2129, 2223, 12216, 69952, 1158, 96, 3136570995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2129 : certOK3 1279 [2129, 2223, 12216, 69952, 1158, 96, 3136570995] = true := ok1279_2129C.down
private def ok1279_2131C : PLift (certOK3 1279 [2131, 2222, 12204, 69755, 1158, 96, 3139514745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2131 : certOK3 1279 [2131, 2222, 12204, 69755, 1158, 96, 3139514745] = true := ok1279_2131C.down
private def ok1279_2137C : PLift (certOK3 1279 [2137, 2220, 12170, 69170, 1158, 96, 3148345995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2137 : certOK3 1279 [2137, 2220, 12170, 69170, 1158, 96, 3148345995] = true := ok1279_2137C.down
private def ok1279_2141C : PLift (certOK3 1279 [2141, 2219, 12147, 68784, 1158, 96, 3154233495] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2141 : certOK3 1279 [2141, 2219, 12147, 68784, 1158, 96, 3154233495] = true := ok1279_2141C.down
private def ok1279_2143C : PLift (certOK3 1279 [2143, 2218, 12136, 68591, 1158, 96, 3157177245] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2143 : certOK3 1279 [2143, 2218, 12136, 68591, 1158, 96, 3157177245] = true := ok1279_2143C.down
private def ok1279_2153C : PLift (certOK3 1279 [2153, 2215, 12079, 67641, 1158, 96, 3171895995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2153 : certOK3 1279 [2153, 2215, 12079, 67641, 1158, 96, 3171895995] = true := ok1279_2153C.down
private def ok1279_2161C : PLift (certOK3 1279 [2161, 2212, 12035, 66893, 1158, 96, 3183670995] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2161 : certOK3 1279 [2161, 2212, 12035, 66893, 1158, 96, 3183670995] = true := ok1279_2161C.down
private def ok1279_2179C : PLift (certOK3 1279 [2179, 2206, 11935, 65251, 1158, 96, 3210164745] = true) := ⟨by decide +kernel⟩
private lemma ok1279_2179 : certOK3 1279 [2179, 2206, 11935, 65251, 1158, 96, 3210164745] = true := ok1279_2179C.down

private def window1279C : PLift (windowOK4 1279 1281 2197 [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1279 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] (1279 + 2) 4 (10^21) := by
  refine linkG4 window1279C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1279_1283, boxG3 ok1279_1289, boxG3 ok1279_1291, boxG3 ok1279_1297, boxG3 ok1279_1301, boxG3 ok1279_1303, boxG3 ok1279_1307, boxG3 ok1279_1319, boxG3E ok1279_1321 eq1279_1321, boxG3 ok1279_1327, boxG3 ok1279_1361, boxG3 ok1279_1367, boxG3 ok1279_1373, boxG3E ok1279_1381 eq1279_1381, boxG3 ok1279_1399, boxG3 ok1279_1409, boxG3 ok1279_1423, boxG3 ok1279_1427, boxG3 ok1279_1429, boxG3 ok1279_1433, boxG3 ok1279_1439, boxG3 ok1279_1447, boxG3 ok1279_1451, boxG3 ok1279_1453, boxG3 ok1279_1459, boxG3 ok1279_1471, boxG3 ok1279_1481, boxG3 ok1279_1483, boxG3 ok1279_1487, boxG3 ok1279_1489, boxG3 ok1279_1493, boxG3 ok1279_1499, boxG3 ok1279_1511, boxG3 ok1279_1523, boxG3 ok1279_1531, boxG3 ok1279_1543, boxG3 ok1279_1549, boxG3 ok1279_1553, boxG3 ok1279_1559, boxG3 ok1279_1567, boxG3 ok1279_1571, boxG3 ok1279_1579, boxG3 ok1279_1583, boxG3 ok1279_1597, boxG3 ok1279_1601, boxG3 ok1279_1607, boxG3 ok1279_1609, boxG3 ok1279_1613, boxG3 ok1279_1619, boxG3 ok1279_1621, boxG3 ok1279_1627, boxG3 ok1279_1637, boxG3 ok1279_1657, boxG3 ok1279_1663, boxG3 ok1279_1667, boxG3 ok1279_1669, boxG3 ok1279_1693, boxG3 ok1279_1697, boxG3 ok1279_1699, boxG3 ok1279_1709, boxG3 ok1279_1721, boxG3 ok1279_1723, boxG3 ok1279_1733, boxG3 ok1279_1741, boxG3 ok1279_1747, boxG3 ok1279_1753, boxG3 ok1279_1759, boxG3 ok1279_1777, boxG3 ok1279_1783, boxG3 ok1279_1787, boxG3 ok1279_1789, boxG3 ok1279_1801, boxG3 ok1279_1811, boxG3 ok1279_1823, boxG3 ok1279_1831, boxG3 ok1279_1847, boxG3 ok1279_1861, boxG3 ok1279_1867, boxG3 ok1279_1871, boxG3 ok1279_1873, boxG3 ok1279_1877, boxG3 ok1279_1879, boxG3 ok1279_1889, boxG3 ok1279_1901, boxG3 ok1279_1907, boxG3 ok1279_1913, boxG3 ok1279_1931, boxG3 ok1279_1933, boxG3 ok1279_1949, boxG3 ok1279_1951, boxG3 ok1279_1973, boxG3 ok1279_1979, boxG3 ok1279_1987, boxG3 ok1279_1993, boxG3 ok1279_1997, boxG3 ok1279_1999, boxG3 ok1279_2003, boxG3 ok1279_2011, boxG3 ok1279_2017, boxG3 ok1279_2027, boxG3 ok1279_2029, boxG3 ok1279_2039, boxG3 ok1279_2053, boxG3 ok1279_2063, boxG3 ok1279_2069, boxG3 ok1279_2081, boxG3 ok1279_2083, boxG3 ok1279_2087, boxG3 ok1279_2089, boxG3 ok1279_2099, boxG3 ok1279_2111, boxG3 ok1279_2113, boxG3 ok1279_2129, boxG3 ok1279_2131, boxG3 ok1279_2137, boxG3 ok1279_2141, boxG3 ok1279_2143, boxG3 ok1279_2153, boxG3 ok1279_2161, boxG3 ok1279_2179]

private def ok1283_1289C : PLift (certOK3 1283 [1289, 2870, 20138, 313628, 3730, 311, 1906129455] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1289 : certOK3 1283 [1289, 2870, 20138, 313628, 3730, 311, 1906129455] = true := ok1283_1289C.down
private def ok1283_1291C : PLift (certOK3 1283 [1291, 2867, 20107, 312175, 3732, 311, 1909082397] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1291 : certOK3 1283 [1291, 2867, 20107, 312175, 3732, 311, 1909082397] = true := ok1283_1291C.down
private def ok1283_1297C : PLift (certOK3 1283 [1297, 2857, 20014, 307869, 3738, 311, 1917941223] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1297 : certOK3 1283 [1297, 2857, 20014, 307869, 3738, 311, 1917941223] = true := ok1283_1297C.down
private def eq1283_1301_0C : PLift ([2591].all (fun x =>
    eqXPQ (2304 * (1283 + 1) * (1301 + 1) * (x + 1)) (2 * (1155 * 1283 * 1301) * x) 19952 3738 x) = true) := ⟨by decide +kernel⟩
private lemma eq1283_1301 : ∀ xs ∈ [[2591]], xs.all (fun x =>
    eqXPQ (2304 * (1283 + 1) * (1301 + 1) * (x + 1)) (2 * (1155 * 1283 * 1301) * x) 19952 3738 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1283_1301_0C.down]
private def ok1283_1301C : PLift (certOK3E 1283 3738 [[2591]] [1301, 2850, 19952, 305042, 3742, 312, 1923847107, 3738] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1301 : certOK3E 1283 3738 [[2591]] [1301, 2850, 19952, 305042, 3742, 312, 1923847107, 3738] = true := ok1283_1301C.down
private def eq1283_1303_0C : PLift ([2591].all (fun x =>
    eqXPQ (2304 * (1283 + 1) * (1303 + 1) * (x + 1)) (2 * (1155 * 1283 * 1303) * x) 19922 3738 x) = true) := ⟨by decide +kernel⟩
private lemma eq1283_1303 : ∀ xs ∈ [[2591]], xs.all (fun x =>
    eqXPQ (2304 * (1283 + 1) * (1303 + 1) * (x + 1)) (2 * (1155 * 1283 * 1303) * x) 19922 3738 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1283_1303_0C.down]
private def ok1283_1303C : PLift (certOK3E 1283 3738 [[2591]] [1303, 2847, 19922, 303642, 3744, 312, 1926800049, 3738] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1303 : certOK3E 1283 3738 [[2591]] [1303, 2847, 19922, 303642, 3744, 312, 1926800049, 3738] = true := ok1283_1303C.down
private def ok1283_1307C : PLift (certOK3 1283 [1307, 2841, 19861, 300867, 3748, 312, 1932705933] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1307 : certOK3 1283 [1307, 2841, 19861, 300867, 3748, 312, 1932705933] = true := ok1283_1307C.down
private def ok1283_1319C : PLift (certOK3 1283 [1319, 2822, 19680, 292742, 3760, 313, 1950423585] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1319 : certOK3 1283 [1319, 2822, 19680, 292742, 3760, 313, 1950423585] = true := ok1283_1319C.down
private def ok1283_1321C : PLift (certOK3 1283 [1321, 2819, 19651, 291416, 3762, 313, 1953376527] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1321 : certOK3 1283 [1321, 2819, 19651, 291416, 3762, 313, 1953376527] = true := ok1283_1321C.down
private def ok1283_1327C : PLift (certOK3 1283 [1327, 2810, 19562, 287487, 3768, 314, 1962235353] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1327 : certOK3 1283 [1327, 2810, 19562, 287487, 3768, 314, 1962235353] = true := ok1283_1327C.down
private def ok1283_1361C : PLift (certOK3 1283 [1361, 2761, 19073, 266505, 3802, 317, 2012435367] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1361 : certOK3 1283 [1361, 2761, 19073, 266505, 3802, 317, 2012435367] = true := ok1283_1361C.down
private def ok1283_1367C : PLift (certOK3 1283 [1367, 2753, 18990, 263016, 3808, 317, 2021294193] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1367 : certOK3 1283 [1367, 2753, 18990, 263016, 3808, 317, 2021294193] = true := ok1283_1367C.down
private def eq1283_1373_0C : PLift ([2657, 2659, 2663].all (fun x =>
    eqXPQ (2304 * (1283 + 1) * (1373 + 1) * (x + 1)) (2 * (1155 * 1283 * 1373) * x) 18907 3810 x) = true) := ⟨by decide +kernel⟩
private lemma eq1283_1373 : ∀ xs ∈ [[2657, 2659, 2663]], xs.all (fun x =>
    eqXPQ (2304 * (1283 + 1) * (1373 + 1) * (x + 1)) (2 * (1155 * 1283 * 1373) * x) 18907 3810 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1283_1373_0C.down]
private def ok1283_1373C : PLift (certOK3E 1283 3810 [[2657, 2659, 2663]] [1373, 2745, 18907, 259588, 3814, 318, 2030153019, 3810] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1373 : certOK3E 1283 3810 [[2657, 2659, 2663]] [1373, 2745, 18907, 259588, 3814, 318, 2030153019, 3810] = true := ok1283_1373C.down
private def ok1283_1381C : PLift (certOK3 1283 [1381, 2735, 18797, 255109, 3822, 318, 2041964787] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1381 : certOK3 1283 [1381, 2735, 18797, 255109, 3822, 318, 2041964787] = true := ok1283_1381C.down
private def ok1283_1399C : PLift (certOK3 1283 [1399, 2711, 18556, 245402, 3840, 320, 2068541265] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1399 : certOK3 1283 [1399, 2711, 18556, 245402, 3840, 320, 2068541265] = true := ok1283_1399C.down
private def ok1283_1409C : PLift (certOK3 1283 [1409, 2699, 18424, 240222, 3847, 321, 2083305975] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1409 : certOK3 1283 [1409, 2699, 18424, 240222, 3847, 321, 2083305975] = true := ok1283_1409C.down
private def ok1283_1423C : PLift (certOK3 1283 [1423, 2682, 18243, 233211, 1158, 96, 2103976569] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1423 : certOK3 1283 [1423, 2682, 18243, 233211, 1158, 96, 2103976569] = true := ok1283_1423C.down
private def ok1283_1427C : PLift (certOK3 1283 [1427, 2677, 18192, 231258, 1158, 96, 2109882453] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1427 : certOK3 1283 [1427, 2677, 18192, 231258, 1158, 96, 2109882453] = true := ok1283_1427C.down
private def ok1283_1429C : PLift (certOK3 1283 [1429, 2675, 18167, 230290, 1158, 96, 2112835395] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1429 : certOK3 1283 [1429, 2675, 18167, 230290, 1158, 96, 2112835395] = true := ok1283_1429C.down
private def ok1283_1433C : PLift (certOK3 1283 [1433, 2670, 18116, 228369, 1158, 96, 2118741279] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1433 : certOK3 1283 [1433, 2670, 18116, 228369, 1158, 96, 2118741279] = true := ok1283_1433C.down
private def ok1283_1439C : PLift (certOK3 1283 [1439, 2664, 18040, 225528, 1158, 96, 2127600105] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1439 : certOK3 1283 [1439, 2664, 18040, 225528, 1158, 96, 2127600105] = true := ok1283_1439C.down
private def ok1283_1447C : PLift (certOK3 1283 [1447, 2655, 17941, 221814, 1158, 96, 2139411873] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1447 : certOK3 1283 [1447, 2655, 17941, 221814, 1158, 96, 2139411873] = true := ok1283_1447C.down
private def ok1283_1451C : PLift (certOK3 1283 [1451, 2650, 17891, 219987, 1158, 96, 2145317757] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1451 : certOK3 1283 [1451, 2650, 17891, 219987, 1158, 96, 2145317757] = true := ok1283_1451C.down
private def ok1283_1453C : PLift (certOK3 1283 [1453, 2648, 17867, 219081, 1158, 96, 2148270699] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1453 : certOK3 1283 [1453, 2648, 17867, 219081, 1158, 96, 2148270699] = true := ok1283_1453C.down
private def ok1283_1459C : PLift (certOK3 1283 [1459, 2641, 17793, 216393, 1158, 96, 2157129525] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1459 : certOK3 1283 [1459, 2641, 17793, 216393, 1158, 96, 2157129525] = true := ok1283_1459C.down
private def ok1283_1471C : PLift (certOK3 1283 [1471, 2628, 17648, 211147, 1158, 96, 2174847177] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1471 : certOK3 1283 [1471, 2628, 17648, 211147, 1158, 96, 2174847177] = true := ok1283_1471C.down
private def ok1283_1481C : PLift (certOK3 1283 [1481, 2618, 17529, 206904, 1158, 96, 2189611887] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1481 : certOK3 1283 [1481, 2618, 17529, 206904, 1158, 96, 2189611887] = true := ok1283_1481C.down
private def ok1283_1483C : PLift (certOK3 1283 [1483, 2616, 17505, 206070, 1158, 96, 2192564829] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1483 : certOK3 1283 [1483, 2616, 17505, 206070, 1158, 96, 2192564829] = true := ok1283_1483C.down
private def ok1283_1487C : PLift (certOK3 1283 [1487, 2611, 17458, 204413, 1158, 96, 2198470713] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1487 : certOK3 1283 [1487, 2611, 17458, 204413, 1158, 96, 2198470713] = true := ok1283_1487C.down
private def ok1283_1489C : PLift (certOK3 1283 [1489, 2609, 17435, 203592, 1158, 96, 2201423655] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1489 : certOK3 1283 [1489, 2609, 17435, 203592, 1158, 96, 2201423655] = true := ok1283_1489C.down
private def ok1283_1493C : PLift (certOK3 1283 [1493, 2605, 17388, 201962, 1158, 96, 2207329539] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1493 : certOK3 1283 [1493, 2605, 17388, 201962, 1158, 96, 2207329539] = true := ok1283_1493C.down
private def ok1283_1499C : PLift (certOK3 1283 [1499, 2599, 17319, 199550, 1158, 96, 2216188365] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1499 : certOK3 1283 [1499, 2599, 17319, 199550, 1158, 96, 2216188365] = true := ok1283_1499C.down
private def ok1283_1511C : PLift (certOK3 1283 [1511, 2587, 17181, 194839, 1158, 96, 2233906017] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1511 : certOK3 1283 [1511, 2587, 17181, 194839, 1158, 96, 2233906017] = true := ok1283_1511C.down
private def ok1283_1523C : PLift (certOK3 1283 [1523, 2576, 17046, 190276, 1158, 96, 2251623669] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1523 : certOK3 1283 [1523, 2576, 17046, 190276, 1158, 96, 2251623669] = true := ok1283_1523C.down
private def ok1283_1531C : PLift (certOK3 1283 [1531, 2568, 16957, 187313, 1158, 96, 2263435437] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1531 : certOK3 1283 [1531, 2568, 16957, 187313, 1158, 96, 2263435437] = true := ok1283_1531C.down
private def ok1283_1543C : PLift (certOK3 1283 [1543, 2557, 16825, 182982, 1158, 96, 2281153089] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1543 : certOK3 1283 [1543, 2557, 16825, 182982, 1158, 96, 2281153089] = true := ok1283_1543C.down
private def ok1283_1549C : PLift (certOK3 1283 [1549, 2552, 16760, 180866, 1158, 96, 2290011915] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1549 : certOK3 1283 [1549, 2552, 16760, 180866, 1158, 96, 2290011915] = true := ok1283_1549C.down
private def ok1283_1553C : PLift (certOK3 1283 [1553, 2548, 16717, 179474, 1158, 96, 2295917799] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1553 : certOK3 1283 [1553, 2548, 16717, 179474, 1158, 96, 2295917799] = true := ok1283_1553C.down
private def ok1283_1559C : PLift (certOK3 1283 [1559, 2543, 16653, 177413, 1158, 96, 2304776625] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1559 : certOK3 1283 [1559, 2543, 16653, 177413, 1158, 96, 2304776625] = true := ok1283_1559C.down
private def ok1283_1567C : PLift (certOK3 1283 [1567, 2536, 16568, 174713, 1158, 96, 2316588393] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1567 : certOK3 1283 [1567, 2536, 16568, 174713, 1158, 96, 2316588393] = true := ok1283_1567C.down
private def ok1283_1571C : PLift (certOK3 1283 [1571, 2532, 16526, 173383, 1158, 96, 2322494277] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1571 : certOK3 1283 [1571, 2532, 16526, 173383, 1158, 96, 2322494277] = true := ok1283_1571C.down
private def ok1283_1579C : PLift (certOK3 1283 [1579, 2525, 16442, 170765, 1158, 96, 2334306045] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1579 : certOK3 1283 [1579, 2525, 16442, 170765, 1158, 96, 2334306045] = true := ok1283_1579C.down
private def ok1283_1583C : PLift (certOK3 1283 [1583, 2522, 16400, 169475, 1158, 96, 2340211929] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1583 : certOK3 1283 [1583, 2522, 16400, 169475, 1158, 96, 2340211929] = true := ok1283_1583C.down
private def ok1283_1597C : PLift (certOK3 1283 [1597, 2510, 16257, 165062, 1158, 96, 2360882523] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1597 : certOK3 1283 [1597, 2510, 16257, 165062, 1158, 96, 2360882523] = true := ok1283_1597C.down
private def ok1283_1601C : PLift (certOK3 1283 [1601, 2507, 16216, 163830, 1158, 96, 2366788407] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1601 : certOK3 1283 [1601, 2507, 16216, 163830, 1158, 96, 2366788407] = true := ok1283_1601C.down
private def ok1283_1607C : PLift (certOK3 1283 [1607, 2502, 16156, 162004, 1158, 96, 2375647233] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1607 : certOK3 1283 [1607, 2502, 16156, 162004, 1158, 96, 2375647233] = true := ok1283_1607C.down
private def ok1283_1609C : PLift (certOK3 1283 [1609, 2500, 16136, 161401, 1158, 96, 2378600175] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1609 : certOK3 1283 [1609, 2500, 16136, 161401, 1158, 96, 2378600175] = true := ok1283_1609C.down
private def ok1283_1613C : PLift (certOK3 1283 [1613, 2497, 16096, 160205, 1158, 96, 2384506059] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1613 : certOK3 1283 [1613, 2497, 16096, 160205, 1158, 96, 2384506059] = true := ok1283_1613C.down
private def ok1283_1619C : PLift (certOK3 1283 [1619, 2492, 16036, 158433, 1158, 96, 2393364885] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1619 : certOK3 1283 [1619, 2492, 16036, 158433, 1158, 96, 2393364885] = true := ok1283_1619C.down
private def ok1283_1621C : PLift (certOK3 1283 [1621, 2491, 16016, 157848, 1158, 96, 2396317827] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1621 : certOK3 1283 [1621, 2491, 16016, 157848, 1158, 96, 2396317827] = true := ok1283_1621C.down
private def ok1283_1627C : PLift (certOK3 1283 [1627, 2486, 15957, 156110, 1158, 96, 2405176653] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1627 : certOK3 1283 [1627, 2486, 15957, 156110, 1158, 96, 2405176653] = true := ok1283_1627C.down
private def ok1283_1637C : PLift (certOK3 1283 [1637, 2478, 15860, 153270, 1158, 96, 2419941363] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1637 : certOK3 1283 [1637, 2478, 15860, 153270, 1158, 96, 2419941363] = true := ok1283_1637C.down
private def ok1283_1657C : PLift (certOK3 1283 [1657, 2463, 15668, 147793, 1158, 96, 2449470783] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1657 : certOK3 1283 [1657, 2463, 15668, 147793, 1158, 96, 2449470783] = true := ok1283_1657C.down
private def ok1283_1663C : PLift (certOK3 1283 [1663, 2459, 15612, 146201, 1158, 96, 2458329609] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1663 : certOK3 1283 [1663, 2459, 15612, 146201, 1158, 96, 2458329609] = true := ok1283_1663C.down
private def ok1283_1667C : PLift (certOK3 1283 [1667, 2456, 15574, 145152, 1158, 96, 2464235493] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1667 : certOK3 1283 [1667, 2456, 15574, 145152, 1158, 96, 2464235493] = true := ok1283_1667C.down
private def ok1283_1669C : PLift (certOK3 1283 [1669, 2455, 15556, 144632, 1158, 96, 2467188435] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1669 : certOK3 1283 [1669, 2455, 15556, 144632, 1158, 96, 2467188435] = true := ok1283_1669C.down
private def ok1283_1693C : PLift (certOK3 1283 [1693, 2438, 15335, 138575, 1158, 96, 2502623739] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1693 : certOK3 1283 [1693, 2438, 15335, 138575, 1158, 96, 2502623739] = true := ok1283_1693C.down
private def ok1283_1697C : PLift (certOK3 1283 [1697, 2435, 15299, 137598, 1158, 96, 2508529623] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1697 : certOK3 1283 [1697, 2435, 15299, 137598, 1158, 96, 2508529623] = true := ok1283_1697C.down
private def ok1283_1699C : PLift (certOK3 1283 [1699, 2433, 15281, 137114, 1158, 96, 2511482565] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1699 : certOK3 1283 [1699, 2433, 15281, 137114, 1158, 96, 2511482565] = true := ok1283_1699C.down
private def ok1283_1709C : PLift (certOK3 1283 [1709, 2427, 15192, 134724, 1158, 96, 2526247275] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1709 : certOK3 1283 [1709, 2427, 15192, 134724, 1158, 96, 2526247275] = true := ok1283_1709C.down
private def ok1283_1721C : PLift (certOK3 1283 [1721, 2419, 15086, 131928, 1158, 96, 2543964927] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1721 : certOK3 1283 [1721, 2419, 15086, 131928, 1158, 96, 2543964927] = true := ok1283_1721C.down
private def ok1283_1723C : PLift (certOK3 1283 [1723, 2417, 15069, 131470, 1158, 96, 2546917869] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1723 : certOK3 1283 [1723, 2417, 15069, 131470, 1158, 96, 2546917869] = true := ok1283_1723C.down
private def ok1283_1733C : PLift (certOK3 1283 [1733, 2411, 14982, 129210, 1158, 96, 2561682579] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1733 : certOK3 1283 [1733, 2411, 14982, 129210, 1158, 96, 2561682579] = true := ok1283_1733C.down
private def ok1283_1741C : PLift (certOK3 1283 [1741, 2406, 14913, 127439, 1158, 96, 2573494347] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1741 : certOK3 1283 [1741, 2406, 14913, 127439, 1158, 96, 2573494347] = true := ok1283_1741C.down
private def ok1283_1747C : PLift (certOK3 1283 [1747, 2402, 14862, 126132, 1158, 96, 2582353173] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1747 : certOK3 1283 [1747, 2402, 14862, 126132, 1158, 96, 2582353173] = true := ok1283_1747C.down
private def ok1283_1753C : PLift (certOK3 1283 [1753, 2398, 14811, 124842, 1158, 96, 2591211999] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1753 : certOK3 1283 [1753, 2398, 14811, 124842, 1158, 96, 2591211999] = true := ok1283_1753C.down
private def ok1283_1759C : PLift (certOK3 1283 [1759, 2394, 14760, 123571, 1158, 96, 2600070825] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1759 : certOK3 1283 [1759, 2394, 14760, 123571, 1158, 96, 2600070825] = true := ok1283_1759C.down
private def ok1283_1777C : PLift (certOK3 1283 [1777, 2383, 14611, 119858, 1158, 96, 2626647303] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1777 : certOK3 1283 [1777, 2383, 14611, 119858, 1158, 96, 2626647303] = true := ok1283_1777C.down
private def ok1283_1783C : PLift (certOK3 1283 [1783, 2380, 14562, 118653, 1158, 96, 2635506129] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1783 : certOK3 1283 [1783, 2380, 14562, 118653, 1158, 96, 2635506129] = true := ok1283_1783C.down
private def ok1283_1787C : PLift (certOK3 1283 [1787, 2377, 14529, 117859, 1158, 96, 2641412013] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1787 : certOK3 1283 [1787, 2377, 14529, 117859, 1158, 96, 2641412013] = true := ok1283_1787C.down
private def ok1283_1789C : PLift (certOK3 1283 [1789, 2376, 14513, 117465, 1158, 96, 2644364955] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1789 : certOK3 1283 [1789, 2376, 14513, 117465, 1158, 96, 2644364955] = true := ok1283_1789C.down
private def ok1283_1801C : PLift (certOK3 1283 [1801, 2369, 14416, 115135, 1158, 96, 2662082607] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1801 : certOK3 1283 [1801, 2369, 14416, 115135, 1158, 96, 2662082607] = true := ok1283_1801C.down
private def ok1283_1811C : PLift (certOK3 1283 [1811, 2364, 14337, 113240, 1158, 96, 2676847317] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1811 : certOK3 1283 [1811, 2364, 14337, 113240, 1158, 96, 2676847317] = true := ok1283_1811C.down
private def ok1283_1823C : PLift (certOK3 1283 [1823, 2357, 14242, 111021, 1158, 96, 2694564969] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1823 : certOK3 1283 [1823, 2357, 14242, 111021, 1158, 96, 2694564969] = true := ok1283_1823C.down
private def ok1283_1831C : PLift (certOK3 1283 [1831, 2352, 14180, 109574, 1158, 96, 2706376737] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1831 : certOK3 1283 [1831, 2352, 14180, 109574, 1158, 96, 2706376737] = true := ok1283_1831C.down
private def ok1283_1847C : PLift (certOK3 1283 [1847, 2344, 14058, 106754, 1158, 96, 2730000273] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1847 : certOK3 1283 [1847, 2344, 14058, 106754, 1158, 96, 2730000273] = true := ok1283_1847C.down
private def ok1283_1861C : PLift (certOK3 1283 [1861, 2336, 13952, 104365, 1158, 96, 2750670867] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1861 : certOK3 1283 [1861, 2336, 13952, 104365, 1158, 96, 2750670867] = true := ok1283_1861C.down
private def ok1283_1867C : PLift (certOK3 1283 [1867, 2333, 13907, 103363, 1158, 96, 2759529693] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1867 : certOK3 1283 [1867, 2333, 13907, 103363, 1158, 96, 2759529693] = true := ok1283_1867C.down
private def ok1283_1871C : PLift (certOK3 1283 [1871, 2331, 13877, 102702, 1158, 96, 2765435577] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1871 : certOK3 1283 [1871, 2331, 13877, 102702, 1158, 96, 2765435577] = true := ok1283_1871C.down
private def ok1283_1873C : PLift (certOK3 1283 [1873, 2330, 13863, 102374, 1158, 96, 2768388519] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1873 : certOK3 1283 [1873, 2330, 13863, 102374, 1158, 96, 2768388519] = true := ok1283_1873C.down
private def ok1283_1877C : PLift (certOK3 1283 [1877, 2328, 13833, 101722, 1158, 96, 2774294403] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1877 : certOK3 1283 [1877, 2328, 13833, 101722, 1158, 96, 2774294403] = true := ok1283_1877C.down
private def ok1283_1879C : PLift (certOK3 1283 [1879, 2327, 13818, 101398, 1158, 96, 2777247345] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1879 : certOK3 1283 [1879, 2327, 13818, 101398, 1158, 96, 2777247345] = true := ok1283_1879C.down
private def ok1283_1889C : PLift (certOK3 1283 [1889, 2322, 13745, 99797, 1158, 96, 2792012055] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1889 : certOK3 1283 [1889, 2322, 13745, 99797, 1158, 96, 2792012055] = true := ok1283_1889C.down
private def ok1283_1901C : PLift (certOK3 1283 [1901, 2316, 13658, 97921, 1158, 96, 2809729707] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1901 : certOK3 1283 [1901, 2316, 13658, 97921, 1158, 96, 2809729707] = true := ok1283_1901C.down
private def ok1283_1907C : PLift (certOK3 1283 [1907, 2313, 13615, 97001, 1158, 96, 2818588533] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1907 : certOK3 1283 [1907, 2313, 13615, 97001, 1158, 96, 2818588533] = true := ok1283_1907C.down
private def ok1283_1913C : PLift (certOK3 1283 [1913, 2310, 13573, 96092, 1158, 96, 2827447359] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1913 : certOK3 1283 [1913, 2310, 13573, 96092, 1158, 96, 2827447359] = true := ok1283_1913C.down
private def ok1283_1931C : PLift (certOK3 1283 [1931, 2301, 13446, 93433, 1158, 96, 2854023837] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1931 : certOK3 1283 [1931, 2301, 13446, 93433, 1158, 96, 2854023837] = true := ok1283_1931C.down
private def ok1283_1933C : PLift (certOK3 1283 [1933, 2300, 13432, 93143, 1158, 96, 2856976779] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1933 : certOK3 1283 [1933, 2300, 13432, 93143, 1158, 96, 2856976779] = true := ok1283_1933C.down
private def ok1283_1949C : PLift (certOK3 1283 [1949, 2293, 13322, 90870, 1158, 96, 2880600315] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1949 : certOK3 1283 [1949, 2293, 13322, 90870, 1158, 96, 2880600315] = true := ok1283_1949C.down
private def ok1283_1951C : PLift (certOK3 1283 [1951, 2292, 13309, 90592, 1158, 96, 2883553257] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1951 : certOK3 1283 [1951, 2292, 13309, 90592, 1158, 96, 2883553257] = true := ok1283_1951C.down
private def ok1283_1973C : PLift (certOK3 1283 [1973, 2282, 13160, 87598, 1158, 96, 2916035619] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1973 : certOK3 1283 [1973, 2282, 13160, 87598, 1158, 96, 2916035619] = true := ok1283_1973C.down
private def ok1283_1979C : PLift (certOK3 1283 [1979, 2279, 13120, 86804, 1158, 96, 2924894445] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1979 : certOK3 1283 [1979, 2279, 13120, 86804, 1158, 96, 2924894445] = true := ok1283_1979C.down
private def ok1283_1987C : PLift (certOK3 1283 [1987, 2276, 13068, 85761, 1158, 96, 2936706213] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1987 : certOK3 1283 [1987, 2276, 13068, 85761, 1158, 96, 2936706213] = true := ok1283_1987C.down
private def ok1283_1993C : PLift (certOK3 1283 [1993, 2273, 13028, 84990, 1158, 96, 2945565039] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1993 : certOK3 1283 [1993, 2273, 13028, 84990, 1158, 96, 2945565039] = true := ok1283_1993C.down
private def ok1283_1997C : PLift (certOK3 1283 [1997, 2271, 13002, 84480, 1158, 96, 2951470923] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1997 : certOK3 1283 [1997, 2271, 13002, 84480, 1158, 96, 2951470923] = true := ok1283_1997C.down
private def ok1283_1999C : PLift (certOK3 1283 [1999, 2271, 12989, 84227, 1158, 96, 2954423865] = true) := ⟨by decide +kernel⟩
private lemma ok1283_1999 : certOK3 1283 [1999, 2271, 12989, 84227, 1158, 96, 2954423865] = true := ok1283_1999C.down
private def ok1283_2003C : PLift (certOK3 1283 [2003, 2269, 12963, 83724, 1158, 96, 2960329749] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2003 : certOK3 1283 [2003, 2269, 12963, 83724, 1158, 96, 2960329749] = true := ok1283_2003C.down
private def ok1283_2011C : PLift (certOK3 1283 [2011, 2265, 12912, 82730, 1158, 96, 2972141517] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2011 : certOK3 1283 [2011, 2265, 12912, 82730, 1158, 96, 2972141517] = true := ok1283_2011C.down
private def ok1283_2017C : PLift (certOK3 1283 [2017, 2263, 12873, 81995, 1158, 96, 2981000343] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2017 : certOK3 1283 [2017, 2263, 12873, 81995, 1158, 96, 2981000343] = true := ok1283_2017C.down
private def ok1283_2027C : PLift (certOK3 1283 [2027, 2259, 12810, 80788, 1158, 96, 2995765053] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2027 : certOK3 1283 [2027, 2259, 12810, 80788, 1158, 96, 2995765053] = true := ok1283_2027C.down
private def ok1283_2029C : PLift (certOK3 1283 [2029, 2258, 12797, 80550, 1158, 96, 2998717995] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2029 : certOK3 1283 [2029, 2258, 12797, 80550, 1158, 96, 2998717995] = true := ok1283_2029C.down
private def ok1283_2039C : PLift (certOK3 1283 [2039, 2254, 12735, 79372, 1158, 96, 3013482705] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2039 : certOK3 1283 [2039, 2254, 12735, 79372, 1158, 96, 3013482705] = true := ok1283_2039C.down
private def ok1283_2053C : PLift (certOK3 1283 [2053, 2248, 12648, 77761, 1158, 96, 3034153299] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2053 : certOK3 1283 [2053, 2248, 12648, 77761, 1158, 96, 3034153299] = true := ok1283_2053C.down
private def ok1283_2063C : PLift (certOK3 1283 [2063, 2244, 12586, 76636, 1158, 96, 3048918009] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2063 : certOK3 1283 [2063, 2244, 12586, 76636, 1158, 96, 3048918009] = true := ok1283_2063C.down
private def ok1283_2069C : PLift (certOK3 1283 [2069, 2242, 12550, 75972, 1158, 96, 3057776835] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2069 : certOK3 1283 [2069, 2242, 12550, 75972, 1158, 96, 3057776835] = true := ok1283_2069C.down
private def ok1283_2081C : PLift (certOK3 1283 [2081, 2237, 12478, 74667, 1158, 96, 3075494487] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2081 : certOK3 1283 [2081, 2237, 12478, 74667, 1158, 96, 3075494487] = true := ok1283_2081C.down
private def ok1283_2083C : PLift (certOK3 1283 [2083, 2236, 12466, 74452, 1158, 96, 3078447429] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2083 : certOK3 1283 [2083, 2236, 12466, 74452, 1158, 96, 3078447429] = true := ok1283_2083C.down
private def ok1283_2087C : PLift (certOK3 1283 [2087, 2235, 12442, 74025, 1158, 96, 3084353313] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2087 : certOK3 1283 [2087, 2235, 12442, 74025, 1158, 96, 3084353313] = true := ok1283_2087C.down
private def ok1283_2089C : PLift (certOK3 1283 [2089, 2234, 12430, 73813, 1158, 96, 3087306255] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2089 : certOK3 1283 [2089, 2234, 12430, 73813, 1158, 96, 3087306255] = true := ok1283_2089C.down
private def ok1283_2099C : PLift (certOK3 1283 [2099, 2230, 12371, 72764, 1158, 96, 3102070965] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2099 : certOK3 1283 [2099, 2230, 12371, 72764, 1158, 96, 3102070965] = true := ok1283_2099C.down
private def ok1283_2111C : PLift (certOK3 1283 [2111, 2226, 12300, 71531, 1158, 96, 3119788617] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2111 : certOK3 1283 [2111, 2226, 12300, 71531, 1158, 96, 3119788617] = true := ok1283_2111C.down
private def ok1283_2113C : PLift (certOK3 1283 [2113, 2225, 12289, 71329, 1158, 96, 3122741559] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2113 : certOK3 1283 [2113, 2225, 12289, 71329, 1158, 96, 3122741559] = true := ok1283_2113C.down
private def ok1283_2129C : PLift (certOK3 1283 [2129, 2219, 12196, 69734, 1158, 96, 3146365095] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2129 : certOK3 1283 [2129, 2219, 12196, 69734, 1158, 96, 3146365095] = true := ok1283_2129C.down
private def ok1283_2131C : PLift (certOK3 1283 [2131, 2218, 12185, 69538, 1158, 96, 3149318037] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2131 : certOK3 1283 [2131, 2218, 12185, 69538, 1158, 96, 3149318037] = true := ok1283_2131C.down
private def ok1283_2137C : PLift (certOK3 1283 [2137, 2216, 12151, 68954, 1158, 96, 3158176863] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2137 : certOK3 1283 [2137, 2216, 12151, 68954, 1158, 96, 3158176863] = true := ok1283_2137C.down
private def ok1283_2141C : PLift (certOK3 1283 [2141, 2215, 12128, 68569, 1158, 96, 3164082747] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2141 : certOK3 1283 [2141, 2215, 12128, 68569, 1158, 96, 3164082747] = true := ok1283_2141C.down
private def ok1283_2143C : PLift (certOK3 1283 [2143, 2214, 12117, 68377, 1158, 96, 3167035689] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2143 : certOK3 1283 [2143, 2214, 12117, 68377, 1158, 96, 3167035689] = true := ok1283_2143C.down
private def ok1283_2153C : PLift (certOK3 1283 [2153, 2211, 12061, 67430, 1158, 96, 3181800399] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2153 : certOK3 1283 [2153, 2211, 12061, 67430, 1158, 96, 3181800399] = true := ok1283_2153C.down
private def ok1283_2161C : PLift (certOK3 1283 [2161, 2208, 12016, 66685, 1158, 96, 3193612167] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2161 : certOK3 1283 [2161, 2208, 12016, 66685, 1158, 96, 3193612167] = true := ok1283_2161C.down
private def ok1283_2179C : PLift (certOK3 1283 [2179, 2202, 11917, 65047, 1158, 96, 3220188645] = true) := ⟨by decide +kernel⟩
private lemma ok1283_2179 : certOK3 1283 [2179, 2202, 11917, 65047, 1158, 96, 3220188645] = true := ok1283_2179C.down

private def window1283C : PLift (windowOK4 1283 1285 2195 [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1283 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false)] (1283 + 2) 4 (10^21) := by
  refine linkG4 window1283C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1283_1289, boxG3 ok1283_1291, boxG3 ok1283_1297, boxG3E ok1283_1301 eq1283_1301, boxG3E ok1283_1303 eq1283_1303, boxG3 ok1283_1307, boxG3 ok1283_1319, boxG3 ok1283_1321, boxG3 ok1283_1327, boxG3 ok1283_1361, boxG3 ok1283_1367, boxG3E ok1283_1373 eq1283_1373, boxG3 ok1283_1381, boxG3 ok1283_1399, boxG3 ok1283_1409, boxG3 ok1283_1423, boxG3 ok1283_1427, boxG3 ok1283_1429, boxG3 ok1283_1433, boxG3 ok1283_1439, boxG3 ok1283_1447, boxG3 ok1283_1451, boxG3 ok1283_1453, boxG3 ok1283_1459, boxG3 ok1283_1471, boxG3 ok1283_1481, boxG3 ok1283_1483, boxG3 ok1283_1487, boxG3 ok1283_1489, boxG3 ok1283_1493, boxG3 ok1283_1499, boxG3 ok1283_1511, boxG3 ok1283_1523, boxG3 ok1283_1531, boxG3 ok1283_1543, boxG3 ok1283_1549, boxG3 ok1283_1553, boxG3 ok1283_1559, boxG3 ok1283_1567, boxG3 ok1283_1571, boxG3 ok1283_1579, boxG3 ok1283_1583, boxG3 ok1283_1597, boxG3 ok1283_1601, boxG3 ok1283_1607, boxG3 ok1283_1609, boxG3 ok1283_1613, boxG3 ok1283_1619, boxG3 ok1283_1621, boxG3 ok1283_1627, boxG3 ok1283_1637, boxG3 ok1283_1657, boxG3 ok1283_1663, boxG3 ok1283_1667, boxG3 ok1283_1669, boxG3 ok1283_1693, boxG3 ok1283_1697, boxG3 ok1283_1699, boxG3 ok1283_1709, boxG3 ok1283_1721, boxG3 ok1283_1723, boxG3 ok1283_1733, boxG3 ok1283_1741, boxG3 ok1283_1747, boxG3 ok1283_1753, boxG3 ok1283_1759, boxG3 ok1283_1777, boxG3 ok1283_1783, boxG3 ok1283_1787, boxG3 ok1283_1789, boxG3 ok1283_1801, boxG3 ok1283_1811, boxG3 ok1283_1823, boxG3 ok1283_1831, boxG3 ok1283_1847, boxG3 ok1283_1861, boxG3 ok1283_1867, boxG3 ok1283_1871, boxG3 ok1283_1873, boxG3 ok1283_1877, boxG3 ok1283_1879, boxG3 ok1283_1889, boxG3 ok1283_1901, boxG3 ok1283_1907, boxG3 ok1283_1913, boxG3 ok1283_1931, boxG3 ok1283_1933, boxG3 ok1283_1949, boxG3 ok1283_1951, boxG3 ok1283_1973, boxG3 ok1283_1979, boxG3 ok1283_1987, boxG3 ok1283_1993, boxG3 ok1283_1997, boxG3 ok1283_1999, boxG3 ok1283_2003, boxG3 ok1283_2011, boxG3 ok1283_2017, boxG3 ok1283_2027, boxG3 ok1283_2029, boxG3 ok1283_2039, boxG3 ok1283_2053, boxG3 ok1283_2063, boxG3 ok1283_2069, boxG3 ok1283_2081, boxG3 ok1283_2083, boxG3 ok1283_2087, boxG3 ok1283_2089, boxG3 ok1283_2099, boxG3 ok1283_2111, boxG3 ok1283_2113, boxG3 ok1283_2129, boxG3 ok1283_2131, boxG3 ok1283_2137, boxG3 ok1283_2141, boxG3 ok1283_2143, boxG3 ok1283_2153, boxG3 ok1283_2161, boxG3 ok1283_2179]

private def ok1289_1291C : PLift (certOK3 1289 [1291, 2857, 20060, 310721, 5025, 419, 1917996375] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1291 : certOK3 1289 [1291, 2857, 20060, 310721, 5025, 419, 1917996375] = true := ok1289_1291C.down
private def ok1289_1297C : PLift (certOK3 1289 [1297, 2847, 19967, 306436, 3744, 312, 1926896565] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1297 : certOK3 1289 [1297, 2847, 19967, 306436, 3744, 312, 1926896565] = true := ok1289_1297C.down
private def ok1289_1301C : PLift (certOK3 1289 [1301, 2841, 19906, 303622, 3748, 312, 1932830025] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1301 : certOK3 1289 [1301, 2841, 19906, 303622, 3748, 312, 1932830025] = true := ok1289_1301C.down
private def ok1289_1303C : PLift (certOK3 1289 [1303, 2837, 19875, 302228, 3750, 312, 1935796755] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1303 : certOK3 1289 [1303, 2837, 19875, 302228, 3750, 312, 1935796755] = true := ok1289_1303C.down
private def eq1289_1307_0C : PLift ([2593].all (fun x =>
    eqXPQ (2304 * (1289 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1289 * 1307) * x) 19815 3750 x) = true) := ⟨by decide +kernel⟩
private lemma eq1289_1307 : ∀ xs ∈ [[2593]], xs.all (fun x =>
    eqXPQ (2304 * (1289 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1289 * 1307) * x) 19815 3750 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1289_1307_0C.down]
private def ok1289_1307C : PLift (certOK3E 1289 3750 [[2593]] [1307, 2831, 19815, 299466, 3754, 313, 1941730215, 3750] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1307 : certOK3E 1289 3750 [[2593]] [1307, 2831, 19815, 299466, 3754, 313, 1941730215, 3750] = true := ok1289_1307C.down
private def ok1289_1319C : PLift (certOK3 1289 [1319, 2813, 19634, 291379, 3766, 314, 1959530595] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1319 : certOK3 1289 [1319, 2813, 19634, 291379, 3766, 314, 1959530595] = true := ok1289_1319C.down
private def ok1289_1321C : PLift (certOK3 1289 [1321, 2810, 19605, 290060, 3768, 314, 1962497325] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1321 : certOK3 1289 [1321, 2810, 19605, 290060, 3768, 314, 1962497325] = true := ok1289_1321C.down
private def ok1289_1327C : PLift (certOK3 1289 [1327, 2801, 19516, 286149, 3774, 314, 1971397515] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1327 : certOK3 1289 [1327, 2801, 19516, 286149, 3774, 314, 1971397515] = true := ok1289_1327C.down
private def ok1289_1361C : PLift (certOK3 1289 [1361, 2752, 19029, 265265, 3808, 317, 2021831925] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1361 : certOK3 1289 [1361, 2752, 19029, 265265, 3808, 317, 2021831925] = true := ok1289_1361C.down
private def eq1289_1367_0C : PLift ([2657, 2659, 2663].all (fun x =>
    eqXPQ (2304 * (1289 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1289 * 1367) * x) 18946 3810 x) = true) := ⟨by decide +kernel⟩
private lemma eq1289_1367 : ∀ xs ∈ [[2657, 2659, 2663]], xs.all (fun x =>
    eqXPQ (2304 * (1289 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1289 * 1367) * x) 18946 3810 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1289_1367_0C.down]
private def ok1289_1367C : PLift (certOK3E 1289 3810 [[2657, 2659, 2663]] [1367, 2744, 18946, 261792, 3814, 318, 2030732115, 3810] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1367 : certOK3E 1289 3810 [[2657, 2659, 2663]] [1367, 2744, 18946, 261792, 3814, 318, 2030732115, 3810] = true := ok1289_1367C.down
private def ok1289_1373C : PLift (certOK3 1289 [1373, 2736, 18863, 258380, 3820, 318, 2039632305] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1373 : certOK3 1289 [1373, 2736, 18863, 258380, 3820, 318, 2039632305] = true := ok1289_1373C.down
private def ok1289_1381C : PLift (certOK3 1289 [1381, 2726, 18754, 253922, 3828, 319, 2051499225] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1381 : certOK3 1289 [1381, 2726, 18754, 253922, 3828, 319, 2051499225] = true := ok1289_1381C.down
private def ok1289_1399C : PLift (certOK3 1289 [1399, 2703, 18513, 244260, 3846, 320, 2078199795] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1399 : certOK3 1289 [1399, 2703, 18513, 244260, 3846, 320, 2078199795] = true := ok1289_1399C.down
private def ok1289_1409C : PLift (certOK3 1289 [1409, 2690, 18381, 239103, 3856, 321, 2093033445] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1409 : certOK3 1289 [1409, 2690, 18381, 239103, 3856, 321, 2093033445] = true := ok1289_1409C.down
private def ok1289_1423C : PLift (certOK3 1289 [1423, 2674, 18201, 232125, 3870, 322, 2113800555] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1423 : certOK3 1289 [1423, 2674, 18201, 232125, 3870, 322, 2113800555] = true := ok1289_1423C.down
private def ok1289_1427C : PLift (certOK3 1289 [1427, 2669, 18150, 230181, 3870, 322, 2119734015] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1427 : certOK3 1289 [1427, 2669, 18150, 230181, 3870, 322, 2119734015] = true := ok1289_1427C.down
private def ok1289_1429C : PLift (certOK3 1289 [1429, 2666, 18124, 229218, 3870, 322, 2122700745] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1429 : certOK3 1289 [1429, 2666, 18124, 229218, 3870, 322, 2122700745] = true := ok1289_1429C.down
private def ok1289_1433C : PLift (certOK3 1289 [1433, 2662, 18074, 227306, 3870, 322, 2128634205] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1433 : certOK3 1289 [1433, 2662, 18074, 227306, 3870, 322, 2128634205] = true := ok1289_1433C.down
private def ok1289_1439C : PLift (certOK3 1289 [1439, 2655, 17998, 224479, 1158, 96, 2137534395] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1439 : certOK3 1289 [1439, 2655, 17998, 224479, 1158, 96, 2137534395] = true := ok1289_1439C.down
private def ok1289_1447C : PLift (certOK3 1289 [1447, 2646, 17899, 220781, 1158, 96, 2149401315] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1447 : certOK3 1289 [1447, 2646, 17899, 220781, 1158, 96, 2149401315] = true := ok1289_1447C.down
private def ok1289_1451C : PLift (certOK3 1289 [1451, 2642, 17850, 218963, 1158, 96, 2155334775] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1451 : certOK3 1289 [1451, 2642, 17850, 218963, 1158, 96, 2155334775] = true := ok1289_1451C.down
private def ok1289_1453C : PLift (certOK3 1289 [1453, 2639, 17825, 218061, 1158, 96, 2158301505] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1453 : certOK3 1289 [1453, 2639, 17825, 218061, 1158, 96, 2158301505] = true := ok1289_1453C.down
private def ok1289_1459C : PLift (certOK3 1289 [1459, 2633, 17752, 215385, 1158, 96, 2167201695] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1459 : certOK3 1289 [1459, 2633, 17752, 215385, 1158, 96, 2167201695] = true := ok1289_1459C.down
private def ok1289_1471C : PLift (certOK3 1289 [1471, 2620, 17607, 210164, 1158, 96, 2185002075] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1471 : certOK3 1289 [1471, 2620, 17607, 210164, 1158, 96, 2185002075] = true := ok1289_1471C.down
private def ok1289_1481C : PLift (certOK3 1289 [1481, 2609, 17488, 205941, 1158, 96, 2199835725] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1481 : certOK3 1289 [1481, 2609, 17488, 205941, 1158, 96, 2199835725] = true := ok1289_1481C.down
private def ok1289_1483C : PLift (certOK3 1289 [1483, 2607, 17465, 205110, 1158, 96, 2202802455] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1483 : certOK3 1289 [1483, 2607, 17465, 205110, 1158, 96, 2202802455] = true := ok1289_1483C.down
private def ok1289_1487C : PLift (certOK3 1289 [1487, 2603, 17418, 203462, 1158, 96, 2208735915] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1487 : certOK3 1289 [1487, 2603, 17418, 203462, 1158, 96, 2208735915] = true := ok1289_1487C.down
private def ok1289_1489C : PLift (certOK3 1289 [1489, 2601, 17394, 202644, 1158, 96, 2211702645] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1489 : certOK3 1289 [1489, 2601, 17394, 202644, 1158, 96, 2211702645] = true := ok1289_1489C.down
private def ok1289_1493C : PLift (certOK3 1289 [1493, 2597, 17348, 201022, 1158, 96, 2217636105] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1493 : certOK3 1289 [1493, 2597, 17348, 201022, 1158, 96, 2217636105] = true := ok1289_1493C.down
private def ok1289_1499C : PLift (certOK3 1289 [1499, 2591, 17278, 198621, 1158, 96, 2226536295] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1499 : certOK3 1289 [1499, 2591, 17278, 198621, 1158, 96, 2226536295] = true := ok1289_1499C.down
private def ok1289_1511C : PLift (certOK3 1289 [1511, 2579, 17141, 193932, 1158, 96, 2244336675] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1511 : certOK3 1289 [1511, 2579, 17141, 193932, 1158, 96, 2244336675] = true := ok1289_1511C.down
private def ok1289_1523C : PLift (certOK3 1289 [1523, 2568, 17006, 189390, 1158, 96, 2262137055] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1523 : certOK3 1289 [1523, 2568, 17006, 189390, 1158, 96, 2262137055] = true := ok1289_1523C.down
private def ok1289_1531C : PLift (certOK3 1289 [1531, 2560, 16918, 186441, 1158, 96, 2274003975] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1531 : certOK3 1289 [1531, 2560, 16918, 186441, 1158, 96, 2274003975] = true := ok1289_1531C.down
private def ok1289_1543C : PLift (certOK3 1289 [1543, 2549, 16786, 182130, 1158, 96, 2291804355] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1543 : certOK3 1289 [1543, 2549, 16786, 182130, 1158, 96, 2291804355] = true := ok1289_1543C.down
private def ok1289_1549C : PLift (certOK3 1289 [1549, 2544, 16721, 180025, 1158, 96, 2300704545] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1549 : certOK3 1289 [1549, 2544, 16721, 180025, 1158, 96, 2300704545] = true := ok1289_1549C.down
private def ok1289_1553C : PLift (certOK3 1289 [1553, 2540, 16678, 178639, 1158, 96, 2306638005] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1553 : certOK3 1289 [1553, 2540, 16678, 178639, 1158, 96, 2306638005] = true := ok1289_1553C.down
private def ok1289_1559C : PLift (certOK3 1289 [1559, 2535, 16614, 176587, 1158, 96, 2315538195] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1559 : certOK3 1289 [1559, 2535, 16614, 176587, 1158, 96, 2315538195] = true := ok1289_1559C.down
private def ok1289_1567C : PLift (certOK3 1289 [1567, 2528, 16529, 173899, 1158, 96, 2327405115] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1567 : certOK3 1289 [1567, 2528, 16529, 173899, 1158, 96, 2327405115] = true := ok1289_1567C.down
private def ok1289_1571C : PLift (certOK3 1289 [1571, 2524, 16487, 172576, 1158, 96, 2333338575] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1571 : certOK3 1289 [1571, 2524, 16487, 172576, 1158, 96, 2333338575] = true := ok1289_1571C.down
private def ok1289_1579C : PLift (certOK3 1289 [1579, 2518, 16404, 169970, 1158, 96, 2345205495] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1579 : certOK3 1289 [1579, 2518, 16404, 169970, 1158, 96, 2345205495] = true := ok1289_1579C.down
private def ok1289_1583C : PLift (certOK3 1289 [1583, 2514, 16362, 168686, 1158, 96, 2351138955] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1583 : certOK3 1289 [1583, 2514, 16362, 168686, 1158, 96, 2351138955] = true := ok1289_1583C.down
private def ok1289_1597C : PLift (certOK3 1289 [1597, 2503, 16219, 164294, 1158, 96, 2371906065] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1597 : certOK3 1289 [1597, 2503, 16219, 164294, 1158, 96, 2371906065] = true := ok1289_1597C.down
private def ok1289_1601C : PLift (certOK3 1289 [1601, 2499, 16178, 163067, 1158, 96, 2377839525] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1601 : certOK3 1289 [1601, 2499, 16178, 163067, 1158, 96, 2377839525] = true := ok1289_1601C.down
private def ok1289_1607C : PLift (certOK3 1289 [1607, 2494, 16118, 161250, 1158, 96, 2386739715] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1607 : certOK3 1289 [1607, 2494, 16118, 161250, 1158, 96, 2386739715] = true := ok1289_1607C.down
private def ok1289_1609C : PLift (certOK3 1289 [1609, 2493, 16098, 160650, 1158, 96, 2389706445] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1609 : certOK3 1289 [1609, 2493, 16098, 160650, 1158, 96, 2389706445] = true := ok1289_1609C.down
private def ok1289_1613C : PLift (certOK3 1289 [1613, 2490, 16058, 159459, 1158, 96, 2395639905] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1613 : certOK3 1289 [1613, 2490, 16058, 159459, 1158, 96, 2395639905] = true := ok1289_1613C.down
private def ok1289_1619C : PLift (certOK3 1289 [1619, 2485, 15999, 157695, 1158, 96, 2404540095] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1619 : certOK3 1289 [1619, 2485, 15999, 157695, 1158, 96, 2404540095] = true := ok1289_1619C.down
private def ok1289_1621C : PLift (certOK3 1289 [1621, 2483, 15979, 157113, 1158, 96, 2407506825] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1621 : certOK3 1289 [1621, 2483, 15979, 157113, 1158, 96, 2407506825] = true := ok1289_1621C.down
private def ok1289_1627C : PLift (certOK3 1289 [1627, 2479, 15920, 155383, 1158, 96, 2416407015] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1627 : certOK3 1289 [1627, 2479, 15920, 155383, 1158, 96, 2416407015] = true := ok1289_1627C.down
private def ok1289_1637C : PLift (certOK3 1289 [1637, 2471, 15823, 152556, 1158, 96, 2431240665] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1637 : certOK3 1289 [1637, 2471, 15823, 152556, 1158, 96, 2431240665] = true := ok1289_1637C.down
private def ok1289_1657C : PLift (certOK3 1289 [1657, 2456, 15632, 147105, 1158, 96, 2460907965] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1657 : certOK3 1289 [1657, 2456, 15632, 147105, 1158, 96, 2460907965] = true := ok1289_1657C.down
private def ok1289_1663C : PLift (certOK3 1289 [1663, 2452, 15576, 145521, 1158, 96, 2469808155] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1663 : certOK3 1289 [1663, 2452, 15576, 145521, 1158, 96, 2469808155] = true := ok1289_1663C.down
private def ok1289_1667C : PLift (certOK3 1289 [1667, 2449, 15538, 144477, 1158, 96, 2475741615] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1667 : certOK3 1289 [1667, 2449, 15538, 144477, 1158, 96, 2475741615] = true := ok1289_1667C.down
private def ok1289_1669C : PLift (certOK3 1289 [1669, 2447, 15520, 143959, 1158, 96, 2478708345] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1669 : certOK3 1289 [1669, 2447, 15520, 143959, 1158, 96, 2478708345] = true := ok1289_1669C.down
private def ok1289_1693C : PLift (certOK3 1289 [1693, 2430, 15300, 137930, 1158, 96, 2514309105] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1693 : certOK3 1289 [1693, 2430, 15300, 137930, 1158, 96, 2514309105] = true := ok1289_1693C.down
private def ok1289_1697C : PLift (certOK3 1289 [1697, 2428, 15264, 136958, 1158, 96, 2520242565] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1697 : certOK3 1289 [1697, 2428, 15264, 136958, 1158, 96, 2520242565] = true := ok1289_1697C.down
private def ok1289_1699C : PLift (certOK3 1289 [1699, 2426, 15246, 136475, 1158, 96, 2523209295] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1699 : certOK3 1289 [1699, 2426, 15246, 136475, 1158, 96, 2523209295] = true := ok1289_1699C.down
private def ok1289_1709C : PLift (certOK3 1289 [1709, 2420, 15157, 134096, 1158, 96, 2538042945] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1709 : certOK3 1289 [1709, 2420, 15157, 134096, 1158, 96, 2538042945] = true := ok1289_1709C.down
private def ok1289_1721C : PLift (certOK3 1289 [1721, 2412, 15051, 131314, 1158, 96, 2555843325] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1721 : certOK3 1289 [1721, 2412, 15051, 131314, 1158, 96, 2555843325] = true := ok1289_1721C.down
private def ok1289_1723C : PLift (certOK3 1289 [1723, 2410, 15033, 130858, 1158, 96, 2558810055] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1723 : certOK3 1289 [1723, 2410, 15033, 130858, 1158, 96, 2558810055] = true := ok1289_1723C.down
private def ok1289_1733C : PLift (certOK3 1289 [1733, 2404, 14947, 128608, 1158, 96, 2573643705] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1733 : certOK3 1289 [1733, 2404, 14947, 128608, 1158, 96, 2573643705] = true := ok1289_1733C.down
private def ok1289_1741C : PLift (certOK3 1289 [1741, 2399, 14878, 126846, 1158, 96, 2585510625] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1741 : certOK3 1289 [1741, 2399, 14878, 126846, 1158, 96, 2585510625] = true := ok1289_1741C.down
private def ok1289_1747C : PLift (certOK3 1289 [1747, 2395, 14827, 125545, 1158, 96, 2594410815] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1747 : certOK3 1289 [1747, 2395, 14827, 125545, 1158, 96, 2594410815] = true := ok1289_1747C.down
private def ok1289_1753C : PLift (certOK3 1289 [1753, 2391, 14776, 124261, 1158, 96, 2603311005] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1753 : certOK3 1289 [1753, 2391, 14776, 124261, 1158, 96, 2603311005] = true := ok1289_1753C.down
private def ok1289_1759C : PLift (certOK3 1289 [1759, 2388, 14726, 122996, 1158, 96, 2612211195] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1759 : certOK3 1289 [1759, 2388, 14726, 122996, 1158, 96, 2612211195] = true := ok1289_1759C.down
private def ok1289_1777C : PLift (certOK3 1289 [1777, 2377, 14577, 119300, 1158, 96, 2638911765] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1777 : certOK3 1289 [1777, 2377, 14577, 119300, 1158, 96, 2638911765] = true := ok1289_1777C.down
private def ok1289_1783C : PLift (certOK3 1289 [1783, 2373, 14528, 118101, 1158, 96, 2647811955] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1783 : certOK3 1289 [1783, 2373, 14528, 118101, 1158, 96, 2647811955] = true := ok1289_1783C.down
private def ok1289_1787C : PLift (certOK3 1289 [1787, 2371, 14495, 117310, 1158, 96, 2653745415] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1787 : certOK3 1289 [1787, 2371, 14495, 117310, 1158, 96, 2653745415] = true := ok1289_1787C.down
private def ok1289_1789C : PLift (certOK3 1289 [1789, 2369, 14479, 116918, 1158, 96, 2656712145] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1789 : certOK3 1289 [1789, 2369, 14479, 116918, 1158, 96, 2656712145] = true := ok1289_1789C.down
private def ok1289_1801C : PLift (certOK3 1289 [1801, 2363, 14383, 114599, 1158, 96, 2674512525] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1801 : certOK3 1289 [1801, 2363, 14383, 114599, 1158, 96, 2674512525] = true := ok1289_1801C.down
private def ok1289_1811C : PLift (certOK3 1289 [1811, 2357, 14303, 112713, 1158, 96, 2689346175] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1811 : certOK3 1289 [1811, 2357, 14303, 112713, 1158, 96, 2689346175] = true := ok1289_1811C.down
private def ok1289_1823C : PLift (certOK3 1289 [1823, 2350, 14209, 110504, 1158, 96, 2707146555] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1823 : certOK3 1289 [1823, 2350, 14209, 110504, 1158, 96, 2707146555] = true := ok1289_1823C.down
private def ok1289_1831C : PLift (certOK3 1289 [1831, 2346, 14147, 109064, 1158, 96, 2719013475] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1831 : certOK3 1289 [1831, 2346, 14147, 109064, 1158, 96, 2719013475] = true := ok1289_1831C.down
private def ok1289_1847C : PLift (certOK3 1289 [1847, 2337, 14025, 106257, 1158, 96, 2742747315] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1847 : certOK3 1289 [1847, 2337, 14025, 106257, 1158, 96, 2742747315] = true := ok1289_1847C.down
private def ok1289_1861C : PLift (certOK3 1289 [1861, 2330, 13919, 103879, 1158, 96, 2763514425] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1861 : certOK3 1289 [1861, 2330, 13919, 103879, 1158, 96, 2763514425] = true := ok1289_1861C.down
private def ok1289_1867C : PLift (certOK3 1289 [1867, 2327, 13875, 102882, 1158, 96, 2772414615] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1867 : certOK3 1289 [1867, 2327, 13875, 102882, 1158, 96, 2772414615] = true := ok1289_1867C.down
private def ok1289_1871C : PLift (certOK3 1289 [1871, 2324, 13845, 102224, 1158, 96, 2778348075] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1871 : certOK3 1289 [1871, 2324, 13845, 102224, 1158, 96, 2778348075] = true := ok1289_1871C.down
private def ok1289_1873C : PLift (certOK3 1289 [1873, 2323, 13830, 101898, 1158, 96, 2781314805] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1873 : certOK3 1289 [1873, 2323, 13830, 101898, 1158, 96, 2781314805] = true := ok1289_1873C.down
private def ok1289_1877C : PLift (certOK3 1289 [1877, 2321, 13801, 101248, 1158, 96, 2787248265] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1877 : certOK3 1289 [1877, 2321, 13801, 101248, 1158, 96, 2787248265] = true := ok1289_1877C.down
private def ok1289_1879C : PLift (certOK3 1289 [1879, 2320, 13786, 100926, 1158, 96, 2790214995] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1879 : certOK3 1289 [1879, 2320, 13786, 100926, 1158, 96, 2790214995] = true := ok1289_1879C.down
private def ok1289_1889C : PLift (certOK3 1289 [1889, 2315, 13713, 99333, 1158, 96, 2805048645] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1889 : certOK3 1289 [1889, 2315, 13713, 99333, 1158, 96, 2805048645] = true := ok1289_1889C.down
private def ok1289_1901C : PLift (certOK3 1289 [1901, 2309, 13627, 97466, 1158, 96, 2822849025] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1901 : certOK3 1289 [1901, 2309, 13627, 97466, 1158, 96, 2822849025] = true := ok1289_1901C.down
private def ok1289_1907C : PLift (certOK3 1289 [1907, 2306, 13584, 96550, 1158, 96, 2831749215] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1907 : certOK3 1289 [1907, 2306, 13584, 96550, 1158, 96, 2831749215] = true := ok1289_1907C.down
private def ok1289_1913C : PLift (certOK3 1289 [1913, 2303, 13541, 95645, 1158, 96, 2840649405] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1913 : certOK3 1289 [1913, 2303, 13541, 95645, 1158, 96, 2840649405] = true := ok1289_1913C.down
private def ok1289_1931C : PLift (certOK3 1289 [1931, 2295, 13415, 92998, 1158, 96, 2867349975] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1931 : certOK3 1289 [1931, 2295, 13415, 92998, 1158, 96, 2867349975] = true := ok1289_1931C.down
private def ok1289_1933C : PLift (certOK3 1289 [1933, 2294, 13401, 92710, 1158, 96, 2870316705] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1933 : certOK3 1289 [1933, 2294, 13401, 92710, 1158, 96, 2870316705] = true := ok1289_1933C.down
private def ok1289_1949C : PLift (certOK3 1289 [1949, 2287, 13291, 90447, 1158, 96, 2894050545] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1949 : certOK3 1289 [1949, 2287, 13291, 90447, 1158, 96, 2894050545] = true := ok1289_1949C.down
private def ok1289_1951C : PLift (certOK3 1289 [1951, 2286, 13278, 90170, 1158, 96, 2897017275] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1951 : certOK3 1289 [1951, 2286, 13278, 90170, 1158, 96, 2897017275] = true := ok1289_1951C.down
private def ok1289_1973C : PLift (certOK3 1289 [1973, 2276, 13130, 87190, 1158, 96, 2929651305] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1973 : certOK3 1289 [1973, 2276, 13130, 87190, 1158, 96, 2929651305] = true := ok1289_1973C.down
private def ok1289_1979C : PLift (certOK3 1289 [1979, 2273, 13090, 86400, 1158, 96, 2938551495] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1979 : certOK3 1289 [1979, 2273, 13090, 86400, 1158, 96, 2938551495] = true := ok1289_1979C.down
private def ok1289_1987C : PLift (certOK3 1289 [1987, 2270, 13037, 85362, 1158, 96, 2950418415] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1987 : certOK3 1289 [1987, 2270, 13037, 85362, 1158, 96, 2950418415] = true := ok1289_1987C.down
private def ok1289_1993C : PLift (certOK3 1289 [1993, 2267, 12998, 84594, 1158, 96, 2959318605] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1993 : certOK3 1289 [1993, 2267, 12998, 84594, 1158, 96, 2959318605] = true := ok1289_1993C.down
private def ok1289_1997C : PLift (certOK3 1289 [1997, 2265, 12972, 84087, 1158, 96, 2965252065] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1997 : certOK3 1289 [1997, 2265, 12972, 84087, 1158, 96, 2965252065] = true := ok1289_1997C.down
private def ok1289_1999C : PLift (certOK3 1289 [1999, 2264, 12959, 83835, 1158, 96, 2968218795] = true) := ⟨by decide +kernel⟩
private lemma ok1289_1999 : certOK3 1289 [1999, 2264, 12959, 83835, 1158, 96, 2968218795] = true := ok1289_1999C.down
private def ok1289_2003C : PLift (certOK3 1289 [2003, 2263, 12933, 83335, 1158, 96, 2974152255] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2003 : certOK3 1289 [2003, 2263, 12933, 83335, 1158, 96, 2974152255] = true := ok1289_2003C.down
private def ok1289_2011C : PLift (certOK3 1289 [2011, 2259, 12882, 82345, 1158, 96, 2986019175] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2011 : certOK3 1289 [2011, 2259, 12882, 82345, 1158, 96, 2986019175] = true := ok1289_2011C.down
private def ok1289_2017C : PLift (certOK3 1289 [2017, 2257, 12843, 81613, 1158, 96, 2994919365] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2017 : certOK3 1289 [2017, 2257, 12843, 81613, 1158, 96, 2994919365] = true := ok1289_2017C.down
private def ok1289_2027C : PLift (certOK3 1289 [2027, 2253, 12780, 80412, 1158, 96, 3009753015] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2027 : certOK3 1289 [2027, 2253, 12780, 80412, 1158, 96, 3009753015] = true := ok1289_2027C.down
private def ok1289_2029C : PLift (certOK3 1289 [2029, 2252, 12767, 80175, 1158, 96, 3012719745] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2029 : certOK3 1289 [2029, 2252, 12767, 80175, 1158, 96, 3012719745] = true := ok1289_2029C.down
private def ok1289_2039C : PLift (certOK3 1289 [2039, 2248, 12705, 79002, 1158, 96, 3027553395] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2039 : certOK3 1289 [2039, 2248, 12705, 79002, 1158, 96, 3027553395] = true := ok1289_2039C.down
private def ok1289_2053C : PLift (certOK3 1289 [2053, 2242, 12618, 77399, 1158, 96, 3048320505] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2053 : certOK3 1289 [2053, 2242, 12618, 77399, 1158, 96, 3048320505] = true := ok1289_2053C.down
private def ok1289_2063C : PLift (certOK3 1289 [2063, 2238, 12557, 76280, 1158, 96, 3063154155] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2063 : certOK3 1289 [2063, 2238, 12557, 76280, 1158, 96, 3063154155] = true := ok1289_2063C.down
private def ok1289_2069C : PLift (certOK3 1289 [2069, 2236, 12521, 75619, 1158, 96, 3072054345] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2069 : certOK3 1289 [2069, 2236, 12521, 75619, 1158, 96, 3072054345] = true := ok1289_2069C.down
private def ok1289_2081C : PLift (certOK3 1289 [2081, 2231, 12449, 74319, 1158, 96, 3089854725] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2081 : certOK3 1289 [2081, 2231, 12449, 74319, 1158, 96, 3089854725] = true := ok1289_2081C.down
private def ok1289_2083C : PLift (certOK3 1289 [2083, 2230, 12437, 74105, 1158, 96, 3092821455] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2083 : certOK3 1289 [2083, 2230, 12437, 74105, 1158, 96, 3092821455] = true := ok1289_2083C.down
private def ok1289_2087C : PLift (certOK3 1289 [2087, 2229, 12413, 73681, 1158, 96, 3098754915] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2087 : certOK3 1289 [2087, 2229, 12413, 73681, 1158, 96, 3098754915] = true := ok1289_2087C.down
private def ok1289_2089C : PLift (certOK3 1289 [2089, 2228, 12401, 73469, 1158, 96, 3101721645] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2089 : certOK3 1289 [2089, 2228, 12401, 73469, 1158, 96, 3101721645] = true := ok1289_2089C.down
private def ok1289_2099C : PLift (certOK3 1289 [2099, 2224, 12342, 72425, 1158, 96, 3116555295] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2099 : certOK3 1289 [2099, 2224, 12342, 72425, 1158, 96, 3116555295] = true := ok1289_2099C.down
private def ok1289_2111C : PLift (certOK3 1289 [2111, 2220, 12272, 71198, 1158, 96, 3134355675] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2111 : certOK3 1289 [2111, 2220, 12272, 71198, 1158, 96, 3134355675] = true := ok1289_2111C.down
private def ok1289_2113C : PLift (certOK3 1289 [2113, 2219, 12260, 70997, 1158, 96, 3137322405] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2113 : certOK3 1289 [2113, 2219, 12260, 70997, 1158, 96, 3137322405] = true := ok1289_2113C.down
private def ok1289_2129C : PLift (certOK3 1289 [2129, 2213, 12168, 69409, 1158, 96, 3161056245] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2129 : certOK3 1289 [2129, 2213, 12168, 69409, 1158, 96, 3161056245] = true := ok1289_2129C.down
private def ok1289_2131C : PLift (certOK3 1289 [2131, 2213, 12157, 69214, 1158, 96, 3164022975] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2131 : certOK3 1289 [2131, 2213, 12157, 69214, 1158, 96, 3164022975] = true := ok1289_2131C.down
private def ok1289_2137C : PLift (certOK3 1289 [2137, 2210, 12123, 68634, 1158, 96, 3172923165] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2137 : certOK3 1289 [2137, 2210, 12123, 68634, 1158, 96, 3172923165] = true := ok1289_2137C.down
private def ok1289_2141C : PLift (certOK3 1289 [2141, 2209, 12100, 68250, 1158, 96, 3178856625] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2141 : certOK3 1289 [2141, 2209, 12100, 68250, 1158, 96, 3178856625] = true := ok1289_2141C.down
private def ok1289_2143C : PLift (certOK3 1289 [2143, 2208, 12089, 68059, 1158, 96, 3181823355] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2143 : certOK3 1289 [2143, 2208, 12089, 68059, 1158, 96, 3181823355] = true := ok1289_2143C.down
private def ok1289_2153C : PLift (certOK3 1289 [2153, 2205, 12032, 67116, 1158, 96, 3196657005] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2153 : certOK3 1289 [2153, 2205, 12032, 67116, 1158, 96, 3196657005] = true := ok1289_2153C.down
private def ok1289_2161C : PLift (certOK3 1289 [2161, 2202, 11988, 66374, 1158, 96, 3208523925] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2161 : certOK3 1289 [2161, 2202, 11988, 66374, 1158, 96, 3208523925] = true := ok1289_2161C.down
private def ok1289_2179C : PLift (certOK3 1289 [2179, 2196, 11889, 64744, 1158, 96, 3235224495] = true) := ⟨by decide +kernel⟩
private lemma ok1289_2179 : certOK3 1289 [2179, 2196, 11889, 64744, 1158, 96, 3235224495] = true := ok1289_2179C.down

private def window1289C : PLift (windowOK4 1289 1291 2190 [1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1289 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] (1289 + 2) 4 (10^21) := by
  refine linkG4 window1289C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1289_1291, boxG3 ok1289_1297, boxG3 ok1289_1301, boxG3 ok1289_1303, boxG3E ok1289_1307 eq1289_1307, boxG3 ok1289_1319, boxG3 ok1289_1321, boxG3 ok1289_1327, boxG3 ok1289_1361, boxG3E ok1289_1367 eq1289_1367, boxG3 ok1289_1373, boxG3 ok1289_1381, boxG3 ok1289_1399, boxG3 ok1289_1409, boxG3 ok1289_1423, boxG3 ok1289_1427, boxG3 ok1289_1429, boxG3 ok1289_1433, boxG3 ok1289_1439, boxG3 ok1289_1447, boxG3 ok1289_1451, boxG3 ok1289_1453, boxG3 ok1289_1459, boxG3 ok1289_1471, boxG3 ok1289_1481, boxG3 ok1289_1483, boxG3 ok1289_1487, boxG3 ok1289_1489, boxG3 ok1289_1493, boxG3 ok1289_1499, boxG3 ok1289_1511, boxG3 ok1289_1523, boxG3 ok1289_1531, boxG3 ok1289_1543, boxG3 ok1289_1549, boxG3 ok1289_1553, boxG3 ok1289_1559, boxG3 ok1289_1567, boxG3 ok1289_1571, boxG3 ok1289_1579, boxG3 ok1289_1583, boxG3 ok1289_1597, boxG3 ok1289_1601, boxG3 ok1289_1607, boxG3 ok1289_1609, boxG3 ok1289_1613, boxG3 ok1289_1619, boxG3 ok1289_1621, boxG3 ok1289_1627, boxG3 ok1289_1637, boxG3 ok1289_1657, boxG3 ok1289_1663, boxG3 ok1289_1667, boxG3 ok1289_1669, boxG3 ok1289_1693, boxG3 ok1289_1697, boxG3 ok1289_1699, boxG3 ok1289_1709, boxG3 ok1289_1721, boxG3 ok1289_1723, boxG3 ok1289_1733, boxG3 ok1289_1741, boxG3 ok1289_1747, boxG3 ok1289_1753, boxG3 ok1289_1759, boxG3 ok1289_1777, boxG3 ok1289_1783, boxG3 ok1289_1787, boxG3 ok1289_1789, boxG3 ok1289_1801, boxG3 ok1289_1811, boxG3 ok1289_1823, boxG3 ok1289_1831, boxG3 ok1289_1847, boxG3 ok1289_1861, boxG3 ok1289_1867, boxG3 ok1289_1871, boxG3 ok1289_1873, boxG3 ok1289_1877, boxG3 ok1289_1879, boxG3 ok1289_1889, boxG3 ok1289_1901, boxG3 ok1289_1907, boxG3 ok1289_1913, boxG3 ok1289_1931, boxG3 ok1289_1933, boxG3 ok1289_1949, boxG3 ok1289_1951, boxG3 ok1289_1973, boxG3 ok1289_1979, boxG3 ok1289_1987, boxG3 ok1289_1993, boxG3 ok1289_1997, boxG3 ok1289_1999, boxG3 ok1289_2003, boxG3 ok1289_2011, boxG3 ok1289_2017, boxG3 ok1289_2027, boxG3 ok1289_2029, boxG3 ok1289_2039, boxG3 ok1289_2053, boxG3 ok1289_2063, boxG3 ok1289_2069, boxG3 ok1289_2081, boxG3 ok1289_2083, boxG3 ok1289_2087, boxG3 ok1289_2089, boxG3 ok1289_2099, boxG3 ok1289_2111, boxG3 ok1289_2113, boxG3 ok1289_2129, boxG3 ok1289_2131, boxG3 ok1289_2137, boxG3 ok1289_2141, boxG3 ok1289_2143, boxG3 ok1289_2153, boxG3 ok1289_2161, boxG3 ok1289_2179]

private def ok1291_1297C : PLift (certOK3 1291 [1297, 2844, 19952, 305961, 3746, 312, 1929881679] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1297 : certOK3 1291 [1297, 2844, 19952, 305961, 3746, 312, 1929881679] = true := ok1291_1297C.down
private def ok1291_1301C : PLift (certOK3 1291 [1301, 2837, 19891, 303152, 3750, 312, 1935824331] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1301 : certOK3 1291 [1301, 2837, 19891, 303152, 3750, 312, 1935824331] = true := ok1291_1301C.down
private def ok1291_1303C : PLift (certOK3 1291 [1303, 2834, 19860, 301760, 3752, 313, 1938795657] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1303 : certOK3 1291 [1303, 2834, 19860, 301760, 3752, 313, 1938795657] = true := ok1291_1303C.down
private def eq1291_1307_0C : PLift ([2593].all (fun x =>
    eqXPQ (2304 * (1291 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1291 * 1307) * x) 19799 3750 x) = true) := ⟨by decide +kernel⟩
private lemma eq1291_1307 : ∀ xs ∈ [[2593]], xs.all (fun x =>
    eqXPQ (2304 * (1291 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1291 * 1307) * x) 19799 3750 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1291_1307_0C.down]
private def ok1291_1307C : PLift (certOK3E 1291 3750 [[2593]] [1307, 2828, 19799, 299002, 3756, 313, 1944738309, 3750] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1307 : certOK3E 1291 3750 [[2593]] [1307, 2828, 19799, 299002, 3756, 313, 1944738309, 3750] = true := ok1291_1307C.down
private def ok1291_1319C : PLift (certOK3 1291 [1319, 2809, 19619, 290928, 3768, 314, 1962566265] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1319 : certOK3 1291 [1319, 2809, 19619, 290928, 3768, 314, 1962566265] = true := ok1291_1319C.down
private def ok1291_1321C : PLift (certOK3 1291 [1321, 2806, 19590, 289610, 3770, 314, 1965537591] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1321 : certOK3 1291 [1321, 2806, 19590, 289610, 3770, 314, 1965537591] = true := ok1291_1321C.down
private def ok1291_1327C : PLift (certOK3 1291 [1327, 2797, 19501, 285705, 3776, 315, 1974451569] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1327 : certOK3 1291 [1327, 2797, 19501, 285705, 3776, 315, 1974451569] = true := ok1291_1327C.down
private def ok1291_1361C : PLift (certOK3 1291 [1361, 2749, 19014, 264854, 3810, 317, 2024964111] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1361 : certOK3 1291 [1361, 2749, 19014, 264854, 3810, 317, 2024964111] = true := ok1291_1361C.down
private def eq1291_1367_0C : PLift ([2657, 2659, 2663].all (fun x =>
    eqXPQ (2304 * (1291 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1291 * 1367) * x) 18931 3810 x) = true) := ⟨by decide +kernel⟩
private lemma eq1291_1367 : ∀ xs ∈ [[2657, 2659, 2663]], xs.all (fun x =>
    eqXPQ (2304 * (1291 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1291 * 1367) * x) 18931 3810 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1291_1367_0C.down]
private def ok1291_1367C : PLift (certOK3E 1291 3810 [[2657, 2659, 2663]] [1367, 2741, 18931, 261387, 3816, 318, 2033878089, 3810] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1367 : certOK3E 1291 3810 [[2657, 2659, 2663]] [1367, 2741, 18931, 261387, 3816, 318, 2033878089, 3810] = true := ok1291_1367C.down
private def ok1291_1373C : PLift (certOK3 1291 [1373, 2733, 18848, 257980, 3822, 318, 2042792067] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1373 : certOK3 1291 [1373, 2733, 18848, 257980, 3822, 318, 2042792067] = true := ok1291_1373C.down
private def eq1291_1381_0C : PLift ([2671].all (fun x =>
    eqXPQ (2304 * (1291 + 1) * (1381 + 1) * (x + 1)) (2 * (1155 * 1291 * 1381) * x) 18739 3822 x) = true) := ⟨by decide +kernel⟩
private lemma eq1291_1381 : ∀ xs ∈ [[2671]], xs.all (fun x =>
    eqXPQ (2304 * (1291 + 1) * (1381 + 1) * (x + 1)) (2 * (1155 * 1291 * 1381) * x) 18739 3822 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1291_1381_0C.down]
private def ok1291_1381C : PLift (certOK3E 1291 3822 [[2671]] [1381, 2723, 18739, 253529, 3830, 319, 2054677371, 3822] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1381 : certOK3E 1291 3822 [[2671]] [1381, 2723, 18739, 253529, 3830, 319, 2054677371, 3822] = true := ok1291_1381C.down
private def ok1291_1399C : PLift (certOK3 1291 [1399, 2700, 18498, 243882, 3848, 321, 2081419305] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1399 : certOK3 1291 [1399, 2700, 18498, 243882, 3848, 321, 2081419305] = true := ok1291_1399C.down
private def ok1291_1409C : PLift (certOK3 1291 [1409, 2687, 18367, 238733, 3858, 321, 2096275935] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1409 : certOK3 1291 [1409, 2687, 18367, 238733, 3858, 321, 2096275935] = true := ok1291_1409C.down
private def ok1291_1423C : PLift (certOK3 1291 [1423, 2671, 18186, 231766, 3872, 323, 2117075217] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1423 : certOK3 1291 [1423, 2671, 18186, 231766, 3872, 323, 2117075217] = true := ok1291_1423C.down
private def ok1291_1427C : PLift (certOK3 1291 [1427, 2666, 18136, 229825, 3876, 323, 2123017869] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1427 : certOK3 1291 [1427, 2666, 18136, 229825, 3876, 323, 2123017869] = true := ok1291_1427C.down
private def ok1291_1429C : PLift (certOK3 1291 [1429, 2664, 18110, 228863, 3873, 323, 2125989195] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1429 : certOK3 1291 [1429, 2664, 18110, 228863, 3873, 323, 2125989195] = true := ok1291_1429C.down
private def ok1291_1433C : PLift (certOK3 1291 [1433, 2659, 18060, 226954, 3876, 323, 2131931847] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1433 : certOK3 1291 [1433, 2659, 18060, 226954, 3876, 323, 2131931847] = true := ok1291_1433C.down
private def ok1291_1439C : PLift (certOK3 1291 [1439, 2652, 17984, 224131, 1158, 96, 2140845825] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1439 : certOK3 1291 [1439, 2652, 17984, 224131, 1158, 96, 2140845825] = true := ok1291_1439C.down
private def ok1291_1447C : PLift (certOK3 1291 [1447, 2643, 17885, 220439, 1158, 96, 2152731129] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1447 : certOK3 1291 [1447, 2643, 17885, 220439, 1158, 96, 2152731129] = true := ok1291_1447C.down
private def ok1291_1451C : PLift (certOK3 1291 [1451, 2639, 17836, 218623, 1158, 96, 2158673781] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1451 : certOK3 1291 [1451, 2639, 17836, 218623, 1158, 96, 2158673781] = true := ok1291_1451C.down
private def ok1291_1453C : PLift (certOK3 1291 [1453, 2637, 17811, 217723, 1158, 96, 2161645107] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1453 : certOK3 1291 [1453, 2637, 17811, 217723, 1158, 96, 2161645107] = true := ok1291_1453C.down
private def ok1291_1459C : PLift (certOK3 1291 [1459, 2630, 17738, 215052, 1158, 96, 2170559085] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1459 : certOK3 1291 [1459, 2630, 17738, 215052, 1158, 96, 2170559085] = true := ok1291_1459C.down
private def ok1291_1471C : PLift (certOK3 1291 [1471, 2617, 17593, 209839, 1158, 96, 2188387041] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1471 : certOK3 1291 [1471, 2617, 17593, 209839, 1158, 96, 2188387041] = true := ok1291_1471C.down
private def ok1291_1481C : PLift (certOK3 1291 [1481, 2607, 17475, 205622, 1158, 96, 2203243671] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1481 : certOK3 1291 [1481, 2607, 17475, 205622, 1158, 96, 2203243671] = true := ok1291_1481C.down
private def ok1291_1483C : PLift (certOK3 1291 [1483, 2605, 17451, 204793, 1158, 96, 2206214997] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1483 : certOK3 1291 [1483, 2605, 17451, 204793, 1158, 96, 2206214997] = true := ok1291_1483C.down
private def ok1291_1487C : PLift (certOK3 1291 [1487, 2601, 17404, 203147, 1158, 96, 2212157649] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1487 : certOK3 1291 [1487, 2601, 17404, 203147, 1158, 96, 2212157649] = true := ok1291_1487C.down
private def ok1291_1489C : PLift (certOK3 1291 [1489, 2598, 17381, 202330, 1158, 96, 2215128975] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1489 : certOK3 1291 [1489, 2598, 17381, 202330, 1158, 96, 2215128975] = true := ok1291_1489C.down
private def ok1291_1493C : PLift (certOK3 1291 [1493, 2594, 17334, 200710, 1158, 96, 2221071627] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1493 : certOK3 1291 [1493, 2594, 17334, 200710, 1158, 96, 2221071627] = true := ok1291_1493C.down
private def ok1291_1499C : PLift (certOK3 1291 [1499, 2588, 17265, 198313, 1158, 96, 2229985605] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1499 : certOK3 1291 [1499, 2588, 17265, 198313, 1158, 96, 2229985605] = true := ok1291_1499C.down
private def ok1291_1511C : PLift (certOK3 1291 [1511, 2577, 17128, 193632, 1158, 96, 2247813561] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1511 : certOK3 1291 [1511, 2577, 17128, 193632, 1158, 96, 2247813561] = true := ok1291_1511C.down
private def ok1291_1523C : PLift (certOK3 1291 [1523, 2565, 16993, 189097, 1158, 96, 2265641517] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1523 : certOK3 1291 [1523, 2565, 16993, 189097, 1158, 96, 2265641517] = true := ok1291_1523C.down
private def ok1291_1531C : PLift (certOK3 1291 [1531, 2558, 16904, 186152, 1158, 96, 2277526821] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1531 : certOK3 1291 [1531, 2558, 16904, 186152, 1158, 96, 2277526821] = true := ok1291_1531C.down
private def ok1291_1543C : PLift (certOK3 1291 [1543, 2547, 16773, 181848, 1158, 96, 2295354777] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1543 : certOK3 1291 [1543, 2547, 16773, 181848, 1158, 96, 2295354777] = true := ok1291_1543C.down
private def ok1291_1549C : PLift (certOK3 1291 [1549, 2541, 16708, 179746, 1158, 96, 2304268755] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1549 : certOK3 1291 [1549, 2541, 16708, 179746, 1158, 96, 2304268755] = true := ok1291_1549C.down
private def ok1291_1553C : PLift (certOK3 1291 [1553, 2538, 16665, 178362, 1158, 96, 2310211407] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1553 : certOK3 1291 [1553, 2538, 16665, 178362, 1158, 96, 2310211407] = true := ok1291_1553C.down
private def ok1291_1559C : PLift (certOK3 1291 [1559, 2532, 16601, 176313, 1158, 96, 2319125385] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1559 : certOK3 1291 [1559, 2532, 16601, 176313, 1158, 96, 2319125385] = true := ok1291_1559C.down
private def ok1291_1567C : PLift (certOK3 1291 [1567, 2525, 16516, 173630, 1158, 96, 2331010689] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1567 : certOK3 1291 [1567, 2525, 16516, 173630, 1158, 96, 2331010689] = true := ok1291_1567C.down
private def ok1291_1571C : PLift (certOK3 1291 [1571, 2522, 16474, 172309, 1158, 96, 2336953341] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1571 : certOK3 1291 [1571, 2522, 16474, 172309, 1158, 96, 2336953341] = true := ok1291_1571C.down
private def ok1291_1579C : PLift (certOK3 1291 [1579, 2515, 16391, 169706, 1158, 96, 2348838645] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1579 : certOK3 1291 [1579, 2515, 16391, 169706, 1158, 96, 2348838645] = true := ok1291_1579C.down
private def ok1291_1583C : PLift (certOK3 1291 [1583, 2512, 16349, 168425, 1158, 96, 2354781297] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1583 : certOK3 1291 [1583, 2512, 16349, 168425, 1158, 96, 2354781297] = true := ok1291_1583C.down
private def ok1291_1597C : PLift (certOK3 1291 [1597, 2500, 16206, 164039, 1158, 96, 2375580579] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1597 : certOK3 1291 [1597, 2500, 16206, 164039, 1158, 96, 2375580579] = true := ok1291_1597C.down
private def ok1291_1601C : PLift (certOK3 1291 [1601, 2497, 16166, 162815, 1158, 96, 2381523231] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1601 : certOK3 1291 [1601, 2497, 16166, 162815, 1158, 96, 2381523231] = true := ok1291_1601C.down
private def ok1291_1607C : PLift (certOK3 1291 [1607, 2492, 16105, 161000, 1158, 96, 2390437209] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1607 : certOK3 1291 [1607, 2492, 16105, 161000, 1158, 96, 2390437209] = true := ok1291_1607C.down
private def ok1291_1609C : PLift (certOK3 1291 [1609, 2490, 16085, 160401, 1158, 96, 2393408535] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1609 : certOK3 1291 [1609, 2490, 16085, 160401, 1158, 96, 2393408535] = true := ok1291_1609C.down
private def ok1291_1613C : PLift (certOK3 1291 [1613, 2487, 16046, 159212, 1158, 96, 2399351187] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1613 : certOK3 1291 [1613, 2487, 16046, 159212, 1158, 96, 2399351187] = true := ok1291_1613C.down
private def ok1291_1619C : PLift (certOK3 1291 [1619, 2482, 15986, 157451, 1158, 96, 2408265165] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1619 : certOK3 1291 [1619, 2482, 15986, 157451, 1158, 96, 2408265165] = true := ok1291_1619C.down
private def ok1291_1621C : PLift (certOK3 1291 [1621, 2481, 15966, 156869, 1158, 96, 2411236491] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1621 : certOK3 1291 [1621, 2481, 15966, 156869, 1158, 96, 2411236491] = true := ok1291_1621C.down
private def ok1291_1627C : PLift (certOK3 1291 [1627, 2476, 15908, 155142, 1158, 96, 2420150469] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1627 : certOK3 1291 [1627, 2476, 15908, 155142, 1158, 96, 2420150469] = true := ok1291_1627C.down
private def ok1291_1637C : PLift (certOK3 1291 [1637, 2468, 15811, 152320, 1158, 96, 2435007099] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1637 : certOK3 1291 [1637, 2468, 15811, 152320, 1158, 96, 2435007099] = true := ok1291_1637C.down
private def ok1291_1657C : PLift (certOK3 1291 [1657, 2454, 15620, 146877, 1158, 96, 2464720359] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1657 : certOK3 1291 [1657, 2454, 15620, 146877, 1158, 96, 2464720359] = true := ok1291_1657C.down
private def ok1291_1663C : PLift (certOK3 1291 [1663, 2449, 15563, 145295, 1158, 96, 2473634337] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1663 : certOK3 1291 [1663, 2449, 15563, 145295, 1158, 96, 2473634337] = true := ok1291_1663C.down
private def ok1291_1667C : PLift (certOK3 1291 [1667, 2446, 15526, 144253, 1158, 96, 2479576989] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1667 : certOK3 1291 [1667, 2446, 15526, 144253, 1158, 96, 2479576989] = true := ok1291_1667C.down
private def ok1291_1669C : PLift (certOK3 1291 [1669, 2445, 15508, 143736, 1158, 96, 2482548315] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1669 : certOK3 1291 [1669, 2445, 15508, 143736, 1158, 96, 2482548315] = true := ok1291_1669C.down
private def ok1291_1693C : PLift (certOK3 1291 [1693, 2428, 15288, 137716, 1158, 96, 2518204227] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1693 : certOK3 1291 [1693, 2428, 15288, 137716, 1158, 96, 2518204227] = true := ok1291_1693C.down
private def ok1291_1697C : PLift (certOK3 1291 [1697, 2425, 15252, 136746, 1158, 96, 2524146879] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1697 : certOK3 1291 [1697, 2425, 15252, 136746, 1158, 96, 2524146879] = true := ok1291_1697C.down
private def ok1291_1699C : PLift (certOK3 1291 [1699, 2424, 15234, 136264, 1158, 96, 2527118205] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1699 : certOK3 1291 [1699, 2424, 15234, 136264, 1158, 96, 2527118205] = true := ok1291_1699C.down
private def ok1291_1709C : PLift (certOK3 1291 [1709, 2417, 15145, 133889, 1158, 96, 2541974835] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1709 : certOK3 1291 [1709, 2417, 15145, 133889, 1158, 96, 2541974835] = true := ok1291_1709C.down
private def ok1291_1721C : PLift (certOK3 1291 [1721, 2409, 15039, 131111, 1158, 96, 2559802791] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1721 : certOK3 1291 [1721, 2409, 15039, 131111, 1158, 96, 2559802791] = true := ok1291_1721C.down
private def ok1291_1723C : PLift (certOK3 1291 [1723, 2408, 15022, 130655, 1158, 96, 2562774117] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1723 : certOK3 1291 [1723, 2408, 15022, 130655, 1158, 96, 2562774117] = true := ok1291_1723C.down
private def ok1291_1733C : PLift (certOK3 1291 [1733, 2402, 14935, 128409, 1158, 96, 2577630747] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1733 : certOK3 1291 [1733, 2402, 14935, 128409, 1158, 96, 2577630747] = true := ok1291_1733C.down
private def ok1291_1741C : PLift (certOK3 1291 [1741, 2396, 14867, 126649, 1158, 96, 2589516051] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1741 : certOK3 1291 [1741, 2396, 14867, 126649, 1158, 96, 2589516051] = true := ok1291_1741C.down
private def ok1291_1747C : PLift (certOK3 1291 [1747, 2393, 14816, 125350, 1158, 96, 2598430029] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1747 : certOK3 1291 [1747, 2393, 14816, 125350, 1158, 96, 2598430029] = true := ok1291_1747C.down
private def ok1291_1753C : PLift (certOK3 1291 [1753, 2389, 14765, 124069, 1158, 96, 2607344007] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1753 : certOK3 1291 [1753, 2389, 14765, 124069, 1158, 96, 2607344007] = true := ok1291_1753C.down
private def ok1291_1759C : PLift (certOK3 1291 [1759, 2385, 14715, 122805, 1158, 96, 2616257985] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1759 : certOK3 1291 [1759, 2385, 14715, 122805, 1158, 96, 2616257985] = true := ok1291_1759C.down
private def ok1291_1777C : PLift (certOK3 1291 [1777, 2374, 14566, 119115, 1158, 96, 2642999919] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1777 : certOK3 1291 [1777, 2374, 14566, 119115, 1158, 96, 2642999919] = true := ok1291_1777C.down
private def ok1291_1783C : PLift (certOK3 1291 [1783, 2371, 14517, 117918, 1158, 96, 2651913897] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1783 : certOK3 1291 [1783, 2371, 14517, 117918, 1158, 96, 2651913897] = true := ok1291_1783C.down
private def ok1291_1787C : PLift (certOK3 1291 [1787, 2368, 14484, 117129, 1158, 96, 2657856549] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1787 : certOK3 1291 [1787, 2368, 14484, 117129, 1158, 96, 2657856549] = true := ok1291_1787C.down
private def ok1291_1789C : PLift (certOK3 1291 [1789, 2367, 14468, 116737, 1158, 96, 2660827875] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1789 : certOK3 1291 [1789, 2367, 14468, 116737, 1158, 96, 2660827875] = true := ok1291_1789C.down
private def ok1291_1801C : PLift (certOK3 1291 [1801, 2360, 14372, 114421, 1158, 96, 2678655831] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1801 : certOK3 1291 [1801, 2360, 14372, 114421, 1158, 96, 2678655831] = true := ok1291_1801C.down
private def ok1291_1811C : PLift (certOK3 1291 [1811, 2355, 14292, 112538, 1158, 96, 2693512461] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1811 : certOK3 1291 [1811, 2355, 14292, 112538, 1158, 96, 2693512461] = true := ok1291_1811C.down
private def ok1291_1823C : PLift (certOK3 1291 [1823, 2348, 14198, 110333, 1158, 96, 2711340417] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1823 : certOK3 1291 [1823, 2348, 14198, 110333, 1158, 96, 2711340417] = true := ok1291_1823C.down
private def ok1291_1831C : PLift (certOK3 1291 [1831, 2344, 14136, 108895, 1158, 96, 2723225721] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1831 : certOK3 1291 [1831, 2344, 14136, 108895, 1158, 96, 2723225721] = true := ok1291_1831C.down
private def ok1291_1847C : PLift (certOK3 1291 [1847, 2335, 14014, 106092, 1158, 96, 2746996329] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1847 : certOK3 1291 [1847, 2335, 14014, 106092, 1158, 96, 2746996329] = true := ok1291_1847C.down
private def ok1291_1861C : PLift (certOK3 1291 [1861, 2327, 13909, 103718, 1158, 96, 2767795611] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1861 : certOK3 1291 [1861, 2327, 13909, 103718, 1158, 96, 2767795611] = true := ok1291_1861C.down
private def ok1291_1867C : PLift (certOK3 1291 [1867, 2324, 13864, 102723, 1158, 96, 2776709589] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1867 : certOK3 1291 [1867, 2324, 13864, 102723, 1158, 96, 2776709589] = true := ok1291_1867C.down
private def ok1291_1871C : PLift (certOK3 1291 [1871, 2322, 13834, 102066, 1158, 96, 2782652241] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1871 : certOK3 1291 [1871, 2322, 13834, 102066, 1158, 96, 2782652241] = true := ok1291_1871C.down
private def ok1291_1873C : PLift (certOK3 1291 [1873, 2321, 13819, 101740, 1158, 96, 2785623567] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1873 : certOK3 1291 [1873, 2321, 13819, 101740, 1158, 96, 2785623567] = true := ok1291_1873C.down
private def ok1291_1877C : PLift (certOK3 1291 [1877, 2319, 13790, 101091, 1158, 96, 2791566219] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1877 : certOK3 1291 [1877, 2319, 13790, 101091, 1158, 96, 2791566219] = true := ok1291_1877C.down
private def ok1291_1879C : PLift (certOK3 1291 [1879, 2318, 13775, 100769, 1158, 96, 2794537545] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1879 : certOK3 1291 [1879, 2318, 13775, 100769, 1158, 96, 2794537545] = true := ok1291_1879C.down
private def ok1291_1889C : PLift (certOK3 1291 [1889, 2313, 13703, 99179, 1158, 96, 2809394175] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1889 : certOK3 1291 [1889, 2313, 13703, 99179, 1158, 96, 2809394175] = true := ok1291_1889C.down
private def ok1291_1901C : PLift (certOK3 1291 [1901, 2307, 13616, 97315, 1158, 96, 2827222131] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1901 : certOK3 1291 [1901, 2307, 13616, 97315, 1158, 96, 2827222131] = true := ok1291_1901C.down
private def ok1291_1907C : PLift (certOK3 1291 [1907, 2304, 13573, 96400, 1158, 96, 2836136109] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1907 : certOK3 1291 [1907, 2304, 13573, 96400, 1158, 96, 2836136109] = true := ok1291_1907C.down
private def ok1291_1913C : PLift (certOK3 1291 [1913, 2301, 13531, 95497, 1158, 96, 2845050087] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1913 : certOK3 1291 [1913, 2301, 13531, 95497, 1158, 96, 2845050087] = true := ok1291_1913C.down
private def ok1291_1931C : PLift (certOK3 1291 [1931, 2293, 13405, 92854, 1158, 96, 2871792021] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1931 : certOK3 1291 [1931, 2293, 13405, 92854, 1158, 96, 2871792021] = true := ok1291_1931C.down
private def ok1291_1933C : PLift (certOK3 1291 [1933, 2292, 13391, 92566, 1158, 96, 2874763347] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1933 : certOK3 1291 [1933, 2292, 13391, 92566, 1158, 96, 2874763347] = true := ok1291_1933C.down
private def ok1291_1949C : PLift (certOK3 1291 [1949, 2284, 13281, 90307, 1158, 96, 2898533955] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1949 : certOK3 1291 [1949, 2284, 13281, 90307, 1158, 96, 2898533955] = true := ok1291_1949C.down
private def ok1291_1951C : PLift (certOK3 1291 [1951, 2283, 13267, 90030, 1158, 96, 2901505281] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1951 : certOK3 1291 [1951, 2283, 13267, 90030, 1158, 96, 2901505281] = true := ok1291_1951C.down
private def ok1291_1973C : PLift (certOK3 1291 [1973, 2274, 13119, 87055, 1158, 96, 2934189867] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1973 : certOK3 1291 [1973, 2274, 13119, 87055, 1158, 96, 2934189867] = true := ok1291_1973C.down
private def ok1291_1979C : PLift (certOK3 1291 [1979, 2271, 13080, 86266, 1158, 96, 2943103845] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1979 : certOK3 1291 [1979, 2271, 13080, 86266, 1158, 96, 2943103845] = true := ok1291_1979C.down
private def ok1291_1987C : PLift (certOK3 1291 [1987, 2267, 13027, 85230, 1158, 96, 2954989149] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1987 : certOK3 1291 [1987, 2267, 13027, 85230, 1158, 96, 2954989149] = true := ok1291_1987C.down
private def ok1291_1993C : PLift (certOK3 1291 [1993, 2265, 12988, 84463, 1158, 96, 2963903127] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1993 : certOK3 1291 [1993, 2265, 12988, 84463, 1158, 96, 2963903127] = true := ok1291_1993C.down
private def ok1291_1997C : PLift (certOK3 1291 [1997, 2263, 12962, 83957, 1158, 96, 2969845779] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1997 : certOK3 1291 [1997, 2263, 12962, 83957, 1158, 96, 2969845779] = true := ok1291_1997C.down
private def ok1291_1999C : PLift (certOK3 1291 [1999, 2262, 12949, 83705, 1158, 96, 2972817105] = true) := ⟨by decide +kernel⟩
private lemma ok1291_1999 : certOK3 1291 [1999, 2262, 12949, 83705, 1158, 96, 2972817105] = true := ok1291_1999C.down
private def ok1291_2003C : PLift (certOK3 1291 [2003, 2261, 12923, 83205, 1158, 96, 2978759757] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2003 : certOK3 1291 [2003, 2261, 12923, 83205, 1158, 96, 2978759757] = true := ok1291_2003C.down
private def ok1291_2011C : PLift (certOK3 1291 [2011, 2257, 12872, 82217, 1158, 96, 2990645061] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2011 : certOK3 1291 [2011, 2257, 12872, 82217, 1158, 96, 2990645061] = true := ok1291_2011C.down
private def ok1291_2017C : PLift (certOK3 1291 [2017, 2255, 12833, 81487, 1158, 96, 2999559039] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2017 : certOK3 1291 [2017, 2255, 12833, 81487, 1158, 96, 2999559039] = true := ok1291_2017C.down
private def ok1291_2027C : PLift (certOK3 1291 [2027, 2251, 12770, 80288, 1158, 96, 3014415669] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2027 : certOK3 1291 [2027, 2251, 12770, 80288, 1158, 96, 3014415669] = true := ok1291_2027C.down
private def ok1291_2029C : PLift (certOK3 1291 [2029, 2250, 12758, 80051, 1158, 96, 3017386995] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2029 : certOK3 1291 [2029, 2250, 12758, 80051, 1158, 96, 3017386995] = true := ok1291_2029C.down
private def ok1291_2039C : PLift (certOK3 1291 [2039, 2246, 12695, 78880, 1158, 96, 3032243625] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2039 : certOK3 1291 [2039, 2246, 12695, 78880, 1158, 96, 3032243625] = true := ok1291_2039C.down
private def ok1291_2053C : PLift (certOK3 1291 [2053, 2240, 12608, 77279, 1158, 96, 3053042907] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2053 : certOK3 1291 [2053, 2240, 12608, 77279, 1158, 96, 3053042907] = true := ok1291_2053C.down
private def ok1291_2063C : PLift (certOK3 1291 [2063, 2236, 12547, 76161, 1158, 96, 3067899537] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2063 : certOK3 1291 [2063, 2236, 12547, 76161, 1158, 96, 3067899537] = true := ok1291_2063C.down
private def ok1291_2069C : PLift (certOK3 1291 [2069, 2234, 12511, 75501, 1158, 96, 3076813515] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2069 : certOK3 1291 [2069, 2234, 12511, 75501, 1158, 96, 3076813515] = true := ok1291_2069C.down
private def ok1291_2081C : PLift (certOK3 1291 [2081, 2229, 12439, 74204, 1158, 96, 3094641471] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2081 : certOK3 1291 [2081, 2229, 12439, 74204, 1158, 96, 3094641471] = true := ok1291_2081C.down
private def ok1291_2083C : PLift (certOK3 1291 [2083, 2228, 12427, 73991, 1158, 96, 3097612797] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2083 : certOK3 1291 [2083, 2228, 12427, 73991, 1158, 96, 3097612797] = true := ok1291_2083C.down
private def ok1291_2087C : PLift (certOK3 1291 [2087, 2227, 12403, 73566, 1158, 96, 3103555449] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2087 : certOK3 1291 [2087, 2227, 12403, 73566, 1158, 96, 3103555449] = true := ok1291_2087C.down
private def ok1291_2089C : PLift (certOK3 1291 [2089, 2226, 12391, 73356, 1158, 96, 3106526775] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2089 : certOK3 1291 [2089, 2226, 12391, 73356, 1158, 96, 3106526775] = true := ok1291_2089C.down
private def ok1291_2099C : PLift (certOK3 1291 [2099, 2222, 12332, 72313, 1158, 96, 3121383405] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2099 : certOK3 1291 [2099, 2222, 12332, 72313, 1158, 96, 3121383405] = true := ok1291_2099C.down
private def ok1291_2111C : PLift (certOK3 1291 [2111, 2218, 12262, 71088, 1158, 96, 3139211361] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2111 : certOK3 1291 [2111, 2218, 12262, 71088, 1158, 96, 3139211361] = true := ok1291_2111C.down
private def ok1291_2113C : PLift (certOK3 1291 [2113, 2217, 12251, 70887, 1158, 96, 3142182687] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2113 : certOK3 1291 [2113, 2217, 12251, 70887, 1158, 96, 3142182687] = true := ok1291_2113C.down
private def ok1291_2129C : PLift (certOK3 1291 [2129, 2211, 12159, 69302, 1158, 96, 3165953295] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2129 : certOK3 1291 [2129, 2211, 12159, 69302, 1158, 96, 3165953295] = true := ok1291_2129C.down
private def ok1291_2131C : PLift (certOK3 1291 [2131, 2211, 12147, 69107, 1158, 96, 3168924621] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2131 : certOK3 1291 [2131, 2211, 12147, 69107, 1158, 96, 3168924621] = true := ok1291_2131C.down
private def ok1291_2137C : PLift (certOK3 1291 [2137, 2208, 12113, 68527, 1158, 96, 3177838599] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2137 : certOK3 1291 [2137, 2208, 12113, 68527, 1158, 96, 3177838599] = true := ok1291_2137C.down
private def ok1291_2141C : PLift (certOK3 1291 [2141, 2207, 12091, 68144, 1158, 96, 3183781251] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2141 : certOK3 1291 [2141, 2207, 12091, 68144, 1158, 96, 3183781251] = true := ok1291_2141C.down
private def ok1291_2143C : PLift (certOK3 1291 [2143, 2206, 12079, 67954, 1158, 96, 3186752577] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2143 : certOK3 1291 [2143, 2206, 12079, 67954, 1158, 96, 3186752577] = true := ok1291_2143C.down
private def ok1291_2153C : PLift (certOK3 1291 [2153, 2203, 12023, 67012, 1158, 96, 3201609207] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2153 : certOK3 1291 [2153, 2203, 12023, 67012, 1158, 96, 3201609207] = true := ok1291_2153C.down
private def ok1291_2161C : PLift (certOK3 1291 [2161, 2200, 11979, 66271, 1158, 96, 3213494511] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2161 : certOK3 1291 [2161, 2200, 11979, 66271, 1158, 96, 3213494511] = true := ok1291_2161C.down
private def ok1291_2179C : PLift (certOK3 1291 [2179, 2194, 11880, 64644, 1158, 96, 3240236445] = true) := ⟨by decide +kernel⟩
private lemma ok1291_2179 : certOK3 1291 [2179, 2194, 11880, 64644, 1158, 96, 3240236445] = true := ok1291_2179C.down

private def window1291C : PLift (windowOK4 1291 1293 2189 [1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1291 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false)] (1291 + 2) 4 (10^21) := by
  refine linkG4 window1291C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1291_1297, boxG3 ok1291_1301, boxG3 ok1291_1303, boxG3E ok1291_1307 eq1291_1307, boxG3 ok1291_1319, boxG3 ok1291_1321, boxG3 ok1291_1327, boxG3 ok1291_1361, boxG3E ok1291_1367 eq1291_1367, boxG3 ok1291_1373, boxG3E ok1291_1381 eq1291_1381, boxG3 ok1291_1399, boxG3 ok1291_1409, boxG3 ok1291_1423, boxG3 ok1291_1427, boxG3 ok1291_1429, boxG3 ok1291_1433, boxG3 ok1291_1439, boxG3 ok1291_1447, boxG3 ok1291_1451, boxG3 ok1291_1453, boxG3 ok1291_1459, boxG3 ok1291_1471, boxG3 ok1291_1481, boxG3 ok1291_1483, boxG3 ok1291_1487, boxG3 ok1291_1489, boxG3 ok1291_1493, boxG3 ok1291_1499, boxG3 ok1291_1511, boxG3 ok1291_1523, boxG3 ok1291_1531, boxG3 ok1291_1543, boxG3 ok1291_1549, boxG3 ok1291_1553, boxG3 ok1291_1559, boxG3 ok1291_1567, boxG3 ok1291_1571, boxG3 ok1291_1579, boxG3 ok1291_1583, boxG3 ok1291_1597, boxG3 ok1291_1601, boxG3 ok1291_1607, boxG3 ok1291_1609, boxG3 ok1291_1613, boxG3 ok1291_1619, boxG3 ok1291_1621, boxG3 ok1291_1627, boxG3 ok1291_1637, boxG3 ok1291_1657, boxG3 ok1291_1663, boxG3 ok1291_1667, boxG3 ok1291_1669, boxG3 ok1291_1693, boxG3 ok1291_1697, boxG3 ok1291_1699, boxG3 ok1291_1709, boxG3 ok1291_1721, boxG3 ok1291_1723, boxG3 ok1291_1733, boxG3 ok1291_1741, boxG3 ok1291_1747, boxG3 ok1291_1753, boxG3 ok1291_1759, boxG3 ok1291_1777, boxG3 ok1291_1783, boxG3 ok1291_1787, boxG3 ok1291_1789, boxG3 ok1291_1801, boxG3 ok1291_1811, boxG3 ok1291_1823, boxG3 ok1291_1831, boxG3 ok1291_1847, boxG3 ok1291_1861, boxG3 ok1291_1867, boxG3 ok1291_1871, boxG3 ok1291_1873, boxG3 ok1291_1877, boxG3 ok1291_1879, boxG3 ok1291_1889, boxG3 ok1291_1901, boxG3 ok1291_1907, boxG3 ok1291_1913, boxG3 ok1291_1931, boxG3 ok1291_1933, boxG3 ok1291_1949, boxG3 ok1291_1951, boxG3 ok1291_1973, boxG3 ok1291_1979, boxG3 ok1291_1987, boxG3 ok1291_1993, boxG3 ok1291_1997, boxG3 ok1291_1999, boxG3 ok1291_2003, boxG3 ok1291_2011, boxG3 ok1291_2017, boxG3 ok1291_2027, boxG3 ok1291_2029, boxG3 ok1291_2039, boxG3 ok1291_2053, boxG3 ok1291_2063, boxG3 ok1291_2069, boxG3 ok1291_2081, boxG3 ok1291_2083, boxG3 ok1291_2087, boxG3 ok1291_2089, boxG3 ok1291_2099, boxG3 ok1291_2111, boxG3 ok1291_2113, boxG3 ok1291_2129, boxG3 ok1291_2131, boxG3 ok1291_2137, boxG3 ok1291_2141, boxG3 ok1291_2143, boxG3 ok1291_2153, boxG3 ok1291_2161, boxG3 ok1291_2179]

private def ok1297_1301C : PLift (certOK3 1297 [1301, 2828, 19844, 301749, 3756, 313, 1944807249] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1301 : certOK3 1297 [1301, 2828, 19844, 301749, 3756, 313, 1944807249] = true := ok1297_1301C.down
private def ok1297_1303C : PLift (certOK3 1297 [1303, 2825, 19814, 300364, 3758, 313, 1947792363] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1303 : certOK3 1297 [1303, 2825, 19814, 300364, 3758, 313, 1947792363] = true := ok1297_1303C.down
private def ok1297_1307C : PLift (certOK3 1297 [1307, 2818, 19753, 297619, 3762, 313, 1953762591] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1307 : certOK3 1297 [1307, 2818, 19753, 297619, 3762, 313, 1953762591] = true := ok1297_1307C.down
private def ok1297_1319C : PLift (certOK3 1297 [1319, 2800, 19574, 289582, 3774, 314, 1971673275] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1319 : certOK3 1297 [1319, 2800, 19574, 289582, 3774, 314, 1971673275] = true := ok1297_1319C.down
private def ok1297_1321C : PLift (certOK3 1297 [1321, 2797, 19544, 288271, 3776, 315, 1974658389] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1321 : certOK3 1297 [1321, 2797, 19544, 288271, 3776, 315, 1974658389] = true := ok1297_1321C.down
private def ok1297_1327C : PLift (certOK3 1297 [1327, 2788, 19456, 284384, 3782, 315, 1983613731] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1327 : certOK3 1297 [1327, 2788, 19456, 284384, 3782, 315, 1983613731] = true := ok1297_1327C.down
private def ok1297_1361C : PLift (certOK3 1297 [1361, 2740, 18970, 263628, 3816, 318, 2034360669] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1361 : certOK3 1297 [1361, 2740, 18970, 263628, 3816, 318, 2034360669] = true := ok1297_1361C.down
private def ok1297_1367C : PLift (certOK3 1297 [1367, 2732, 18887, 260177, 3822, 318, 2043316011] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1367 : certOK3 1297 [1367, 2732, 18887, 260177, 3822, 318, 2043316011] = true := ok1297_1367C.down
private def ok1297_1373C : PLift (certOK3 1297 [1373, 2724, 18805, 256786, 3828, 319, 2052271353] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1373 : certOK3 1297 [1373, 2724, 18805, 256786, 3828, 319, 2052271353] = true := ok1297_1373C.down
private def ok1297_1381C : PLift (certOK3 1297 [1381, 2714, 18696, 252356, 3836, 320, 2064211809] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1381 : certOK3 1297 [1381, 2714, 18696, 252356, 3836, 320, 2064211809] = true := ok1297_1381C.down
private def ok1297_1399C : PLift (certOK3 1297 [1399, 2691, 18455, 242753, 3854, 321, 2091077835] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1399 : certOK3 1297 [1399, 2691, 18455, 242753, 3854, 321, 2091077835] = true := ok1297_1399C.down
private def ok1297_1409C : PLift (certOK3 1297 [1409, 2679, 18324, 237629, 3864, 322, 2106003405] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1409 : certOK3 1297 [1409, 2679, 18324, 237629, 3864, 322, 2106003405] = true := ok1297_1409C.down
private def ok1297_1423C : PLift (certOK3 1297 [1423, 2662, 18144, 230693, 3878, 323, 2126899203] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1423 : certOK3 1297 [1423, 2662, 18144, 230693, 3878, 323, 2126899203] = true := ok1297_1423C.down
private def ok1297_1427C : PLift (certOK3 1297 [1427, 2657, 18094, 228762, 3882, 323, 2132869431] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1427 : certOK3 1297 [1427, 2657, 18094, 228762, 3882, 323, 2132869431] = true := ok1297_1427C.down
private def ok1297_1429C : PLift (certOK3 1297 [1429, 2655, 18068, 227804, 3884, 324, 2135854545] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1429 : certOK3 1297 [1429, 2655, 18068, 227804, 3884, 324, 2135854545] = true := ok1297_1429C.down
private def ok1297_1433C : PLift (certOK3 1297 [1433, 2651, 18018, 225904, 3888, 324, 2141824773] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1433 : certOK3 1297 [1433, 2651, 18018, 225904, 3888, 324, 2141824773] = true := ok1297_1433C.down
private def ok1297_1439C : PLift (certOK3 1297 [1439, 2644, 17943, 223094, 3894, 324, 2150780115] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1439 : certOK3 1297 [1439, 2644, 17943, 223094, 3894, 324, 2150780115] = true := ok1297_1439C.down
private def ok1297_1447C : PLift (certOK3 1297 [1447, 2635, 17844, 219419, 1158, 96, 2162720571] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1447 : certOK3 1297 [1447, 2635, 17844, 219419, 1158, 96, 2162720571] = true := ok1297_1447C.down
private def ok1297_1451C : PLift (certOK3 1297 [1451, 2630, 17794, 217612, 1158, 96, 2168690799] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1451 : certOK3 1297 [1451, 2630, 17794, 217612, 1158, 96, 2168690799] = true := ok1297_1451C.down
private def ok1297_1453C : PLift (certOK3 1297 [1453, 2628, 17770, 216716, 1158, 96, 2171675913] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1453 : certOK3 1297 [1453, 2628, 17770, 216716, 1158, 96, 2171675913] = true := ok1297_1453C.down
private def ok1297_1459C : PLift (certOK3 1297 [1459, 2622, 17697, 214057, 1158, 96, 2180631255] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1459 : certOK3 1297 [1459, 2622, 17697, 214057, 1158, 96, 2180631255] = true := ok1297_1459C.down
private def ok1297_1471C : PLift (certOK3 1297 [1471, 2609, 17553, 208868, 1158, 96, 2198541939] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1471 : certOK3 1297 [1471, 2609, 17553, 208868, 1158, 96, 2198541939] = true := ok1297_1471C.down
private def ok1297_1481C : PLift (certOK3 1297 [1481, 2599, 17434, 204671, 1158, 96, 2213467509] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1481 : certOK3 1297 [1481, 2599, 17434, 204671, 1158, 96, 2213467509] = true := ok1297_1481C.down
private def ok1297_1483C : PLift (certOK3 1297 [1483, 2597, 17411, 203845, 1158, 96, 2216452623] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1483 : certOK3 1297 [1483, 2597, 17411, 203845, 1158, 96, 2216452623] = true := ok1297_1483C.down
private def ok1297_1487C : PLift (certOK3 1297 [1487, 2592, 17364, 202207, 1158, 96, 2222422851] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1487 : certOK3 1297 [1487, 2592, 17364, 202207, 1158, 96, 2222422851] = true := ok1297_1487C.down
private def ok1297_1489C : PLift (certOK3 1297 [1489, 2590, 17341, 201394, 1158, 96, 2225407965] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1489 : certOK3 1297 [1489, 2590, 17341, 201394, 1158, 96, 2225407965] = true := ok1297_1489C.down
private def ok1297_1493C : PLift (certOK3 1297 [1493, 2586, 17294, 199782, 1158, 96, 2231378193] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1493 : certOK3 1297 [1493, 2586, 17294, 199782, 1158, 96, 2231378193] = true := ok1297_1493C.down
private def ok1297_1499C : PLift (certOK3 1297 [1499, 2580, 17225, 197396, 1158, 96, 2240333535] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1499 : certOK3 1297 [1499, 2580, 17225, 197396, 1158, 96, 2240333535] = true := ok1297_1499C.down
private def ok1297_1511C : PLift (certOK3 1297 [1511, 2569, 17088, 192736, 1158, 96, 2258244219] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1511 : certOK3 1297 [1511, 2569, 17088, 192736, 1158, 96, 2258244219] = true := ok1297_1511C.down
private def ok1297_1523C : PLift (certOK3 1297 [1523, 2557, 16954, 188222, 1158, 96, 2276154903] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1523 : certOK3 1297 [1523, 2557, 16954, 188222, 1158, 96, 2276154903] = true := ok1297_1523C.down
private def ok1297_1531C : PLift (certOK3 1297 [1531, 2550, 16865, 185291, 1158, 96, 2288095359] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1531 : certOK3 1297 [1531, 2550, 16865, 185291, 1158, 96, 2288095359] = true := ok1297_1531C.down
private def ok1297_1543C : PLift (certOK3 1297 [1543, 2539, 16734, 181007, 1158, 96, 2306006043] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1543 : certOK3 1297 [1543, 2539, 16734, 181007, 1158, 96, 2306006043] = true := ok1297_1543C.down
private def ok1297_1549C : PLift (certOK3 1297 [1549, 2533, 16669, 178914, 1158, 96, 2314961385] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1549 : certOK3 1297 [1549, 2533, 16669, 178914, 1158, 96, 2314961385] = true := ok1297_1549C.down
private def ok1297_1553C : PLift (certOK3 1297 [1553, 2530, 16627, 177537, 1158, 96, 2320931613] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1553 : certOK3 1297 [1553, 2530, 16627, 177537, 1158, 96, 2320931613] = true := ok1297_1553C.down
private def ok1297_1559C : PLift (certOK3 1297 [1559, 2525, 16563, 175498, 1158, 96, 2329886955] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1559 : certOK3 1297 [1559, 2525, 16563, 175498, 1158, 96, 2329886955] = true := ok1297_1559C.down
private def ok1297_1567C : PLift (certOK3 1297 [1567, 2518, 16478, 172827, 1158, 96, 2341827411] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1567 : certOK3 1297 [1567, 2518, 16478, 172827, 1158, 96, 2341827411] = true := ok1297_1567C.down
private def ok1297_1571C : PLift (certOK3 1297 [1571, 2514, 16436, 171512, 1158, 96, 2347797639] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1571 : certOK3 1297 [1571, 2514, 16436, 171512, 1158, 96, 2347797639] = true := ok1297_1571C.down
private def ok1297_1579C : PLift (certOK3 1297 [1579, 2507, 16353, 168921, 1158, 96, 2359738095] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1579 : certOK3 1297 [1579, 2507, 16353, 168921, 1158, 96, 2359738095] = true := ok1297_1579C.down
private def ok1297_1583C : PLift (certOK3 1297 [1583, 2504, 16312, 167646, 1158, 96, 2365708323] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1583 : certOK3 1297 [1583, 2504, 16312, 167646, 1158, 96, 2365708323] = true := ok1297_1583C.down
private def ok1297_1597C : PLift (certOK3 1297 [1597, 2493, 16169, 163281, 1158, 96, 2386604121] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1597 : certOK3 1297 [1597, 2493, 16169, 163281, 1158, 96, 2386604121] = true := ok1297_1597C.down
private def ok1297_1601C : PLift (certOK3 1297 [1601, 2489, 16128, 162061, 1158, 96, 2392574349] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1601 : certOK3 1297 [1601, 2489, 16128, 162061, 1158, 96, 2392574349] = true := ok1297_1601C.down
private def ok1297_1607C : PLift (certOK3 1297 [1607, 2484, 16068, 160255, 1158, 96, 2401529691] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1607 : certOK3 1297 [1607, 2484, 16068, 160255, 1158, 96, 2401529691] = true := ok1297_1607C.down
private def ok1297_1609C : PLift (certOK3 1297 [1609, 2483, 16048, 159659, 1158, 96, 2404514805] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1609 : certOK3 1297 [1609, 2483, 16048, 159659, 1158, 96, 2404514805] = true := ok1297_1609C.down
private def ok1297_1613C : PLift (certOK3 1297 [1613, 2480, 16008, 158476, 1158, 96, 2410485033] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1613 : certOK3 1297 [1613, 2480, 16008, 158476, 1158, 96, 2410485033] = true := ok1297_1613C.down
private def ok1297_1619C : PLift (certOK3 1297 [1619, 2475, 15949, 156722, 1158, 96, 2419440375] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1619 : certOK3 1297 [1619, 2475, 15949, 156722, 1158, 96, 2419440375] = true := ok1297_1619C.down
private def ok1297_1621C : PLift (certOK3 1297 [1621, 2473, 15929, 156144, 1158, 96, 2422425489] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1621 : certOK3 1297 [1621, 2473, 15929, 156144, 1158, 96, 2422425489] = true := ok1297_1621C.down
private def ok1297_1627C : PLift (certOK3 1297 [1627, 2469, 15871, 154425, 1158, 96, 2431380831] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1627 : certOK3 1297 [1627, 2469, 15871, 154425, 1158, 96, 2431380831] = true := ok1297_1627C.down
private def ok1297_1637C : PLift (certOK3 1297 [1637, 2461, 15774, 151615, 1158, 96, 2446306401] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1637 : certOK3 1297 [1637, 2461, 15774, 151615, 1158, 96, 2446306401] = true := ok1297_1637C.down
private def ok1297_1657C : PLift (certOK3 1297 [1657, 2446, 15584, 146198, 1158, 96, 2476157541] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1657 : certOK3 1297 [1657, 2446, 15584, 146198, 1158, 96, 2476157541] = true := ok1297_1657C.down
private def ok1297_1663C : PLift (certOK3 1297 [1663, 2442, 15527, 144623, 1158, 96, 2485112883] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1663 : certOK3 1297 [1663, 2442, 15527, 144623, 1158, 96, 2485112883] = true := ok1297_1663C.down
private def ok1297_1667C : PLift (certOK3 1297 [1667, 2439, 15490, 143586, 1158, 96, 2491083111] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1667 : certOK3 1297 [1667, 2439, 15490, 143586, 1158, 96, 2491083111] = true := ok1297_1667C.down
private def ok1297_1669C : PLift (certOK3 1297 [1669, 2438, 15472, 143071, 1158, 96, 2494068225] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1669 : certOK3 1297 [1669, 2438, 15472, 143071, 1158, 96, 2494068225] = true := ok1297_1669C.down
private def ok1297_1693C : PLift (certOK3 1297 [1693, 2421, 15252, 137079, 1158, 96, 2529889593] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1693 : certOK3 1297 [1693, 2421, 15252, 137079, 1158, 96, 2529889593] = true := ok1297_1693C.down
private def ok1297_1697C : PLift (certOK3 1297 [1697, 2418, 15217, 136113, 1158, 96, 2535859821] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1697 : certOK3 1297 [1697, 2418, 15217, 136113, 1158, 96, 2535859821] = true := ok1297_1697C.down
private def ok1297_1699C : PLift (certOK3 1297 [1699, 2417, 15199, 135634, 1158, 96, 2538844935] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1699 : certOK3 1297 [1699, 2417, 15199, 135634, 1158, 96, 2538844935] = true := ok1297_1699C.down
private def ok1297_1709C : PLift (certOK3 1297 [1709, 2410, 15110, 133269, 1158, 96, 2553770505] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1709 : certOK3 1297 [1709, 2410, 15110, 133269, 1158, 96, 2553770505] = true := ok1297_1709C.down
private def ok1297_1721C : PLift (certOK3 1297 [1721, 2402, 15004, 130504, 1158, 96, 2571681189] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1721 : certOK3 1297 [1721, 2402, 15004, 130504, 1158, 96, 2571681189] = true := ok1297_1721C.down
private def ok1297_1723C : PLift (certOK3 1297 [1723, 2401, 14987, 130051, 1158, 96, 2574666303] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1723 : certOK3 1297 [1723, 2401, 14987, 130051, 1158, 96, 2574666303] = true := ok1297_1723C.down
private def ok1297_1733C : PLift (certOK3 1297 [1733, 2395, 14901, 127815, 1158, 96, 2589591873] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1733 : certOK3 1297 [1733, 2395, 14901, 127815, 1158, 96, 2589591873] = true := ok1297_1733C.down
private def ok1297_1741C : PLift (certOK3 1297 [1741, 2390, 14832, 126063, 1158, 96, 2601532329] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1741 : certOK3 1297 [1741, 2390, 14832, 126063, 1158, 96, 2601532329] = true := ok1297_1741C.down
private def ok1297_1747C : PLift (certOK3 1297 [1747, 2386, 14781, 124770, 1158, 96, 2610487671] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1747 : certOK3 1297 [1747, 2386, 14781, 124770, 1158, 96, 2610487671] = true := ok1297_1747C.down
private def ok1297_1753C : PLift (certOK3 1297 [1753, 2382, 14731, 123495, 1158, 96, 2619443013] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1753 : certOK3 1297 [1753, 2382, 14731, 123495, 1158, 96, 2619443013] = true := ok1297_1753C.down
private def ok1297_1759C : PLift (certOK3 1297 [1759, 2378, 14681, 122237, 1158, 96, 2628398355] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1759 : certOK3 1297 [1759, 2378, 14681, 122237, 1158, 96, 2628398355] = true := ok1297_1759C.down
private def ok1297_1777C : PLift (certOK3 1297 [1777, 2368, 14532, 118564, 1158, 96, 2655264381] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1777 : certOK3 1297 [1777, 2368, 14532, 118564, 1158, 96, 2655264381] = true := ok1297_1777C.down
private def ok1297_1783C : PLift (certOK3 1297 [1783, 2364, 14483, 117372, 1158, 96, 2664219723] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1783 : certOK3 1297 [1783, 2364, 14483, 117372, 1158, 96, 2664219723] = true := ok1297_1783C.down
private def ok1297_1787C : PLift (certOK3 1297 [1787, 2362, 14451, 116587, 1158, 96, 2670189951] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1787 : certOK3 1297 [1787, 2362, 14451, 116587, 1158, 96, 2670189951] = true := ok1297_1787C.down
private def ok1297_1789C : PLift (certOK3 1297 [1789, 2361, 14434, 116197, 1158, 96, 2673175065] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1789 : certOK3 1297 [1789, 2361, 14434, 116197, 1158, 96, 2673175065] = true := ok1297_1789C.down
private def ok1297_1801C : PLift (certOK3 1297 [1801, 2354, 14338, 113892, 1158, 96, 2691085749] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1801 : certOK3 1297 [1801, 2354, 14338, 113892, 1158, 96, 2691085749] = true := ok1297_1801C.down
private def ok1297_1811C : PLift (certOK3 1297 [1811, 2348, 14259, 112018, 1158, 96, 2706011319] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1811 : certOK3 1297 [1811, 2348, 14259, 112018, 1158, 96, 2706011319] = true := ok1297_1811C.down
private def ok1297_1823C : PLift (certOK3 1297 [1823, 2341, 14165, 109823, 1158, 96, 2723922003] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1823 : certOK3 1297 [1823, 2341, 14165, 109823, 1158, 96, 2723922003] = true := ok1297_1823C.down
private def ok1297_1831C : PLift (certOK3 1297 [1831, 2337, 14104, 108391, 1158, 96, 2735862459] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1831 : certOK3 1297 [1831, 2337, 14104, 108391, 1158, 96, 2735862459] = true := ok1297_1831C.down
private def ok1297_1847C : PLift (certOK3 1297 [1847, 2328, 13981, 105601, 1158, 96, 2759743371] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1847 : certOK3 1297 [1847, 2328, 13981, 105601, 1158, 96, 2759743371] = true := ok1297_1847C.down
private def ok1297_1861C : PLift (certOK3 1297 [1861, 2321, 13876, 103239, 1158, 96, 2780639169] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1861 : certOK3 1297 [1861, 2321, 13876, 103239, 1158, 96, 2780639169] = true := ok1297_1861C.down
private def ok1297_1867C : PLift (certOK3 1297 [1867, 2318, 13832, 102248, 1158, 96, 2789594511] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1867 : certOK3 1297 [1867, 2318, 13832, 102248, 1158, 96, 2789594511] = true := ok1297_1867C.down
private def ok1297_1871C : PLift (certOK3 1297 [1871, 2316, 13802, 101594, 1158, 96, 2795564739] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1871 : certOK3 1297 [1871, 2316, 13802, 101594, 1158, 96, 2795564739] = true := ok1297_1871C.down
private def ok1297_1873C : PLift (certOK3 1297 [1873, 2315, 13787, 101269, 1158, 96, 2798549853] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1873 : certOK3 1297 [1873, 2315, 13787, 101269, 1158, 96, 2798549853] = true := ok1297_1873C.down
private def ok1297_1877C : PLift (certOK3 1297 [1877, 2313, 13758, 100624, 1158, 96, 2804520081] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1877 : certOK3 1297 [1877, 2313, 13758, 100624, 1158, 96, 2804520081] = true := ok1297_1877C.down
private def ok1297_1879C : PLift (certOK3 1297 [1879, 2312, 13743, 100303, 1158, 96, 2807505195] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1879 : certOK3 1297 [1879, 2312, 13743, 100303, 1158, 96, 2807505195] = true := ok1297_1879C.down
private def ok1297_1889C : PLift (certOK3 1297 [1889, 2307, 13671, 98720, 1158, 96, 2822430765] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1889 : certOK3 1297 [1889, 2307, 13671, 98720, 1158, 96, 2822430765] = true := ok1297_1889C.down
private def ok1297_1901C : PLift (certOK3 1297 [1901, 2301, 13585, 96864, 1158, 96, 2840341449] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1901 : certOK3 1297 [1901, 2301, 13585, 96864, 1158, 96, 2840341449] = true := ok1297_1901C.down
private def ok1297_1907C : PLift (certOK3 1297 [1907, 2298, 13542, 95954, 1158, 96, 2849296791] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1907 : certOK3 1297 [1907, 2298, 13542, 95954, 1158, 96, 2849296791] = true := ok1297_1907C.down
private def ok1297_1913C : PLift (certOK3 1297 [1913, 2295, 13499, 95055, 1158, 96, 2858252133] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1913 : certOK3 1297 [1913, 2295, 13499, 95055, 1158, 96, 2858252133] = true := ok1297_1913C.down
private def ok1297_1931C : PLift (certOK3 1297 [1931, 2287, 13374, 92424, 1158, 96, 2885118159] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1931 : certOK3 1297 [1931, 2287, 13374, 92424, 1158, 96, 2885118159] = true := ok1297_1931C.down
private def ok1297_1933C : PLift (certOK3 1297 [1933, 2286, 13360, 92138, 1158, 96, 2888103273] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1933 : certOK3 1297 [1933, 2286, 13360, 92138, 1158, 96, 2888103273] = true := ok1297_1933C.down
private def ok1297_1949C : PLift (certOK3 1297 [1949, 2278, 13250, 89890, 1158, 96, 2911984185] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1949 : certOK3 1297 [1949, 2278, 13250, 89890, 1158, 96, 2911984185] = true := ok1297_1949C.down
private def ok1297_1951C : PLift (certOK3 1297 [1951, 2277, 13237, 89614, 1158, 96, 2914969299] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1951 : certOK3 1297 [1951, 2277, 13237, 89614, 1158, 96, 2914969299] = true := ok1297_1951C.down
private def ok1297_1973C : PLift (certOK3 1297 [1973, 2267, 13089, 86652, 1158, 96, 2947805553] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1973 : certOK3 1297 [1973, 2267, 13089, 86652, 1158, 96, 2947805553] = true := ok1297_1973C.down
private def ok1297_1979C : PLift (certOK3 1297 [1979, 2265, 13049, 85867, 1158, 96, 2956760895] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1979 : certOK3 1297 [1979, 2265, 13049, 85867, 1158, 96, 2956760895] = true := ok1297_1979C.down
private def ok1297_1987C : PLift (certOK3 1297 [1987, 2261, 12997, 84835, 1158, 96, 2968701351] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1987 : certOK3 1297 [1987, 2261, 12997, 84835, 1158, 96, 2968701351] = true := ok1297_1987C.down
private def ok1297_1993C : PLift (certOK3 1297 [1993, 2259, 12958, 84072, 1158, 96, 2977656693] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1993 : certOK3 1297 [1993, 2259, 12958, 84072, 1158, 96, 2977656693] = true := ok1297_1993C.down
private def ok1297_1997C : PLift (certOK3 1297 [1997, 2257, 12932, 83569, 1158, 96, 2983626921] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1997 : certOK3 1297 [1997, 2257, 12932, 83569, 1158, 96, 2983626921] = true := ok1297_1997C.down
private def ok1297_1999C : PLift (certOK3 1297 [1999, 2256, 12919, 83318, 1158, 96, 2986612035] = true) := ⟨by decide +kernel⟩
private lemma ok1297_1999 : certOK3 1297 [1999, 2256, 12919, 83318, 1158, 96, 2986612035] = true := ok1297_1999C.down
private def ok1297_2003C : PLift (certOK3 1297 [2003, 2254, 12893, 82821, 1158, 96, 2992582263] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2003 : certOK3 1297 [2003, 2254, 12893, 82821, 1158, 96, 2992582263] = true := ok1297_2003C.down
private def ok1297_2011C : PLift (certOK3 1297 [2011, 2251, 12842, 81837, 1158, 96, 3004522719] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2011 : certOK3 1297 [2011, 2251, 12842, 81837, 1158, 96, 3004522719] = true := ok1297_2011C.down
private def ok1297_2017C : PLift (certOK3 1297 [2017, 2249, 12804, 81110, 1158, 96, 3013478061] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2017 : certOK3 1297 [2017, 2249, 12804, 81110, 1158, 96, 3013478061] = true := ok1297_2017C.down
private def ok1297_2027C : PLift (certOK3 1297 [2027, 2244, 12741, 79916, 1158, 96, 3028403631] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2027 : certOK3 1297 [2027, 2244, 12741, 79916, 1158, 96, 3028403631] = true := ok1297_2027C.down
private def ok1297_2029C : PLift (certOK3 1297 [2029, 2244, 12728, 79680, 1158, 96, 3031388745] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2029 : certOK3 1297 [2029, 2244, 12728, 79680, 1158, 96, 3031388745] = true := ok1297_2029C.down
private def ok1297_2039C : PLift (certOK3 1297 [2039, 2240, 12666, 78515, 1158, 96, 3046314315] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2039 : certOK3 1297 [2039, 2240, 12666, 78515, 1158, 96, 3046314315] = true := ok1297_2039C.down
private def ok1297_2053C : PLift (certOK3 1297 [2053, 2234, 12579, 76921, 1158, 96, 3067210113] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2053 : certOK3 1297 [2053, 2234, 12579, 76921, 1158, 96, 3067210113] = true := ok1297_2053C.down
private def ok1297_2063C : PLift (certOK3 1297 [2063, 2230, 12518, 75809, 1158, 96, 3082135683] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2063 : certOK3 1297 [2063, 2230, 12518, 75809, 1158, 96, 3082135683] = true := ok1297_2063C.down
private def ok1297_2069C : PLift (certOK3 1297 [2069, 2228, 12482, 75152, 1158, 96, 3091091025] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2069 : certOK3 1297 [2069, 2228, 12482, 75152, 1158, 96, 3091091025] = true := ok1297_2069C.down
private def ok1297_2081C : PLift (certOK3 1297 [2081, 2223, 12410, 73861, 1158, 96, 3109001709] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2081 : certOK3 1297 [2081, 2223, 12410, 73861, 1158, 96, 3109001709] = true := ok1297_2081C.down
private def ok1297_2083C : PLift (certOK3 1297 [2083, 2222, 12398, 73648, 1158, 96, 3111986823] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2083 : certOK3 1297 [2083, 2222, 12398, 73648, 1158, 96, 3111986823] = true := ok1297_2083C.down
private def ok1297_2087C : PLift (certOK3 1297 [2087, 2221, 12374, 73226, 1158, 96, 3117957051] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2087 : certOK3 1297 [2087, 2221, 12374, 73226, 1158, 96, 3117957051] = true := ok1297_2087C.down
private def ok1297_2089C : PLift (certOK3 1297 [2089, 2220, 12363, 73016, 1158, 96, 3120942165] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2089 : certOK3 1297 [2089, 2220, 12363, 73016, 1158, 96, 3120942165] = true := ok1297_2089C.down
private def ok1297_2099C : PLift (certOK3 1297 [2099, 2216, 12304, 71979, 1158, 96, 3135867735] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2099 : certOK3 1297 [2099, 2216, 12304, 71979, 1158, 96, 3135867735] = true := ok1297_2099C.down
private def ok1297_2111C : PLift (certOK3 1297 [2111, 2212, 12234, 70759, 1158, 96, 3153778419] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2111 : certOK3 1297 [2111, 2212, 12234, 70759, 1158, 96, 3153778419] = true := ok1297_2111C.down
private def ok1297_2113C : PLift (certOK3 1297 [2113, 2211, 12222, 70559, 1158, 96, 3156763533] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2113 : certOK3 1297 [2113, 2211, 12222, 70559, 1158, 96, 3156763533] = true := ok1297_2113C.down
private def ok1297_2129C : PLift (certOK3 1297 [2129, 2205, 12130, 68981, 1158, 96, 3180644445] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2129 : certOK3 1297 [2129, 2205, 12130, 68981, 1158, 96, 3180644445] = true := ok1297_2129C.down
private def ok1297_2131C : PLift (certOK3 1297 [2131, 2205, 12119, 68787, 1158, 96, 3183629559] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2131 : certOK3 1297 [2131, 2205, 12119, 68787, 1158, 96, 3183629559] = true := ok1297_2131C.down
private def ok1297_2137C : PLift (certOK3 1297 [2137, 2203, 12085, 68210, 1158, 96, 3192584901] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2137 : certOK3 1297 [2137, 2203, 12085, 68210, 1158, 96, 3192584901] = true := ok1297_2137C.down
private def ok1297_2141C : PLift (certOK3 1297 [2141, 2201, 12063, 67829, 1158, 96, 3198555129] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2141 : certOK3 1297 [2141, 2201, 12063, 67829, 1158, 96, 3198555129] = true := ok1297_2141C.down
private def ok1297_2143C : PLift (certOK3 1297 [2143, 2200, 12051, 67639, 1158, 96, 3201540243] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2143 : certOK3 1297 [2143, 2200, 12051, 67639, 1158, 96, 3201540243] = true := ok1297_2143C.down
private def ok1297_2153C : PLift (certOK3 1297 [2153, 2197, 11995, 66702, 1158, 96, 3216465813] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2153 : certOK3 1297 [2153, 2197, 11995, 66702, 1158, 96, 3216465813] = true := ok1297_2153C.down
private def ok1297_2161C : PLift (certOK3 1297 [2161, 2194, 11951, 65965, 1158, 96, 3228406269] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2161 : certOK3 1297 [2161, 2194, 11951, 65965, 1158, 96, 3228406269] = true := ok1297_2161C.down
private def ok1297_2179C : PLift (certOK3 1297 [2179, 2188, 11852, 64345, 1158, 96, 3255272295] = true) := ⟨by decide +kernel⟩
private lemma ok1297_2179 : certOK3 1297 [2179, 2188, 11852, 64345, 1158, 96, 3255272295] = true := ok1297_2179C.down

private def window1297C : PLift (windowOK4 1297 1299 2184 [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1297 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false)] (1297 + 2) 4 (10^21) := by
  refine linkG4 window1297C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1297_1301, boxG3 ok1297_1303, boxG3 ok1297_1307, boxG3 ok1297_1319, boxG3 ok1297_1321, boxG3 ok1297_1327, boxG3 ok1297_1361, boxG3 ok1297_1367, boxG3 ok1297_1373, boxG3 ok1297_1381, boxG3 ok1297_1399, boxG3 ok1297_1409, boxG3 ok1297_1423, boxG3 ok1297_1427, boxG3 ok1297_1429, boxG3 ok1297_1433, boxG3 ok1297_1439, boxG3 ok1297_1447, boxG3 ok1297_1451, boxG3 ok1297_1453, boxG3 ok1297_1459, boxG3 ok1297_1471, boxG3 ok1297_1481, boxG3 ok1297_1483, boxG3 ok1297_1487, boxG3 ok1297_1489, boxG3 ok1297_1493, boxG3 ok1297_1499, boxG3 ok1297_1511, boxG3 ok1297_1523, boxG3 ok1297_1531, boxG3 ok1297_1543, boxG3 ok1297_1549, boxG3 ok1297_1553, boxG3 ok1297_1559, boxG3 ok1297_1567, boxG3 ok1297_1571, boxG3 ok1297_1579, boxG3 ok1297_1583, boxG3 ok1297_1597, boxG3 ok1297_1601, boxG3 ok1297_1607, boxG3 ok1297_1609, boxG3 ok1297_1613, boxG3 ok1297_1619, boxG3 ok1297_1621, boxG3 ok1297_1627, boxG3 ok1297_1637, boxG3 ok1297_1657, boxG3 ok1297_1663, boxG3 ok1297_1667, boxG3 ok1297_1669, boxG3 ok1297_1693, boxG3 ok1297_1697, boxG3 ok1297_1699, boxG3 ok1297_1709, boxG3 ok1297_1721, boxG3 ok1297_1723, boxG3 ok1297_1733, boxG3 ok1297_1741, boxG3 ok1297_1747, boxG3 ok1297_1753, boxG3 ok1297_1759, boxG3 ok1297_1777, boxG3 ok1297_1783, boxG3 ok1297_1787, boxG3 ok1297_1789, boxG3 ok1297_1801, boxG3 ok1297_1811, boxG3 ok1297_1823, boxG3 ok1297_1831, boxG3 ok1297_1847, boxG3 ok1297_1861, boxG3 ok1297_1867, boxG3 ok1297_1871, boxG3 ok1297_1873, boxG3 ok1297_1877, boxG3 ok1297_1879, boxG3 ok1297_1889, boxG3 ok1297_1901, boxG3 ok1297_1907, boxG3 ok1297_1913, boxG3 ok1297_1931, boxG3 ok1297_1933, boxG3 ok1297_1949, boxG3 ok1297_1951, boxG3 ok1297_1973, boxG3 ok1297_1979, boxG3 ok1297_1987, boxG3 ok1297_1993, boxG3 ok1297_1997, boxG3 ok1297_1999, boxG3 ok1297_2003, boxG3 ok1297_2011, boxG3 ok1297_2017, boxG3 ok1297_2027, boxG3 ok1297_2029, boxG3 ok1297_2039, boxG3 ok1297_2053, boxG3 ok1297_2063, boxG3 ok1297_2069, boxG3 ok1297_2081, boxG3 ok1297_2083, boxG3 ok1297_2087, boxG3 ok1297_2089, boxG3 ok1297_2099, boxG3 ok1297_2111, boxG3 ok1297_2113, boxG3 ok1297_2129, boxG3 ok1297_2131, boxG3 ok1297_2137, boxG3 ok1297_2141, boxG3 ok1297_2143, boxG3 ok1297_2153, boxG3 ok1297_2161, boxG3 ok1297_2179]

private def ok1301_1303C : PLift (certOK3 1301 [1303, 2818, 19784, 299441, 5061, 422, 1953790167] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1303 : certOK3 1301 [1303, 2818, 19784, 299441, 5061, 422, 1953790167] = true := ok1301_1303C.down
private def ok1301_1307C : PLift (certOK3 1301 [1307, 2812, 19723, 296704, 3766, 314, 1959778779] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1307 : certOK3 1301 [1307, 2812, 19723, 296704, 3766, 314, 1959778779] = true := ok1301_1307C.down
private def ok1301_1319C : PLift (certOK3 1301 [1319, 2794, 19544, 288692, 3778, 315, 1977744615] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1319 : certOK3 1301 [1319, 2794, 19544, 288692, 3778, 315, 1977744615] = true := ok1301_1319C.down
private def ok1301_1321C : PLift (certOK3 1301 [1321, 2791, 19514, 287384, 3780, 315, 1980738921] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1321 : certOK3 1301 [1321, 2791, 19514, 287384, 3780, 315, 1980738921] = true := ok1301_1321C.down
private def ok1301_1327C : PLift (certOK3 1301 [1327, 2782, 19426, 283509, 3786, 315, 1989721839] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1327 : certOK3 1301 [1327, 2782, 19426, 283509, 3786, 315, 1989721839] = true := ok1301_1327C.down
private def ok1301_1361C : PLift (certOK3 1301 [1361, 2734, 18941, 262818, 3820, 318, 2040625041] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1361 : certOK3 1301 [1361, 2734, 18941, 262818, 3820, 318, 2040625041] = true := ok1301_1361C.down
private def eq1301_1367_0C : PLift ([2671].all (fun x =>
    eqXPQ (2304 * (1301 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1301 * 1367) * x) 18858 3822 x) = true) := ⟨by decide +kernel⟩
private lemma eq1301_1367 : ∀ xs ∈ [[2671]], xs.all (fun x =>
    eqXPQ (2304 * (1301 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1301 * 1367) * x) 18858 3822 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1301_1367_0C.down]
private def ok1301_1367C : PLift (certOK3E 1301 3822 [[2671]] [1367, 2726, 18858, 259377, 3826, 319, 2049607959, 3822] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1367 : certOK3E 1301 3822 [[2671]] [1367, 2726, 18858, 259377, 3826, 319, 2049607959, 3822] = true := ok1301_1367C.down
private def ok1301_1373C : PLift (certOK3 1301 [1373, 2718, 18776, 255997, 3832, 319, 2058590877] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1373 : certOK3 1301 [1373, 2718, 18776, 255997, 3832, 319, 2058590877] = true := ok1301_1373C.down
private def ok1301_1381C : PLift (certOK3 1301 [1381, 2708, 18667, 251580, 3840, 320, 2070568101] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1381 : certOK3 1301 [1381, 2708, 18667, 251580, 3840, 320, 2070568101] = true := ok1301_1381C.down
private def ok1301_1399C : PLift (certOK3 1301 [1399, 2685, 18427, 242007, 3858, 321, 2097516855] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1399 : certOK3 1301 [1399, 2685, 18427, 242007, 3858, 321, 2097516855] = true := ok1301_1399C.down
private def ok1301_1409C : PLift (certOK3 1301 [1409, 2673, 18296, 236898, 3868, 322, 2112488385] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1409 : certOK3 1301 [1409, 2673, 18296, 236898, 3868, 322, 2112488385] = true := ok1301_1409C.down
private def ok1301_1423C : PLift (certOK3 1301 [1423, 2657, 18116, 229984, 3882, 323, 2133448527] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1423 : certOK3 1301 [1423, 2657, 18116, 229984, 3882, 323, 2133448527] = true := ok1301_1423C.down
private def ok1301_1427C : PLift (certOK3 1301 [1427, 2652, 18066, 228058, 3886, 324, 2139437139] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1427 : certOK3 1301 [1427, 2652, 18066, 228058, 3886, 324, 2139437139] = true := ok1301_1427C.down
private def ok1301_1429C : PLift (certOK3 1301 [1429, 2650, 18040, 227103, 3888, 324, 2142431445] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1429 : certOK3 1301 [1429, 2650, 18040, 227103, 3888, 324, 2142431445] = true := ok1301_1429C.down
private def ok1301_1433C : PLift (certOK3 1301 [1433, 2645, 17990, 225210, 3892, 324, 2148420057] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1433 : certOK3 1301 [1433, 2645, 17990, 225210, 3892, 324, 2148420057] = true := ok1301_1433C.down
private def ok1301_1439C : PLift (certOK3 1301 [1439, 2638, 17915, 222408, 3898, 325, 2157402975] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1439 : certOK3 1301 [1439, 2638, 17915, 222408, 3898, 325, 2157402975] = true := ok1301_1439C.down
private def ok1301_1447C : PLift (certOK3 1301 [1447, 2629, 17816, 218745, 3906, 325, 2169380199] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1447 : certOK3 1301 [1447, 2629, 17816, 218745, 3906, 325, 2169380199] = true := ok1301_1447C.down
private def ok1301_1451C : PLift (certOK3 1301 [1451, 2625, 17767, 216943, 3906, 325, 2175368811] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1451 : certOK3 1301 [1451, 2625, 17767, 216943, 3906, 325, 2175368811] = true := ok1301_1451C.down
private def ok1301_1453C : PLift (certOK3 1301 [1453, 2623, 17743, 216050, 3906, 325, 2178363117] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1453 : certOK3 1301 [1453, 2623, 17743, 216050, 3906, 325, 2178363117] = true := ok1301_1453C.down
private def ok1301_1459C : PLift (certOK3 1301 [1459, 2616, 17670, 213399, 1158, 96, 2187346035] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1459 : certOK3 1301 [1459, 2616, 17670, 213399, 1158, 96, 2187346035] = true := ok1301_1459C.down
private def ok1301_1471C : PLift (certOK3 1301 [1471, 2604, 17526, 208226, 1158, 96, 2205311871] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1471 : certOK3 1301 [1471, 2604, 17526, 208226, 1158, 96, 2205311871] = true := ok1301_1471C.down
private def ok1301_1481C : PLift (certOK3 1301 [1481, 2593, 17407, 204042, 1158, 96, 2220283401] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1481 : certOK3 1301 [1481, 2593, 17407, 204042, 1158, 96, 2220283401] = true := ok1301_1481C.down
private def ok1301_1483C : PLift (certOK3 1301 [1483, 2591, 17384, 203218, 1158, 96, 2223277707] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1483 : certOK3 1301 [1483, 2591, 17384, 203218, 1158, 96, 2223277707] = true := ok1301_1483C.down
private def ok1301_1487C : PLift (certOK3 1301 [1487, 2587, 17337, 201585, 1158, 96, 2229266319] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1487 : certOK3 1301 [1487, 2587, 17337, 201585, 1158, 96, 2229266319] = true := ok1301_1487C.down
private def ok1301_1489C : PLift (certOK3 1301 [1489, 2585, 17314, 200775, 1158, 96, 2232260625] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1489 : certOK3 1301 [1489, 2585, 17314, 200775, 1158, 96, 2232260625] = true := ok1301_1489C.down
private def ok1301_1493C : PLift (certOK3 1301 [1493, 2581, 17268, 199168, 1158, 96, 2238249237] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1493 : certOK3 1301 [1493, 2581, 17268, 199168, 1158, 96, 2238249237] = true := ok1301_1493C.down
private def ok1301_1499C : PLift (certOK3 1301 [1499, 2575, 17199, 196789, 1158, 96, 2247232155] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1499 : certOK3 1301 [1499, 2575, 17199, 196789, 1158, 96, 2247232155] = true := ok1301_1499C.down
private def ok1301_1511C : PLift (certOK3 1301 [1511, 2564, 17062, 192144, 1158, 96, 2265197991] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1511 : certOK3 1301 [1511, 2564, 17062, 192144, 1158, 96, 2265197991] = true := ok1301_1511C.down
private def ok1301_1523C : PLift (certOK3 1301 [1523, 2552, 16928, 187643, 1158, 96, 2283163827] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1523 : certOK3 1301 [1523, 2552, 16928, 187643, 1158, 96, 2283163827] = true := ok1301_1523C.down
private def ok1301_1531C : PLift (certOK3 1301 [1531, 2545, 16839, 184721, 1158, 96, 2295141051] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1531 : certOK3 1301 [1531, 2545, 16839, 184721, 1158, 96, 2295141051] = true := ok1301_1531C.down
private def ok1301_1543C : PLift (certOK3 1301 [1543, 2534, 16708, 180450, 1158, 96, 2313106887] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1543 : certOK3 1301 [1543, 2534, 16708, 180450, 1158, 96, 2313106887] = true := ok1301_1543C.down
private def ok1301_1549C : PLift (certOK3 1301 [1549, 2528, 16644, 178364, 1158, 96, 2322089805] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1549 : certOK3 1301 [1549, 2528, 16644, 178364, 1158, 96, 2322089805] = true := ok1301_1549C.down
private def ok1301_1553C : PLift (certOK3 1301 [1553, 2525, 16601, 176991, 1158, 96, 2328078417] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1553 : certOK3 1301 [1553, 2525, 16601, 176991, 1158, 96, 2328078417] = true := ok1301_1553C.down
private def ok1301_1559C : PLift (certOK3 1301 [1559, 2520, 16537, 174958, 1158, 96, 2337061335] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1559 : certOK3 1301 [1559, 2520, 16537, 174958, 1158, 96, 2337061335] = true := ok1301_1559C.down
private def ok1301_1567C : PLift (certOK3 1301 [1567, 2513, 16453, 172295, 1158, 96, 2349038559] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1567 : certOK3 1301 [1567, 2513, 16453, 172295, 1158, 96, 2349038559] = true := ok1301_1567C.down
private def ok1301_1571C : PLift (certOK3 1301 [1571, 2509, 16411, 170984, 1158, 96, 2355027171] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1571 : certOK3 1301 [1571, 2509, 16411, 170984, 1158, 96, 2355027171] = true := ok1301_1571C.down
private def ok1301_1579C : PLift (certOK3 1301 [1579, 2502, 16328, 168402, 1158, 96, 2367004395] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1579 : certOK3 1301 [1579, 2502, 16328, 168402, 1158, 96, 2367004395] = true := ok1301_1579C.down
private def ok1301_1583C : PLift (certOK3 1301 [1583, 2499, 16287, 167130, 1158, 96, 2372993007] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1583 : certOK3 1301 [1583, 2499, 16287, 167130, 1158, 96, 2372993007] = true := ok1301_1583C.down
private def ok1301_1597C : PLift (certOK3 1301 [1597, 2488, 16144, 162779, 1158, 96, 2393953149] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1597 : certOK3 1301 [1597, 2488, 16144, 162779, 1158, 96, 2393953149] = true := ok1301_1597C.down
private def ok1301_1601C : PLift (certOK3 1301 [1601, 2484, 16104, 161563, 1158, 96, 2399941761] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1601 : certOK3 1301 [1601, 2484, 16104, 161563, 1158, 96, 2399941761] = true := ok1301_1601C.down
private def ok1301_1607C : PLift (certOK3 1301 [1607, 2480, 16043, 159762, 1158, 96, 2408924679] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1607 : certOK3 1301 [1607, 2480, 16043, 159762, 1158, 96, 2408924679] = true := ok1301_1607C.down
private def ok1301_1609C : PLift (certOK3 1301 [1609, 2478, 16024, 159168, 1158, 96, 2411918985] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1609 : certOK3 1301 [1609, 2478, 16024, 159168, 1158, 96, 2411918985] = true := ok1301_1609C.down
private def ok1301_1613C : PLift (certOK3 1301 [1613, 2475, 15984, 157988, 1158, 96, 2417907597] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1613 : certOK3 1301 [1613, 2475, 15984, 157988, 1158, 96, 2417907597] = true := ok1301_1613C.down
private def ok1301_1619C : PLift (certOK3 1301 [1619, 2470, 15925, 156241, 1158, 96, 2426890515] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1619 : certOK3 1301 [1619, 2470, 15925, 156241, 1158, 96, 2426890515] = true := ok1301_1619C.down
private def ok1301_1621C : PLift (certOK3 1301 [1621, 2469, 15905, 155664, 1158, 96, 2429884821] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1621 : certOK3 1301 [1621, 2469, 15905, 155664, 1158, 96, 2429884821] = true := ok1301_1621C.down
private def ok1301_1627C : PLift (certOK3 1301 [1627, 2464, 15846, 153950, 1158, 96, 2438867739] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1627 : certOK3 1301 [1627, 2464, 15846, 153950, 1158, 96, 2438867739] = true := ok1301_1627C.down
private def ok1301_1637C : PLift (certOK3 1301 [1637, 2456, 15750, 151149, 1158, 96, 2453839269] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1637 : certOK3 1301 [1637, 2456, 15750, 151149, 1158, 96, 2453839269] = true := ok1301_1637C.down
private def ok1301_1657C : PLift (certOK3 1301 [1657, 2442, 15560, 145748, 1158, 96, 2483782329] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1657 : certOK3 1301 [1657, 2442, 15560, 145748, 1158, 96, 2483782329] = true := ok1301_1657C.down
private def ok1301_1663C : PLift (certOK3 1301 [1663, 2437, 15504, 144178, 1158, 96, 2492765247] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1663 : certOK3 1301 [1663, 2437, 15504, 144178, 1158, 96, 2492765247] = true := ok1301_1663C.down
private def ok1301_1667C : PLift (certOK3 1301 [1667, 2434, 15466, 143144, 1158, 96, 2498753859] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1667 : certOK3 1301 [1667, 2434, 15466, 143144, 1158, 96, 2498753859] = true := ok1301_1667C.down
private def ok1301_1669C : PLift (certOK3 1301 [1669, 2433, 15448, 142631, 1158, 96, 2501748165] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1669 : certOK3 1301 [1669, 2433, 15448, 142631, 1158, 96, 2501748165] = true := ok1301_1669C.down
private def ok1301_1693C : PLift (certOK3 1301 [1693, 2416, 15229, 136658, 1158, 96, 2537679837] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1693 : certOK3 1301 [1693, 2416, 15229, 136658, 1158, 96, 2537679837] = true := ok1301_1693C.down
private def ok1301_1697C : PLift (certOK3 1301 [1697, 2414, 15193, 135695, 1158, 96, 2543668449] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1697 : certOK3 1301 [1697, 2414, 15193, 135695, 1158, 96, 2543668449] = true := ok1301_1697C.down
private def ok1301_1699C : PLift (certOK3 1301 [1699, 2412, 15175, 135217, 1158, 96, 2546662755] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1699 : certOK3 1301 [1699, 2412, 15175, 135217, 1158, 96, 2546662755] = true := ok1301_1699C.down
private def ok1301_1709C : PLift (certOK3 1301 [1709, 2406, 15087, 132860, 1158, 96, 2561634285] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1709 : certOK3 1301 [1709, 2406, 15087, 132860, 1158, 96, 2561634285] = true := ok1301_1709C.down
private def ok1301_1721C : PLift (certOK3 1301 [1721, 2398, 14981, 130103, 1158, 96, 2579600121] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1721 : certOK3 1301 [1721, 2398, 14981, 130103, 1158, 96, 2579600121] = true := ok1301_1721C.down
private def ok1301_1723C : PLift (certOK3 1301 [1723, 2397, 14964, 129651, 1158, 96, 2582594427] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1723 : certOK3 1301 [1723, 2397, 14964, 129651, 1158, 96, 2582594427] = true := ok1301_1723C.down
private def ok1301_1733C : PLift (certOK3 1301 [1733, 2390, 14878, 127422, 1158, 96, 2597565957] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1733 : certOK3 1301 [1733, 2390, 14878, 127422, 1158, 96, 2597565957] = true := ok1301_1733C.down
private def ok1301_1741C : PLift (certOK3 1301 [1741, 2385, 14809, 125676, 1158, 96, 2609543181] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1741 : certOK3 1301 [1741, 2385, 14809, 125676, 1158, 96, 2609543181] = true := ok1301_1741C.down
private def ok1301_1747C : PLift (certOK3 1301 [1747, 2381, 14759, 124387, 1158, 96, 2618526099] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1747 : certOK3 1301 [1747, 2381, 14759, 124387, 1158, 96, 2618526099] = true := ok1301_1747C.down
private def ok1301_1753C : PLift (certOK3 1301 [1753, 2378, 14708, 123115, 1158, 96, 2627509017] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1753 : certOK3 1301 [1753, 2378, 14708, 123115, 1158, 96, 2627509017] = true := ok1301_1753C.down
private def ok1301_1759C : PLift (certOK3 1301 [1759, 2374, 14658, 121861, 1158, 96, 2636491935] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1759 : certOK3 1301 [1759, 2374, 14658, 121861, 1158, 96, 2636491935] = true := ok1301_1759C.down
private def ok1301_1777C : PLift (certOK3 1301 [1777, 2363, 14510, 118199, 1158, 96, 2663440689] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1777 : certOK3 1301 [1777, 2363, 14510, 118199, 1158, 96, 2663440689] = true := ok1301_1777C.down
private def ok1301_1783C : PLift (certOK3 1301 [1783, 2360, 14461, 117011, 1158, 96, 2672423607] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1783 : certOK3 1301 [1783, 2360, 14461, 117011, 1158, 96, 2672423607] = true := ok1301_1783C.down
private def ok1301_1787C : PLift (certOK3 1301 [1787, 2357, 14428, 116228, 1158, 96, 2678412219] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1787 : certOK3 1301 [1787, 2357, 14428, 116228, 1158, 96, 2678412219] = true := ok1301_1787C.down
private def ok1301_1789C : PLift (certOK3 1301 [1789, 2356, 14412, 115839, 1158, 96, 2681406525] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1789 : certOK3 1301 [1789, 2356, 14412, 115839, 1158, 96, 2681406525] = true := ok1301_1789C.down
private def ok1301_1801C : PLift (certOK3 1301 [1801, 2349, 14316, 113542, 1158, 96, 2699372361] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1801 : certOK3 1301 [1801, 2349, 14316, 113542, 1158, 96, 2699372361] = true := ok1301_1801C.down
private def ok1301_1811C : PLift (certOK3 1301 [1811, 2344, 14237, 111673, 1158, 96, 2714343891] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1811 : certOK3 1301 [1811, 2344, 14237, 111673, 1158, 96, 2714343891] = true := ok1301_1811C.down
private def ok1301_1823C : PLift (certOK3 1301 [1823, 2337, 14144, 109485, 1158, 96, 2732309727] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1823 : certOK3 1301 [1823, 2337, 14144, 109485, 1158, 96, 2732309727] = true := ok1301_1823C.down
private def ok1301_1831C : PLift (certOK3 1301 [1831, 2333, 14082, 108058, 1158, 96, 2744286951] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1831 : certOK3 1301 [1831, 2333, 14082, 108058, 1158, 96, 2744286951] = true := ok1301_1831C.down
private def ok1301_1847C : PLift (certOK3 1301 [1847, 2324, 13960, 105277, 1158, 96, 2768241399] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1847 : certOK3 1301 [1847, 2324, 13960, 105277, 1158, 96, 2768241399] = true := ok1301_1847C.down
private def ok1301_1861C : PLift (certOK3 1301 [1861, 2317, 13855, 102921, 1158, 96, 2789201541] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1861 : certOK3 1301 [1861, 2317, 13855, 102921, 1158, 96, 2789201541] = true := ok1301_1861C.down
private def ok1301_1867C : PLift (certOK3 1301 [1867, 2314, 13810, 101933, 1158, 96, 2798184459] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1867 : certOK3 1301 [1867, 2314, 13810, 101933, 1158, 96, 2798184459] = true := ok1301_1867C.down
private def ok1301_1871C : PLift (certOK3 1301 [1871, 2312, 13781, 101281, 1158, 96, 2804173071] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1871 : certOK3 1301 [1871, 2312, 13781, 101281, 1158, 96, 2804173071] = true := ok1301_1871C.down
private def ok1301_1873C : PLift (certOK3 1301 [1873, 2311, 13766, 100958, 1158, 96, 2807167377] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1873 : certOK3 1301 [1873, 2311, 13766, 100958, 1158, 96, 2807167377] = true := ok1301_1873C.down
private def ok1301_1877C : PLift (certOK3 1301 [1877, 2309, 13737, 100314, 1158, 96, 2813155989] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1877 : certOK3 1301 [1877, 2309, 13737, 100314, 1158, 96, 2813155989] = true := ok1301_1877C.down
private def ok1301_1879C : PLift (certOK3 1301 [1879, 2308, 13722, 99995, 1158, 96, 2816150295] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1879 : certOK3 1301 [1879, 2308, 13722, 99995, 1158, 96, 2816150295] = true := ok1301_1879C.down
private def ok1301_1889C : PLift (certOK3 1301 [1889, 2303, 13650, 98417, 1158, 96, 2831121825] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1889 : certOK3 1301 [1889, 2303, 13650, 98417, 1158, 96, 2831121825] = true := ok1301_1889C.down
private def ok1301_1901C : PLift (certOK3 1301 [1901, 2297, 13564, 96567, 1158, 96, 2849087661] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1901 : certOK3 1301 [1901, 2297, 13564, 96567, 1158, 96, 2849087661] = true := ok1301_1901C.down
private def ok1301_1907C : PLift (certOK3 1301 [1907, 2294, 13521, 95659, 1158, 96, 2858070579] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1907 : certOK3 1301 [1907, 2294, 13521, 95659, 1158, 96, 2858070579] = true := ok1301_1907C.down
private def ok1301_1913C : PLift (certOK3 1301 [1913, 2291, 13479, 94763, 1158, 96, 2867053497] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1913 : certOK3 1301 [1913, 2291, 13479, 94763, 1158, 96, 2867053497] = true := ok1301_1913C.down
private def ok1301_1931C : PLift (certOK3 1301 [1931, 2282, 13353, 92140, 1158, 96, 2894002251] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1931 : certOK3 1301 [1931, 2282, 13353, 92140, 1158, 96, 2894002251] = true := ok1301_1931C.down
private def ok1301_1933C : PLift (certOK3 1301 [1933, 2281, 13339, 91855, 1158, 96, 2896996557] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1933 : certOK3 1301 [1933, 2281, 13339, 91855, 1158, 96, 2896996557] = true := ok1301_1933C.down
private def ok1301_1949C : PLift (certOK3 1301 [1949, 2274, 13230, 89613, 1158, 96, 2920951005] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1949 : certOK3 1301 [1949, 2274, 13230, 89613, 1158, 96, 2920951005] = true := ok1301_1949C.down
private def ok1301_1951C : PLift (certOK3 1301 [1951, 2273, 13216, 89338, 1158, 96, 2923945311] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1951 : certOK3 1301 [1951, 2273, 13216, 89338, 1158, 96, 2923945311] = true := ok1301_1951C.down
private def ok1301_1973C : PLift (certOK3 1301 [1973, 2263, 13069, 86386, 1158, 96, 2956882677] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1973 : certOK3 1301 [1973, 2263, 13069, 86386, 1158, 96, 2956882677] = true := ok1301_1973C.down
private def ok1301_1979C : PLift (certOK3 1301 [1979, 2261, 13029, 85603, 1158, 96, 2965865595] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1979 : certOK3 1301 [1979, 2261, 13029, 85603, 1158, 96, 2965865595] = true := ok1301_1979C.down
private def ok1301_1987C : PLift (certOK3 1301 [1987, 2257, 12977, 84574, 1158, 96, 2977842819] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1987 : certOK3 1301 [1987, 2257, 12977, 84574, 1158, 96, 2977842819] = true := ok1301_1987C.down
private def ok1301_1993C : PLift (certOK3 1301 [1993, 2255, 12938, 83814, 1158, 96, 2986825737] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1993 : certOK3 1301 [1993, 2255, 12938, 83814, 1158, 96, 2986825737] = true := ok1301_1993C.down
private def ok1301_1997C : PLift (certOK3 1301 [1997, 2253, 12912, 83312, 1158, 96, 2992814349] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1997 : certOK3 1301 [1997, 2253, 12912, 83312, 1158, 96, 2992814349] = true := ok1301_1997C.down
private def ok1301_1999C : PLift (certOK3 1301 [1999, 2252, 12899, 83062, 1158, 96, 2995808655] = true) := ⟨by decide +kernel⟩
private lemma ok1301_1999 : certOK3 1301 [1999, 2252, 12899, 83062, 1158, 96, 2995808655] = true := ok1301_1999C.down
private def ok1301_2003C : PLift (certOK3 1301 [2003, 2250, 12873, 82566, 1158, 96, 3001797267] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2003 : certOK3 1301 [2003, 2250, 12873, 82566, 1158, 96, 3001797267] = true := ok1301_2003C.down
private def ok1301_2011C : PLift (certOK3 1301 [2011, 2247, 12822, 81585, 1158, 96, 3013774491] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2011 : certOK3 1301 [2011, 2247, 12822, 81585, 1158, 96, 3013774491] = true := ok1301_2011C.down
private def ok1301_2017C : PLift (certOK3 1301 [2017, 2245, 12784, 80860, 1158, 96, 3022757409] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2017 : certOK3 1301 [2017, 2245, 12784, 80860, 1158, 96, 3022757409] = true := ok1301_2017C.down
private def ok1301_2027C : PLift (certOK3 1301 [2027, 2241, 12721, 79671, 1158, 96, 3037728939] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2027 : certOK3 1301 [2027, 2241, 12721, 79671, 1158, 96, 3037728939] = true := ok1301_2027C.down
private def ok1301_2029C : PLift (certOK3 1301 [2029, 2240, 12708, 79435, 1158, 96, 3040723245] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2029 : certOK3 1301 [2029, 2240, 12708, 79435, 1158, 96, 3040723245] = true := ok1301_2029C.down
private def ok1301_2039C : PLift (certOK3 1301 [2039, 2236, 12646, 78274, 1158, 96, 3055694775] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2039 : certOK3 1301 [2039, 2236, 12646, 78274, 1158, 96, 3055694775] = true := ok1301_2039C.down
private def ok1301_2053C : PLift (certOK3 1301 [2053, 2230, 12560, 76685, 1158, 96, 3076654917] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2053 : certOK3 1301 [2053, 2230, 12560, 76685, 1158, 96, 3076654917] = true := ok1301_2053C.down
private def ok1301_2063C : PLift (certOK3 1301 [2063, 2226, 12499, 75576, 1158, 96, 3091626447] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2063 : certOK3 1301 [2063, 2226, 12499, 75576, 1158, 96, 3091626447] = true := ok1301_2063C.down
private def ok1301_2069C : PLift (certOK3 1301 [2069, 2224, 12463, 74921, 1158, 96, 3100609365] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2069 : certOK3 1301 [2069, 2224, 12463, 74921, 1158, 96, 3100609365] = true := ok1301_2069C.down
private def ok1301_2081C : PLift (certOK3 1301 [2081, 2219, 12391, 73634, 1158, 96, 3118575201] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2081 : certOK3 1301 [2081, 2219, 12391, 73634, 1158, 96, 3118575201] = true := ok1301_2081C.down
private def ok1301_2083C : PLift (certOK3 1301 [2083, 2219, 12379, 73422, 1158, 96, 3121569507] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2083 : certOK3 1301 [2083, 2219, 12379, 73422, 1158, 96, 3121569507] = true := ok1301_2083C.down
private def ok1301_2087C : PLift (certOK3 1301 [2087, 2217, 12355, 73001, 1158, 96, 3127558119] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2087 : certOK3 1301 [2087, 2217, 12355, 73001, 1158, 96, 3127558119] = true := ok1301_2087C.down
private def ok1301_2089C : PLift (certOK3 1301 [2089, 2216, 12344, 72792, 1158, 96, 3130552425] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2089 : certOK3 1301 [2089, 2216, 12344, 72792, 1158, 96, 3130552425] = true := ok1301_2089C.down
private def ok1301_2099C : PLift (certOK3 1301 [2099, 2213, 12285, 71757, 1158, 96, 3145523955] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2099 : certOK3 1301 [2099, 2213, 12285, 71757, 1158, 96, 3145523955] = true := ok1301_2099C.down
private def ok1301_2111C : PLift (certOK3 1301 [2111, 2208, 12215, 70542, 1158, 96, 3163489791] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2111 : certOK3 1301 [2111, 2208, 12215, 70542, 1158, 96, 3163489791] = true := ok1301_2111C.down
private def ok1301_2113C : PLift (certOK3 1301 [2113, 2207, 12203, 70342, 1158, 96, 3166484097] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2113 : certOK3 1301 [2113, 2207, 12203, 70342, 1158, 96, 3166484097] = true := ok1301_2113C.down
private def ok1301_2129C : PLift (certOK3 1301 [2129, 2202, 12112, 68769, 1158, 96, 3190438545] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2129 : certOK3 1301 [2129, 2202, 12112, 68769, 1158, 96, 3190438545] = true := ok1301_2129C.down
private def ok1301_2131C : PLift (certOK3 1301 [2131, 2201, 12100, 68576, 1158, 96, 3193432851] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2131 : certOK3 1301 [2131, 2201, 12100, 68576, 1158, 96, 3193432851] = true := ok1301_2131C.down
private def ok1301_2137C : PLift (certOK3 1301 [2137, 2199, 12066, 68000, 1158, 96, 3202415769] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2137 : certOK3 1301 [2137, 2199, 12066, 68000, 1158, 96, 3202415769] = true := ok1301_2137C.down
private def ok1301_2141C : PLift (certOK3 1301 [2141, 2197, 12044, 67620, 1158, 96, 3208404381] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2141 : certOK3 1301 [2141, 2197, 12044, 67620, 1158, 96, 3208404381] = true := ok1301_2141C.down
private def ok1301_2143C : PLift (certOK3 1301 [2143, 2197, 12033, 67431, 1158, 96, 3211398687] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2143 : certOK3 1301 [2143, 2197, 12033, 67431, 1158, 96, 3211398687] = true := ok1301_2143C.down
private def ok1301_2153C : PLift (certOK3 1301 [2153, 2193, 11977, 66497, 1158, 96, 3226370217] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2153 : certOK3 1301 [2153, 2193, 11977, 66497, 1158, 96, 3226370217] = true := ok1301_2153C.down
private def ok1301_2161C : PLift (certOK3 1301 [2161, 2190, 11933, 65762, 1158, 96, 3238347441] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2161 : certOK3 1301 [2161, 2190, 11933, 65762, 1158, 96, 3238347441] = true := ok1301_2161C.down
private def ok1301_2179C : PLift (certOK3 1301 [2179, 2184, 11834, 64147, 1158, 96, 3265296195] = true) := ⟨by decide +kernel⟩
private lemma ok1301_2179 : certOK3 1301 [2179, 2184, 11834, 64147, 1158, 96, 3265296195] = true := ok1301_2179C.down

private def window1301C : PLift (windowOK4 1301 1303 2182 [1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1301 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] (1301 + 2) 4 (10^21) := by
  refine linkG4 window1301C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1301_1303, boxG3 ok1301_1307, boxG3 ok1301_1319, boxG3 ok1301_1321, boxG3 ok1301_1327, boxG3 ok1301_1361, boxG3E ok1301_1367 eq1301_1367, boxG3 ok1301_1373, boxG3 ok1301_1381, boxG3 ok1301_1399, boxG3 ok1301_1409, boxG3 ok1301_1423, boxG3 ok1301_1427, boxG3 ok1301_1429, boxG3 ok1301_1433, boxG3 ok1301_1439, boxG3 ok1301_1447, boxG3 ok1301_1451, boxG3 ok1301_1453, boxG3 ok1301_1459, boxG3 ok1301_1471, boxG3 ok1301_1481, boxG3 ok1301_1483, boxG3 ok1301_1487, boxG3 ok1301_1489, boxG3 ok1301_1493, boxG3 ok1301_1499, boxG3 ok1301_1511, boxG3 ok1301_1523, boxG3 ok1301_1531, boxG3 ok1301_1543, boxG3 ok1301_1549, boxG3 ok1301_1553, boxG3 ok1301_1559, boxG3 ok1301_1567, boxG3 ok1301_1571, boxG3 ok1301_1579, boxG3 ok1301_1583, boxG3 ok1301_1597, boxG3 ok1301_1601, boxG3 ok1301_1607, boxG3 ok1301_1609, boxG3 ok1301_1613, boxG3 ok1301_1619, boxG3 ok1301_1621, boxG3 ok1301_1627, boxG3 ok1301_1637, boxG3 ok1301_1657, boxG3 ok1301_1663, boxG3 ok1301_1667, boxG3 ok1301_1669, boxG3 ok1301_1693, boxG3 ok1301_1697, boxG3 ok1301_1699, boxG3 ok1301_1709, boxG3 ok1301_1721, boxG3 ok1301_1723, boxG3 ok1301_1733, boxG3 ok1301_1741, boxG3 ok1301_1747, boxG3 ok1301_1753, boxG3 ok1301_1759, boxG3 ok1301_1777, boxG3 ok1301_1783, boxG3 ok1301_1787, boxG3 ok1301_1789, boxG3 ok1301_1801, boxG3 ok1301_1811, boxG3 ok1301_1823, boxG3 ok1301_1831, boxG3 ok1301_1847, boxG3 ok1301_1861, boxG3 ok1301_1867, boxG3 ok1301_1871, boxG3 ok1301_1873, boxG3 ok1301_1877, boxG3 ok1301_1879, boxG3 ok1301_1889, boxG3 ok1301_1901, boxG3 ok1301_1907, boxG3 ok1301_1913, boxG3 ok1301_1931, boxG3 ok1301_1933, boxG3 ok1301_1949, boxG3 ok1301_1951, boxG3 ok1301_1973, boxG3 ok1301_1979, boxG3 ok1301_1987, boxG3 ok1301_1993, boxG3 ok1301_1997, boxG3 ok1301_1999, boxG3 ok1301_2003, boxG3 ok1301_2011, boxG3 ok1301_2017, boxG3 ok1301_2027, boxG3 ok1301_2029, boxG3 ok1301_2039, boxG3 ok1301_2053, boxG3 ok1301_2063, boxG3 ok1301_2069, boxG3 ok1301_2081, boxG3 ok1301_2083, boxG3 ok1301_2087, boxG3 ok1301_2089, boxG3 ok1301_2099, boxG3 ok1301_2111, boxG3 ok1301_2113, boxG3 ok1301_2129, boxG3 ok1301_2131, boxG3 ok1301_2137, boxG3 ok1301_2141, boxG3 ok1301_2143, boxG3 ok1301_2153, boxG3 ok1301_2161, boxG3 ok1301_2179]

private def eq1303_1307_0C : PLift ([2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579].all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1303 * 1307) * x) 19708 2454 x) = true) := ⟨by decide +kernel⟩
private def eq1303_1307_1C : PLift ([2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803].all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1303 * 1307) * x) 19708 2454 x) = true) := ⟨by decide +kernel⟩
private lemma eq1303_1307 : ∀ xs ∈ [[2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579], [2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]], xs.all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1307 + 1) * (x + 1)) (2 * (1155 * 1303 * 1307) * x) 19708 2454 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  exacts [eq1303_1307_0C.down, eq1303_1307_1C.down]
private def ok1303_1307C : PLift (certOK3E 1303 2454 [[2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579], [2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]] [1307, 2809, 19708, 296249, 3768, 314, 1962786873, 2454] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1307 : certOK3E 1303 2454 [[2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579], [2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]] [1307, 2809, 19708, 296249, 3768, 314, 1962786873, 2454] = true := ok1303_1307C.down
private def ok1303_1319C : PLift (certOK3 1303 [1319, 2791, 19529, 288248, 3780, 315, 1980780285] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1319 : certOK3 1303 [1319, 2791, 19529, 288248, 3780, 315, 1980780285] = true := ok1303_1319C.down
private def eq1303_1321_0C : PLift ([2617, 2621].all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1321 + 1) * (x + 1)) (2 * (1155 * 1303 * 1321) * x) 19499 3774 x) = true) := ⟨by decide +kernel⟩
private lemma eq1303_1321 : ∀ xs ∈ [[2617, 2621]], xs.all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1321 + 1) * (x + 1)) (2 * (1155 * 1303 * 1321) * x) 19499 3774 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1303_1321_0C.down]
private def ok1303_1321C : PLift (certOK3E 1303 3774 [[2617, 2621]] [1321, 2788, 19499, 286943, 3782, 315, 1983779187, 3774] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1321 : certOK3E 1303 3774 [[2617, 2621]] [1321, 2788, 19499, 286943, 3782, 315, 1983779187, 3774] = true := ok1303_1321C.down
private def ok1303_1327C : PLift (certOK3 1303 [1327, 2779, 19411, 283074, 3788, 316, 1992775893] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1327 : certOK3 1303 [1327, 2779, 19411, 283074, 3788, 316, 1992775893] = true := ok1303_1327C.down
private def ok1303_1361C : PLift (certOK3 1303 [1361, 2731, 18927, 262414, 3822, 318, 2043757227] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1361 : certOK3 1303 [1361, 2731, 18927, 262414, 3822, 318, 2043757227] = true := ok1303_1361C.down
private def eq1303_1367_0C : PLift ([2671].all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1303 * 1367) * x) 18844 3822 x) = true) := ⟨by decide +kernel⟩
private lemma eq1303_1367 : ∀ xs ∈ [[2671]], xs.all (fun x =>
    eqXPQ (2304 * (1303 + 1) * (1367 + 1) * (x + 1)) (2 * (1155 * 1303 * 1367) * x) 18844 3822 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1303_1367_0C.down]
private def ok1303_1367C : PLift (certOK3E 1303 3822 [[2671]] [1367, 2723, 18844, 258979, 3828, 319, 2052753933, 3822] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1367 : certOK3E 1303 3822 [[2671]] [1367, 2723, 18844, 258979, 3828, 319, 2052753933, 3822] = true := ok1303_1367C.down
private def ok1303_1373C : PLift (certOK3 1303 [1373, 2715, 18761, 255604, 3834, 319, 2061750639] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1373 : certOK3 1303 [1373, 2715, 18761, 255604, 3834, 319, 2061750639] = true := ok1303_1373C.down
private def ok1303_1381C : PLift (certOK3 1303 [1381, 2705, 18653, 251194, 3842, 320, 2073746247] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1381 : certOK3 1303 [1381, 2705, 18653, 251194, 3842, 320, 2073746247] = true := ok1303_1381C.down
private def ok1303_1399C : PLift (certOK3 1303 [1399, 2682, 18413, 241636, 3860, 322, 2100736365] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1399 : certOK3 1303 [1399, 2682, 18413, 241636, 3860, 322, 2100736365] = true := ok1303_1399C.down
private def ok1303_1409C : PLift (certOK3 1303 [1409, 2670, 18282, 236534, 3870, 322, 2115730875] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1409 : certOK3 1303 [1409, 2670, 18282, 236534, 3870, 322, 2115730875] = true := ok1303_1409C.down
private def ok1303_1423C : PLift (certOK3 1303 [1423, 2654, 18103, 229631, 3884, 324, 2136723189] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1423 : certOK3 1303 [1423, 2654, 18103, 229631, 3884, 324, 2136723189] = true := ok1303_1423C.down
private def ok1303_1427C : PLift (certOK3 1303 [1427, 2649, 18052, 227708, 3888, 324, 2142720993] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1427 : certOK3 1303 [1427, 2649, 18052, 227708, 3888, 324, 2142720993] = true := ok1303_1427C.down
private def ok1303_1429C : PLift (certOK3 1303 [1429, 2647, 18027, 226755, 3890, 324, 2145719895] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1429 : certOK3 1303 [1429, 2647, 18027, 226755, 3890, 324, 2145719895] = true := ok1303_1429C.down
private def ok1303_1433C : PLift (certOK3 1303 [1433, 2642, 17976, 224864, 3894, 324, 2151717699] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1433 : certOK3 1303 [1433, 2642, 17976, 224864, 3894, 324, 2151717699] = true := ok1303_1433C.down
private def ok1303_1439C : PLift (certOK3 1303 [1439, 2636, 17901, 222067, 3900, 325, 2160714405] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1439 : certOK3 1303 [1439, 2636, 17901, 222067, 3900, 325, 2160714405] = true := ok1303_1439C.down
private def ok1303_1447C : PLift (certOK3 1303 [1447, 2627, 17802, 218409, 3908, 326, 2172710013] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1447 : certOK3 1303 [1447, 2627, 17802, 218409, 3908, 326, 2172710013] = true := ok1303_1447C.down
private def ok1303_1451C : PLift (certOK3 1303 [1451, 2622, 17753, 216610, 3912, 326, 2178707817] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1451 : certOK3 1303 [1451, 2622, 17753, 216610, 3912, 326, 2178707817] = true := ok1303_1451C.down
private def ok1303_1453C : PLift (certOK3 1303 [1453, 2620, 17729, 215718, 3909, 326, 2181706719] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1453 : certOK3 1303 [1453, 2620, 17729, 215718, 3909, 326, 2181706719] = true := ok1303_1453C.down
private def ok1303_1459C : PLift (certOK3 1303 [1459, 2614, 17656, 213071, 1158, 96, 2190703425] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1459 : certOK3 1303 [1459, 2614, 17656, 213071, 1158, 96, 2190703425] = true := ok1303_1459C.down
private def ok1303_1471C : PLift (certOK3 1303 [1471, 2601, 17512, 207906, 1158, 96, 2208696837] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1471 : certOK3 1303 [1471, 2601, 17512, 207906, 1158, 96, 2208696837] = true := ok1303_1471C.down
private def ok1303_1481C : PLift (certOK3 1303 [1481, 2591, 17394, 203729, 1158, 96, 2223691347] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1481 : certOK3 1303 [1481, 2591, 17394, 203729, 1158, 96, 2223691347] = true := ok1303_1481C.down
private def ok1303_1483C : PLift (certOK3 1303 [1483, 2589, 17371, 202907, 1158, 96, 2226690249] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1483 : certOK3 1303 [1483, 2589, 17371, 202907, 1158, 96, 2226690249] = true := ok1303_1483C.down
private def ok1303_1487C : PLift (certOK3 1303 [1487, 2585, 17324, 201276, 1158, 96, 2232688053] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1487 : certOK3 1303 [1487, 2585, 17324, 201276, 1158, 96, 2232688053] = true := ok1303_1487C.down
private def ok1303_1489C : PLift (certOK3 1303 [1489, 2583, 17301, 200467, 1158, 96, 2235686955] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1489 : certOK3 1303 [1489, 2583, 17301, 200467, 1158, 96, 2235686955] = true := ok1303_1489C.down
private def ok1303_1493C : PLift (certOK3 1303 [1493, 2579, 17254, 198862, 1158, 96, 2241684759] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1493 : certOK3 1303 [1493, 2579, 17254, 198862, 1158, 96, 2241684759] = true := ok1303_1493C.down
private def ok1303_1499C : PLift (certOK3 1303 [1499, 2573, 17185, 196487, 1158, 96, 2250681465] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1499 : certOK3 1303 [1499, 2573, 17185, 196487, 1158, 96, 2250681465] = true := ok1303_1499C.down
private def ok1303_1511C : PLift (certOK3 1303 [1511, 2561, 17049, 191849, 1158, 96, 2268674877] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1511 : certOK3 1303 [1511, 2561, 17049, 191849, 1158, 96, 2268674877] = true := ok1303_1511C.down
private def ok1303_1523C : PLift (certOK3 1303 [1523, 2550, 16915, 187355, 1158, 96, 2286668289] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1523 : certOK3 1303 [1523, 2550, 16915, 187355, 1158, 96, 2286668289] = true := ok1303_1523C.down
private def ok1303_1531C : PLift (certOK3 1303 [1531, 2542, 16826, 184437, 1158, 96, 2298663897] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1531 : certOK3 1303 [1531, 2542, 16826, 184437, 1158, 96, 2298663897] = true := ok1303_1531C.down
private def ok1303_1543C : PLift (certOK3 1303 [1543, 2531, 16696, 180173, 1158, 96, 2316657309] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1543 : certOK3 1303 [1543, 2531, 16696, 180173, 1158, 96, 2316657309] = true := ok1303_1543C.down
private def ok1303_1549C : PLift (certOK3 1303 [1549, 2526, 16631, 178090, 1158, 96, 2325654015] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1549 : certOK3 1303 [1549, 2526, 16631, 178090, 1158, 96, 2325654015] = true := ok1303_1549C.down
private def ok1303_1553C : PLift (certOK3 1303 [1553, 2522, 16588, 176719, 1158, 96, 2331651819] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1553 : certOK3 1303 [1553, 2522, 16588, 176719, 1158, 96, 2331651819] = true := ok1303_1553C.down
private def ok1303_1559C : PLift (certOK3 1303 [1559, 2517, 16524, 174690, 1158, 96, 2340648525] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1559 : certOK3 1303 [1559, 2517, 16524, 174690, 1158, 96, 2340648525] = true := ok1303_1559C.down
private def ok1303_1567C : PLift (certOK3 1303 [1567, 2510, 16440, 172031, 1158, 96, 2352644133] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1567 : certOK3 1303 [1567, 2510, 16440, 172031, 1158, 96, 2352644133] = true := ok1303_1567C.down
private def ok1303_1571C : PLift (certOK3 1303 [1571, 2507, 16398, 170722, 1158, 96, 2358641937] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1571 : certOK3 1303 [1571, 2507, 16398, 170722, 1158, 96, 2358641937] = true := ok1303_1571C.down
private def ok1303_1579C : PLift (certOK3 1303 [1579, 2500, 16315, 168143, 1158, 96, 2370637545] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1579 : certOK3 1303 [1579, 2500, 16315, 168143, 1158, 96, 2370637545] = true := ok1303_1579C.down
private def ok1303_1583C : PLift (certOK3 1303 [1583, 2497, 16274, 166874, 1158, 96, 2376635349] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1583 : certOK3 1303 [1583, 2497, 16274, 166874, 1158, 96, 2376635349] = true := ok1303_1583C.down
private def ok1303_1597C : PLift (certOK3 1303 [1597, 2485, 16131, 162529, 1158, 96, 2397627663] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1597 : certOK3 1303 [1597, 2485, 16131, 162529, 1158, 96, 2397627663] = true := ok1303_1597C.down
private def ok1303_1601C : PLift (certOK3 1303 [1601, 2482, 16091, 161315, 1158, 96, 2403625467] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1601 : certOK3 1303 [1601, 2482, 16091, 161315, 1158, 96, 2403625467] = true := ok1303_1601C.down
private def ok1303_1607C : PLift (certOK3 1303 [1607, 2477, 16031, 159517, 1158, 96, 2412622173] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1607 : certOK3 1303 [1607, 2477, 16031, 159517, 1158, 96, 2412622173] = true := ok1303_1607C.down
private def ok1303_1609C : PLift (certOK3 1303 [1609, 2476, 16011, 158924, 1158, 96, 2415621075] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1609 : certOK3 1303 [1609, 2476, 16011, 158924, 1158, 96, 2415621075] = true := ok1303_1609C.down
private def ok1303_1613C : PLift (certOK3 1303 [1613, 2472, 15972, 157746, 1158, 96, 2421618879] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1613 : certOK3 1303 [1613, 2472, 15972, 157746, 1158, 96, 2421618879] = true := ok1303_1613C.down
private def ok1303_1619C : PLift (certOK3 1303 [1619, 2468, 15912, 156001, 1158, 96, 2430615585] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1619 : certOK3 1303 [1619, 2468, 15912, 156001, 1158, 96, 2430615585] = true := ok1303_1619C.down
private def ok1303_1621C : PLift (certOK3 1303 [1621, 2466, 15893, 155425, 1158, 96, 2433614487] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1621 : certOK3 1303 [1621, 2466, 15893, 155425, 1158, 96, 2433614487] = true := ok1303_1621C.down
private def ok1303_1627C : PLift (certOK3 1303 [1627, 2462, 15834, 153714, 1158, 96, 2442611193] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1627 : certOK3 1303 [1627, 2462, 15834, 153714, 1158, 96, 2442611193] = true := ok1303_1627C.down
private def ok1303_1637C : PLift (certOK3 1303 [1637, 2454, 15738, 150917, 1158, 96, 2457605703] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1637 : certOK3 1303 [1637, 2454, 15738, 150917, 1158, 96, 2457605703] = true := ok1303_1637C.down
private def ok1303_1657C : PLift (certOK3 1303 [1657, 2439, 15548, 145525, 1158, 96, 2487594723] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1657 : certOK3 1303 [1657, 2439, 15548, 145525, 1158, 96, 2487594723] = true := ok1303_1657C.down
private def ok1303_1663C : PLift (certOK3 1303 [1663, 2435, 15492, 143957, 1158, 96, 2496591429] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1663 : certOK3 1303 [1663, 2435, 15492, 143957, 1158, 96, 2496591429] = true := ok1303_1663C.down
private def ok1303_1667C : PLift (certOK3 1303 [1667, 2432, 15454, 142925, 1158, 96, 2502589233] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1667 : certOK3 1303 [1667, 2432, 15454, 142925, 1158, 96, 2502589233] = true := ok1303_1667C.down
private def ok1303_1669C : PLift (certOK3 1303 [1669, 2431, 15436, 142412, 1158, 96, 2505588135] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1669 : certOK3 1303 [1669, 2431, 15436, 142412, 1158, 96, 2505588135] = true := ok1303_1669C.down
private def ok1303_1693C : PLift (certOK3 1303 [1693, 2414, 15217, 136448, 1158, 96, 2541574959] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1693 : certOK3 1303 [1693, 2414, 15217, 136448, 1158, 96, 2541574959] = true := ok1303_1693C.down
private def ok1303_1697C : PLift (certOK3 1303 [1697, 2411, 15181, 135486, 1158, 96, 2547572763] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1697 : certOK3 1303 [1697, 2411, 15181, 135486, 1158, 96, 2547572763] = true := ok1303_1697C.down
private def ok1303_1699C : PLift (certOK3 1303 [1699, 2410, 15164, 135009, 1158, 96, 2550571665] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1699 : certOK3 1303 [1699, 2410, 15164, 135009, 1158, 96, 2550571665] = true := ok1303_1699C.down
private def ok1303_1709C : PLift (certOK3 1303 [1709, 2403, 15075, 132656, 1158, 96, 2565566175] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1709 : certOK3 1303 [1709, 2403, 15075, 132656, 1158, 96, 2565566175] = true := ok1303_1709C.down
private def ok1303_1721C : PLift (certOK3 1303 [1721, 2396, 14970, 129903, 1158, 96, 2583559587] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1721 : certOK3 1303 [1721, 2396, 14970, 129903, 1158, 96, 2583559587] = true := ok1303_1721C.down
private def ok1303_1723C : PLift (certOK3 1303 [1723, 2394, 14953, 129452, 1158, 96, 2586558489] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1723 : certOK3 1303 [1723, 2394, 14953, 129452, 1158, 96, 2586558489] = true := ok1303_1723C.down
private def ok1303_1733C : PLift (certOK3 1303 [1733, 2388, 14866, 127226, 1158, 96, 2601552999] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1733 : certOK3 1303 [1733, 2388, 14866, 127226, 1158, 96, 2601552999] = true := ok1303_1733C.down
private def ok1303_1741C : PLift (certOK3 1303 [1741, 2383, 14798, 125483, 1158, 96, 2613548607] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1741 : certOK3 1303 [1741, 2383, 14798, 125483, 1158, 96, 2613548607] = true := ok1303_1741C.down
private def ok1303_1747C : PLift (certOK3 1303 [1747, 2379, 14747, 124196, 1158, 96, 2622545313] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1747 : certOK3 1303 [1747, 2379, 14747, 124196, 1158, 96, 2622545313] = true := ok1303_1747C.down
private def ok1303_1753C : PLift (certOK3 1303 [1753, 2375, 14697, 122926, 1158, 96, 2631542019] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1753 : certOK3 1303 [1753, 2375, 14697, 122926, 1158, 96, 2631542019] = true := ok1303_1753C.down
private def ok1303_1759C : PLift (certOK3 1303 [1759, 2372, 14647, 121674, 1158, 96, 2640538725] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1759 : certOK3 1303 [1759, 2372, 14647, 121674, 1158, 96, 2640538725] = true := ok1303_1759C.down
private def ok1303_1777C : PLift (certOK3 1303 [1777, 2361, 14498, 118018, 1158, 96, 2667528843] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1777 : certOK3 1303 [1777, 2361, 14498, 118018, 1158, 96, 2667528843] = true := ok1303_1777C.down
private def ok1303_1783C : PLift (certOK3 1303 [1783, 2357, 14450, 116832, 1158, 96, 2676525549] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1783 : certOK3 1303 [1783, 2357, 14450, 116832, 1158, 96, 2676525549] = true := ok1303_1783C.down
private def ok1303_1787C : PLift (certOK3 1303 [1787, 2355, 14417, 116050, 1158, 96, 2682523353] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1787 : certOK3 1303 [1787, 2355, 14417, 116050, 1158, 96, 2682523353] = true := ok1303_1787C.down
private def ok1303_1789C : PLift (certOK3 1303 [1789, 2354, 14401, 115662, 1158, 96, 2685522255] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1789 : certOK3 1303 [1789, 2354, 14401, 115662, 1158, 96, 2685522255] = true := ok1303_1789C.down
private def ok1303_1801C : PLift (certOK3 1303 [1801, 2347, 14305, 113368, 1158, 96, 2703515667] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1801 : certOK3 1303 [1801, 2347, 14305, 113368, 1158, 96, 2703515667] = true := ok1303_1801C.down
private def ok1303_1811C : PLift (certOK3 1303 [1811, 2341, 14226, 111502, 1158, 96, 2718510177] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1811 : certOK3 1303 [1811, 2341, 14226, 111502, 1158, 96, 2718510177] = true := ok1303_1811C.down
private def ok1303_1823C : PLift (certOK3 1303 [1823, 2335, 14133, 109317, 1158, 96, 2736503589] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1823 : certOK3 1303 [1823, 2335, 14133, 109317, 1158, 96, 2736503589] = true := ok1303_1823C.down
private def ok1303_1831C : PLift (certOK3 1303 [1831, 2330, 14071, 107892, 1158, 96, 2748499197] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1831 : certOK3 1303 [1831, 2330, 14071, 107892, 1158, 96, 2748499197] = true := ok1303_1831C.down
private def ok1303_1847C : PLift (certOK3 1303 [1847, 2322, 13949, 105115, 1158, 96, 2772490413] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1847 : certOK3 1303 [1847, 2322, 13949, 105115, 1158, 96, 2772490413] = true := ok1303_1847C.down
private def ok1303_1861C : PLift (certOK3 1303 [1861, 2315, 13844, 102763, 1158, 96, 2793482727] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1861 : certOK3 1303 [1861, 2315, 13844, 102763, 1158, 96, 2793482727] = true := ok1303_1861C.down
private def ok1303_1867C : PLift (certOK3 1303 [1867, 2312, 13800, 101777, 1158, 96, 2802479433] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1867 : certOK3 1303 [1867, 2312, 13800, 101777, 1158, 96, 2802479433] = true := ok1303_1867C.down
private def ok1303_1871C : PLift (certOK3 1303 [1871, 2310, 13770, 101126, 1158, 96, 2808477237] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1871 : certOK3 1303 [1871, 2310, 13770, 101126, 1158, 96, 2808477237] = true := ok1303_1871C.down
private def ok1303_1873C : PLift (certOK3 1303 [1873, 2309, 13756, 100803, 1158, 96, 2811476139] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1873 : certOK3 1303 [1873, 2309, 13756, 100803, 1158, 96, 2811476139] = true := ok1303_1873C.down
private def ok1303_1877C : PLift (certOK3 1303 [1877, 2306, 13726, 100160, 1158, 96, 2817473943] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1877 : certOK3 1303 [1877, 2306, 13726, 100160, 1158, 96, 2817473943] = true := ok1303_1877C.down
private def ok1303_1879C : PLift (certOK3 1303 [1879, 2305, 13712, 99841, 1158, 96, 2820472845] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1879 : certOK3 1303 [1879, 2305, 13712, 99841, 1158, 96, 2820472845] = true := ok1303_1879C.down
private def ok1303_1889C : PLift (certOK3 1303 [1889, 2300, 13639, 98266, 1158, 96, 2835467355] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1889 : certOK3 1303 [1889, 2300, 13639, 98266, 1158, 96, 2835467355] = true := ok1303_1889C.down
private def ok1303_1901C : PLift (certOK3 1303 [1901, 2295, 13553, 96418, 1158, 96, 2853460767] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1901 : certOK3 1303 [1901, 2295, 13553, 96418, 1158, 96, 2853460767] = true := ok1303_1901C.down
private def ok1303_1907C : PLift (certOK3 1303 [1907, 2292, 13511, 95512, 1158, 96, 2862457473] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1907 : certOK3 1303 [1907, 2292, 13511, 95512, 1158, 96, 2862457473] = true := ok1303_1907C.down
private def ok1303_1913C : PLift (certOK3 1303 [1913, 2289, 13468, 94617, 1158, 96, 2871454179] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1913 : certOK3 1303 [1913, 2289, 13468, 94617, 1158, 96, 2871454179] = true := ok1303_1913C.down
private def ok1303_1931C : PLift (certOK3 1303 [1931, 2280, 13343, 91999, 1158, 96, 2898444297] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1931 : certOK3 1303 [1931, 2280, 13343, 91999, 1158, 96, 2898444297] = true := ok1303_1931C.down
private def ok1303_1933C : PLift (certOK3 1303 [1933, 2279, 13329, 91714, 1158, 96, 2901443199] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1933 : certOK3 1303 [1933, 2279, 13329, 91714, 1158, 96, 2901443199] = true := ok1303_1933C.down
private def ok1303_1949C : PLift (certOK3 1303 [1949, 2272, 13220, 89476, 1158, 96, 2925434415] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1949 : certOK3 1303 [1949, 2272, 13220, 89476, 1158, 96, 2925434415] = true := ok1303_1949C.down
private def ok1303_1951C : PLift (certOK3 1303 [1951, 2271, 13206, 89201, 1158, 96, 2928433317] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1951 : certOK3 1303 [1951, 2271, 13206, 89201, 1158, 96, 2928433317] = true := ok1303_1951C.down
private def ok1303_1973C : PLift (certOK3 1303 [1973, 2261, 13059, 86253, 1158, 96, 2961421239] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1973 : certOK3 1303 [1973, 2261, 13059, 86253, 1158, 96, 2961421239] = true := ok1303_1973C.down
private def ok1303_1979C : PLift (certOK3 1303 [1979, 2259, 13019, 85472, 1158, 96, 2970417945] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1979 : certOK3 1303 [1979, 2259, 13019, 85472, 1158, 96, 2970417945] = true := ok1303_1979C.down
private def ok1303_1987C : PLift (certOK3 1303 [1987, 2255, 12967, 84445, 1158, 96, 2982413553] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1987 : certOK3 1303 [1987, 2255, 12967, 84445, 1158, 96, 2982413553] = true := ok1303_1987C.down
private def ok1303_1993C : PLift (certOK3 1303 [1993, 2253, 12928, 83685, 1158, 96, 2991410259] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1993 : certOK3 1303 [1993, 2253, 12928, 83685, 1158, 96, 2991410259] = true := ok1303_1993C.down
private def ok1303_1997C : PLift (certOK3 1303 [1997, 2251, 12902, 83184, 1158, 96, 2997408063] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1997 : certOK3 1303 [1997, 2251, 12902, 83184, 1158, 96, 2997408063] = true := ok1303_1997C.down
private def ok1303_1999C : PLift (certOK3 1303 [1999, 2250, 12889, 82935, 1158, 96, 3000406965] = true) := ⟨by decide +kernel⟩
private lemma ok1303_1999 : certOK3 1303 [1999, 2250, 12889, 82935, 1158, 96, 3000406965] = true := ok1303_1999C.down
private def ok1303_2003C : PLift (certOK3 1303 [2003, 2248, 12863, 82439, 1158, 96, 3006404769] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2003 : certOK3 1303 [2003, 2248, 12863, 82439, 1158, 96, 3006404769] = true := ok1303_2003C.down
private def ok1303_2011C : PLift (certOK3 1303 [2011, 2245, 12812, 81460, 1158, 96, 3018400377] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2011 : certOK3 1303 [2011, 2245, 12812, 81460, 1158, 96, 3018400377] = true := ok1303_2011C.down
private def ok1303_2017C : PLift (certOK3 1303 [2017, 2243, 12774, 80736, 1158, 96, 3027397083] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2017 : certOK3 1303 [2017, 2243, 12774, 80736, 1158, 96, 3027397083] = true := ok1303_2017C.down
private def ok1303_2027C : PLift (certOK3 1303 [2027, 2239, 12711, 79548, 1158, 96, 3042391593] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2027 : certOK3 1303 [2027, 2239, 12711, 79548, 1158, 96, 3042391593] = true := ok1303_2027C.down
private def ok1303_2029C : PLift (certOK3 1303 [2029, 2238, 12699, 79313, 1158, 96, 3045390495] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2029 : certOK3 1303 [2029, 2238, 12699, 79313, 1158, 96, 3045390495] = true := ok1303_2029C.down
private def ok1303_2039C : PLift (certOK3 1303 [2039, 2234, 12636, 78153, 1158, 96, 3060385005] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2039 : certOK3 1303 [2039, 2234, 12636, 78153, 1158, 96, 3060385005] = true := ok1303_2039C.down
private def ok1303_2053C : PLift (certOK3 1303 [2053, 2228, 12550, 76567, 1158, 96, 3081377319] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2053 : certOK3 1303 [2053, 2228, 12550, 76567, 1158, 96, 3081377319] = true := ok1303_2053C.down
private def ok1303_2063C : PLift (certOK3 1303 [2063, 2224, 12489, 75460, 1158, 96, 3096371829] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2063 : certOK3 1303 [2063, 2224, 12489, 75460, 1158, 96, 3096371829] = true := ok1303_2063C.down
private def ok1303_2069C : PLift (certOK3 1303 [2069, 2222, 12453, 74806, 1158, 96, 3105368535] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2069 : certOK3 1303 [2069, 2222, 12453, 74806, 1158, 96, 3105368535] = true := ok1303_2069C.down
private def ok1303_2081C : PLift (certOK3 1303 [2081, 2217, 12382, 73521, 1158, 96, 3123361947] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2081 : certOK3 1303 [2081, 2217, 12382, 73521, 1158, 96, 3123361947] = true := ok1303_2081C.down
private def ok1303_2083C : PLift (certOK3 1303 [2083, 2217, 12370, 73309, 1158, 96, 3126360849] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2083 : certOK3 1303 [2083, 2217, 12370, 73309, 1158, 96, 3126360849] = true := ok1303_2083C.down
private def ok1303_2087C : PLift (certOK3 1303 [2087, 2215, 12346, 72889, 1158, 96, 3132358653] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2087 : certOK3 1303 [2087, 2215, 12346, 72889, 1158, 96, 3132358653] = true := ok1303_2087C.down
private def ok1303_2089C : PLift (certOK3 1303 [2089, 2214, 12334, 72680, 1158, 96, 3135357555] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2089 : certOK3 1303 [2089, 2214, 12334, 72680, 1158, 96, 3135357555] = true := ok1303_2089C.down
private def ok1303_2099C : PLift (certOK3 1303 [2099, 2211, 12275, 71647, 1158, 96, 3150352065] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2099 : certOK3 1303 [2099, 2211, 12275, 71647, 1158, 96, 3150352065] = true := ok1303_2099C.down
private def ok1303_2111C : PLift (certOK3 1303 [2111, 2206, 12206, 70433, 1158, 96, 3168345477] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2111 : certOK3 1303 [2111, 2206, 12206, 70433, 1158, 96, 3168345477] = true := ok1303_2111C.down
private def ok1303_2113C : PLift (certOK3 1303 [2113, 2205, 12194, 70234, 1158, 96, 3171344379] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2113 : certOK3 1303 [2113, 2205, 12194, 70234, 1158, 96, 3171344379] = true := ok1303_2113C.down
private def ok1303_2129C : PLift (certOK3 1303 [2129, 2200, 12103, 68664, 1158, 96, 3195335595] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2129 : certOK3 1303 [2129, 2200, 12103, 68664, 1158, 96, 3195335595] = true := ok1303_2129C.down
private def ok1303_2131C : PLift (certOK3 1303 [2131, 2199, 12091, 68471, 1158, 96, 3198334497] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2131 : certOK3 1303 [2131, 2199, 12091, 68471, 1158, 96, 3198334497] = true := ok1303_2131C.down
private def ok1303_2137C : PLift (certOK3 1303 [2137, 2197, 12057, 67896, 1158, 96, 3207331203] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2137 : certOK3 1303 [2137, 2197, 12057, 67896, 1158, 96, 3207331203] = true := ok1303_2137C.down
private def ok1303_2141C : PLift (certOK3 1303 [2141, 2195, 12035, 67517, 1158, 96, 3213329007] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2141 : certOK3 1303 [2141, 2195, 12035, 67517, 1158, 96, 3213329007] = true := ok1303_2141C.down
private def ok1303_2143C : PLift (certOK3 1303 [2143, 2195, 12023, 67328, 1158, 96, 3216327909] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2143 : certOK3 1303 [2143, 2195, 12023, 67328, 1158, 96, 3216327909] = true := ok1303_2143C.down
private def ok1303_2153C : PLift (certOK3 1303 [2153, 2191, 11968, 66395, 1158, 96, 3231322419] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2153 : certOK3 1303 [2153, 2191, 11968, 66395, 1158, 96, 3231322419] = true := ok1303_2153C.down
private def ok1303_2161C : PLift (certOK3 1303 [2161, 2189, 11923, 65661, 1158, 96, 3243318027] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2161 : certOK3 1303 [2161, 2189, 11923, 65661, 1158, 96, 3243318027] = true := ok1303_2161C.down
private def ok1303_2179C : PLift (certOK3 1303 [2179, 2182, 11825, 64049, 1158, 96, 3270308145] = true) := ⟨by decide +kernel⟩
private lemma ok1303_2179 : certOK3 1303 [2179, 2182, 11825, 64049, 1158, 96, 3270308145] = true := ok1303_2179C.down

private def window1303C : PLift (windowOK4 1303 1305 2180 [1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] = true) := ⟨by decide +kernel⟩

private lemma chain1303 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] (1303 + 2) 4 (10^21) := by
  refine linkG4 window1303C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3E ok1303_1307 eq1303_1307, boxG3 ok1303_1319, boxG3E ok1303_1321 eq1303_1321, boxG3 ok1303_1327, boxG3 ok1303_1361, boxG3E ok1303_1367 eq1303_1367, boxG3 ok1303_1373, boxG3 ok1303_1381, boxG3 ok1303_1399, boxG3 ok1303_1409, boxG3 ok1303_1423, boxG3 ok1303_1427, boxG3 ok1303_1429, boxG3 ok1303_1433, boxG3 ok1303_1439, boxG3 ok1303_1447, boxG3 ok1303_1451, boxG3 ok1303_1453, boxG3 ok1303_1459, boxG3 ok1303_1471, boxG3 ok1303_1481, boxG3 ok1303_1483, boxG3 ok1303_1487, boxG3 ok1303_1489, boxG3 ok1303_1493, boxG3 ok1303_1499, boxG3 ok1303_1511, boxG3 ok1303_1523, boxG3 ok1303_1531, boxG3 ok1303_1543, boxG3 ok1303_1549, boxG3 ok1303_1553, boxG3 ok1303_1559, boxG3 ok1303_1567, boxG3 ok1303_1571, boxG3 ok1303_1579, boxG3 ok1303_1583, boxG3 ok1303_1597, boxG3 ok1303_1601, boxG3 ok1303_1607, boxG3 ok1303_1609, boxG3 ok1303_1613, boxG3 ok1303_1619, boxG3 ok1303_1621, boxG3 ok1303_1627, boxG3 ok1303_1637, boxG3 ok1303_1657, boxG3 ok1303_1663, boxG3 ok1303_1667, boxG3 ok1303_1669, boxG3 ok1303_1693, boxG3 ok1303_1697, boxG3 ok1303_1699, boxG3 ok1303_1709, boxG3 ok1303_1721, boxG3 ok1303_1723, boxG3 ok1303_1733, boxG3 ok1303_1741, boxG3 ok1303_1747, boxG3 ok1303_1753, boxG3 ok1303_1759, boxG3 ok1303_1777, boxG3 ok1303_1783, boxG3 ok1303_1787, boxG3 ok1303_1789, boxG3 ok1303_1801, boxG3 ok1303_1811, boxG3 ok1303_1823, boxG3 ok1303_1831, boxG3 ok1303_1847, boxG3 ok1303_1861, boxG3 ok1303_1867, boxG3 ok1303_1871, boxG3 ok1303_1873, boxG3 ok1303_1877, boxG3 ok1303_1879, boxG3 ok1303_1889, boxG3 ok1303_1901, boxG3 ok1303_1907, boxG3 ok1303_1913, boxG3 ok1303_1931, boxG3 ok1303_1933, boxG3 ok1303_1949, boxG3 ok1303_1951, boxG3 ok1303_1973, boxG3 ok1303_1979, boxG3 ok1303_1987, boxG3 ok1303_1993, boxG3 ok1303_1997, boxG3 ok1303_1999, boxG3 ok1303_2003, boxG3 ok1303_2011, boxG3 ok1303_2017, boxG3 ok1303_2027, boxG3 ok1303_2029, boxG3 ok1303_2039, boxG3 ok1303_2053, boxG3 ok1303_2063, boxG3 ok1303_2069, boxG3 ok1303_2081, boxG3 ok1303_2083, boxG3 ok1303_2087, boxG3 ok1303_2089, boxG3 ok1303_2099, boxG3 ok1303_2111, boxG3 ok1303_2113, boxG3 ok1303_2129, boxG3 ok1303_2131, boxG3 ok1303_2137, boxG3 ok1303_2141, boxG3 ok1303_2143, boxG3 ok1303_2153, boxG3 ok1303_2161, boxG3 ok1303_2179]


private def band_okC : PLift (bandOK 1279 1307 [1279, 1283, 1289, 1291, 1297, 1301, 1303] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1279, 1283, 1289, 1291, 1297, 1301, 1303], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chain1279, chain1283, chain1289, chain1291, chain1297, chain1301, chain1303]

end Erdos470Band1279

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := Erdos470Band1279.bandG5 Erdos470Band1279.band_okC.down Erdos470Band1279.chains
