import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4:
-- hypothesis H4 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1481, 1493).
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1481 ≤ A < 1493 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1481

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

private def ok1481_1483C : PLift (certOK3 1481 [1483, 2397, 16293, 178519, 5601, 467, 2530406487] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1483 : certOK3 1481 [1483, 2397, 16293, 178519, 5601, 467, 2530406487] = true := ok1481_1483C.down
private def ok1481_1487C : PLift (certOK3 1481 [1487, 2394, 16250, 177085, 4126, 344, 2537222379, 2634] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1487 : certOK3 1481 [1487, 2394, 16250, 177085, 4126, 344, 2537222379, 2634] = true := ok1481_1487C.down
private def ok1481_1489C : PLift (certOK3 1481 [1489, 2392, 16228, 176373, 4128, 344, 2540630325] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1489 : certOK3 1481 [1489, 2392, 16228, 176373, 4128, 344, 2540630325] = true := ok1481_1489C.down
private def ok1481_1493C : PLift (certOK3 1481 [1493, 2389, 16184, 174961, 4132, 344, 2547446217] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1493 : certOK3 1481 [1493, 2389, 16184, 174961, 4132, 344, 2547446217] = true := ok1481_1493C.down
private def ok1481_1499C : PLift (certOK3 1481 [1499, 2384, 16120, 172871, 4138, 345, 2557670055] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1499 : certOK3 1481 [1499, 2384, 16120, 172871, 4138, 345, 2557670055] = true := ok1481_1499C.down
private def ok1481_1511C : PLift (certOK3 1481 [1511, 2374, 15992, 168791, 4150, 346, 2578117731] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1511 : certOK3 1481 [1511, 2374, 15992, 168791, 4150, 346, 2578117731] = true := ok1481_1511C.down
private def ok1481_1523C : PLift (certOK3 1481 [1523, 2364, 15866, 164837, 4162, 347, 2598565407] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1523 : certOK3 1481 [1523, 2364, 15866, 164837, 4162, 347, 2598565407] = true := ok1481_1523C.down
private def ok1481_1531C : PLift (certOK3 1481 [1531, 2358, 15783, 162270, 4170, 347, 2612197191] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1531 : certOK3 1481 [1531, 2358, 15783, 162270, 4170, 347, 2612197191] = true := ok1481_1531C.down
private def ok1481_1543C : PLift (certOK3 1481 [1543, 2348, 15660, 158518, 4182, 348, 2632644867] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1543 : certOK3 1481 [1543, 2348, 15660, 158518, 4182, 348, 2632644867] = true := ok1481_1543C.down
private def ok1481_1549C : PLift (certOK3 1481 [1549, 2344, 15600, 156686, 4188, 349, 2642868705] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1549 : certOK3 1481 [1549, 2344, 15600, 156686, 4188, 349, 2642868705] = true := ok1481_1549C.down
private def ok1481_1553C : PLift (certOK3 1481 [1553, 2341, 15559, 155480, 4192, 349, 2649684597] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1553 : certOK3 1481 [1553, 2341, 15559, 155480, 4192, 349, 2649684597] = true := ok1481_1553C.down
private def ok1481_1559C : PLift (certOK3 1481 [1559, 2336, 15500, 153694, 4198, 350, 2659908435] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1559 : certOK3 1481 [1559, 2336, 15500, 153694, 4198, 350, 2659908435] = true := ok1481_1559C.down
private def ok1481_1567C : PLift (certOK3 1481 [1567, 2330, 15421, 151355, 4206, 350, 2673540219] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1567 : certOK3 1481 [1567, 2330, 15421, 151355, 4206, 350, 2673540219] = true := ok1481_1567C.down
private def ok1481_1571C : PLift (certOK3 1481 [1571, 2327, 15381, 150203, 4210, 351, 2680356111, 4206] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1571 : certOK3 1481 [1571, 2327, 15381, 150203, 4210, 351, 2680356111, 4206] = true := ok1481_1571C.down
private def ok1481_1579C : PLift (certOK3 1481 [1579, 2321, 15303, 147935, 4218, 351, 2693987895] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1579 : certOK3 1481 [1579, 2321, 15303, 147935, 4218, 351, 2693987895] = true := ok1481_1579C.down
private def ok1481_1583C : PLift (certOK3 1481 [1583, 2318, 15265, 146817, 4222, 352, 2700803787] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1583 : certOK3 1481 [1583, 2318, 15265, 146817, 4222, 352, 2700803787] = true := ok1481_1583C.down
private def ok1481_1597C : PLift (certOK3 1481 [1597, 2309, 15131, 142995, 4236, 353, 2724659409] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1597 : certOK3 1481 [1597, 2309, 15131, 142995, 4236, 353, 2724659409] = true := ok1481_1597C.down
private def ok1481_1601C : PLift (certOK3 1481 [1601, 2306, 15093, 141927, 4240, 353, 2731475301] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1601 : certOK3 1481 [1601, 2306, 15093, 141927, 4240, 353, 2731475301] = true := ok1481_1601C.down
private def ok1481_1607C : PLift (certOK3 1481 [1607, 2302, 15037, 140345, 4246, 354, 2741699139, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1607 : certOK3 1481 [1607, 2302, 15037, 140345, 4246, 354, 2741699139, 4242] = true := ok1481_1607C.down
private def ok1481_1609C : PLift (certOK3 1481 [1609, 2300, 15018, 139823, 4248, 354, 2745107085] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1609 : certOK3 1481 [1609, 2300, 15018, 139823, 4248, 354, 2745107085] = true := ok1481_1609C.down
private def ok1481_1613C : PLift (certOK3 1481 [1613, 2298, 14981, 138787, 4252, 354, 2751922977] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1613 : certOK3 1481 [1613, 2298, 14981, 138787, 4252, 354, 2751922977] = true := ok1481_1613C.down
private def ok1481_1619C : PLift (certOK3 1481 [1619, 2293, 14926, 137251, 4258, 355, 2762146815] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1619 : certOK3 1481 [1619, 2293, 14926, 137251, 4258, 355, 2762146815] = true := ok1481_1619C.down
private def ok1481_1621C : PLift (certOK3 1481 [1621, 2292, 14907, 136744, 4260, 355, 2765554761, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1621 : certOK3 1481 [1621, 2292, 14907, 136744, 4260, 355, 2765554761, 4254] = true := ok1481_1621C.down
private def ok1481_1627C : PLift (certOK3 1481 [1627, 2288, 14852, 135239, 4266, 355, 2775778599] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1627 : certOK3 1481 [1627, 2288, 14852, 135239, 4266, 355, 2775778599] = true := ok1481_1627C.down
private def ok1481_1637C : PLift (certOK3 1481 [1637, 2282, 14762, 132779, 4276, 356, 2792818329] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1637 : certOK3 1481 [1637, 2282, 14762, 132779, 4276, 356, 2792818329] = true := ok1481_1637C.down
private def ok1481_1657C : PLift (certOK3 1481 [1657, 2269, 14584, 128034, 4296, 358, 2826897789, 4290] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1657 : certOK3 1481 [1657, 2269, 14584, 128034, 4296, 358, 2826897789, 4290] = true := ok1481_1657C.down
private def ok1481_1663C : PLift (certOK3 1481 [1663, 2265, 14531, 126655, 4302, 358, 2837121627] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1663 : certOK3 1481 [1663, 2265, 14531, 126655, 4302, 358, 2837121627] = true := ok1481_1663C.down
private def ok1481_1667C : PLift (certOK3 1481 [1667, 2263, 14496, 125747, 4306, 359, 2843937519] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1667 : certOK3 1481 [1667, 2263, 14496, 125747, 4306, 359, 2843937519] = true := ok1481_1667C.down
private def ok1481_1669C : PLift (certOK3 1481 [1669, 2261, 14479, 125296, 4308, 359, 2847345465] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1669 : certOK3 1481 [1669, 2261, 14479, 125296, 4308, 359, 2847345465] = true := ok1481_1669C.down
private def ok1481_1693C : PLift (certOK3 1481 [1693, 2247, 14274, 120048, 4332, 361, 2888240817] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1693 : certOK3 1481 [1693, 2247, 14274, 120048, 4332, 361, 2888240817] = true := ok1481_1693C.down
private def ok1481_1697C : PLift (certOK3 1481 [1697, 2245, 14240, 119202, 4336, 361, 2895056709] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1697 : certOK3 1481 [1697, 2245, 14240, 119202, 4336, 361, 2895056709] = true := ok1481_1697C.down
private def ok1481_1699C : PLift (certOK3 1481 [1699, 2244, 14223, 118782, 4338, 361, 2898464655] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1699 : certOK3 1481 [1699, 2244, 14223, 118782, 4338, 361, 2898464655] = true := ok1481_1699C.down
private def ok1481_1709C : PLift (certOK3 1481 [1709, 2238, 14140, 116712, 4348, 362, 2915504385] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1709 : certOK3 1481 [1709, 2238, 14140, 116712, 4348, 362, 2915504385] = true := ok1481_1709C.down
private def ok1481_1721C : PLift (certOK3 1481 [1721, 2231, 14042, 114290, 4360, 363, 2935952061] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1721 : certOK3 1481 [1721, 2231, 14042, 114290, 4360, 363, 2935952061] = true := ok1481_1721C.down
private def ok1481_1723C : PLift (certOK3 1481 [1723, 2230, 14025, 113893, 4362, 363, 2939360007] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1723 : certOK3 1481 [1723, 2230, 14025, 113893, 4362, 363, 2939360007] = true := ok1481_1723C.down
private def ok1481_1733C : PLift (certOK3 1481 [1733, 2224, 13944, 111935, 4372, 364, 2956399737] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1733 : certOK3 1481 [1733, 2224, 13944, 111935, 4372, 364, 2956399737] = true := ok1481_1733C.down
private def ok1481_1741C : PLift (certOK3 1481 [1741, 2220, 13880, 110401, 4380, 365, 2970031521] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1741 : certOK3 1481 [1741, 2220, 13880, 110401, 4380, 365, 2970031521] = true := ok1481_1741C.down
private def ok1481_1747C : PLift (certOK3 1481 [1747, 2217, 13833, 109269, 4386, 365, 2980255359] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1747 : certOK3 1481 [1747, 2217, 13833, 109269, 4386, 365, 2980255359] = true := ok1481_1747C.down
private def ok1481_1753C : PLift (certOK3 1481 [1753, 2213, 13785, 108152, 4392, 366, 2990479197, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1753 : certOK3 1481 [1753, 2213, 13785, 108152, 4392, 366, 2990479197, 4386] = true := ok1481_1753C.down
private def ok1481_1759C : PLift (certOK3 1481 [1759, 2210, 13738, 107050, 4398, 366, 3000703035] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1759 : certOK3 1481 [1759, 2210, 13738, 107050, 4398, 366, 3000703035] = true := ok1481_1759C.down
private def ok1481_1777C : PLift (certOK3 1481 [1777, 2201, 13599, 103834, 4416, 368, 3031374549] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1777 : certOK3 1481 [1777, 2201, 13599, 103834, 4416, 368, 3031374549] = true := ok1481_1777C.down
private def ok1481_1783C : PLift (certOK3 1481 [1783, 2198, 13554, 102790, 4422, 368, 3041598387] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1783 : certOK3 1481 [1783, 2198, 13554, 102790, 4422, 368, 3041598387] = true := ok1481_1783C.down
private def ok1481_1787C : PLift (certOK3 1481 [1787, 2196, 13523, 102102, 4426, 369, 3048414279, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1787 : certOK3 1481 [1787, 2196, 13523, 102102, 4426, 369, 3048414279, 4422] = true := ok1481_1787C.down
private def ok1481_1789C : PLift (certOK3 1481 [1789, 2195, 13508, 101760, 4428, 369, 3051822225] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1789 : certOK3 1481 [1789, 2195, 13508, 101760, 4428, 369, 3051822225] = true := ok1481_1789C.down
private def ok1481_1801C : PLift (certOK3 1481 [1801, 2189, 13418, 99742, 4440, 370, 3072269901, 4434] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1801 : certOK3 1481 [1801, 2189, 13418, 99742, 4440, 370, 3072269901, 4434] = true := ok1481_1801C.down
private def ok1481_1811C : PLift (certOK3 1481 [1811, 2184, 13344, 98101, 4446, 370, 3089309631] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1811 : certOK3 1481 [1811, 2184, 13344, 98101, 4446, 370, 3089309631] = true := ok1481_1811C.down
private def ok1481_1823C : PLift (certOK3 1481 [1823, 2178, 13256, 96178, 1158, 96, 3109757307] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1823 : certOK3 1481 [1823, 2178, 13256, 96178, 1158, 96, 3109757307] = true := ok1481_1823C.down
private def ok1481_1831C : PLift (certOK3 1481 [1831, 2174, 13198, 94925, 1158, 96, 3123389091] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1831 : certOK3 1481 [1831, 2174, 13198, 94925, 1158, 96, 3123389091] = true := ok1481_1831C.down
private def ok1481_1847C : PLift (certOK3 1481 [1847, 2167, 13084, 92482, 1158, 96, 3150652659] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1847 : certOK3 1481 [1847, 2167, 13084, 92482, 1158, 96, 3150652659] = true := ok1481_1847C.down
private def ok1481_1861C : PLift (certOK3 1481 [1861, 2161, 12986, 90412, 1158, 96, 3174508281] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1861 : certOK3 1481 [1861, 2161, 12986, 90412, 1158, 96, 3174508281] = true := ok1481_1861C.down
private def ok1481_1867C : PLift (certOK3 1481 [1867, 2158, 12944, 89544, 1158, 96, 3184732119] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1867 : certOK3 1481 [1867, 2158, 12944, 89544, 1158, 96, 3184732119] = true := ok1481_1867C.down
private def ok1481_1871C : PLift (certOK3 1481 [1871, 2156, 12916, 88972, 1158, 96, 3191548011] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1871 : certOK3 1481 [1871, 2156, 12916, 88972, 1158, 96, 3191548011] = true := ok1481_1871C.down
private def ok1481_1873C : PLift (certOK3 1481 [1873, 2155, 12903, 88687, 1158, 96, 3194955957] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1873 : certOK3 1481 [1873, 2155, 12903, 88687, 1158, 96, 3194955957] = true := ok1481_1873C.down
private def ok1481_1877C : PLift (certOK3 1481 [1877, 2154, 12875, 88122, 1158, 96, 3201771849] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1877 : certOK3 1481 [1877, 2154, 12875, 88122, 1158, 96, 3201771849] = true := ok1481_1877C.down
private def ok1481_1879C : PLift (certOK3 1481 [1879, 2153, 12861, 87841, 1158, 96, 3205179795] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1879 : certOK3 1481 [1879, 2153, 12861, 87841, 1158, 96, 3205179795] = true := ok1481_1879C.down
private def ok1481_1889C : PLift (certOK3 1481 [1889, 2148, 12793, 86455, 1158, 96, 3222219525] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1889 : certOK3 1481 [1889, 2148, 12793, 86455, 1158, 96, 3222219525] = true := ok1481_1889C.down
private def ok1481_1901C : PLift (certOK3 1481 [1901, 2143, 12713, 84830, 1158, 96, 3242667201] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1901 : certOK3 1481 [1901, 2143, 12713, 84830, 1158, 96, 3242667201] = true := ok1481_1901C.down
private def ok1481_1907C : PLift (certOK3 1481 [1907, 2141, 12673, 84033, 1158, 96, 3252891039] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1907 : certOK3 1481 [1907, 2141, 12673, 84033, 1158, 96, 3252891039] = true := ok1481_1907C.down
private def ok1481_1913C : PLift (certOK3 1481 [1913, 2138, 12633, 83245, 1158, 96, 3263114877] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1913 : certOK3 1481 [1913, 2138, 12633, 83245, 1158, 96, 3263114877] = true := ok1481_1913C.down
private def ok1481_1931C : PLift (certOK3 1481 [1931, 2131, 12515, 80941, 1158, 96, 3293786391] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1931 : certOK3 1481 [1931, 2131, 12515, 80941, 1158, 96, 3293786391] = true := ok1481_1931C.down
private def ok1481_1933C : PLift (certOK3 1481 [1933, 2130, 12502, 80691, 1158, 96, 3297194337] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1933 : certOK3 1481 [1933, 2130, 12502, 80691, 1158, 96, 3297194337] = true := ok1481_1933C.down
private def ok1481_1949C : PLift (certOK3 1481 [1949, 2123, 12400, 78722, 1158, 96, 3324457905] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1949 : certOK3 1481 [1949, 2123, 12400, 78722, 1158, 96, 3324457905] = true := ok1481_1949C.down
private def ok1481_1951C : PLift (certOK3 1481 [1951, 2123, 12387, 78480, 1158, 96, 3327865851] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1951 : certOK3 1481 [1951, 2123, 12387, 78480, 1158, 96, 3327865851] = true := ok1481_1951C.down
private def ok1481_1973C : PLift (certOK3 1481 [1973, 2114, 12249, 75887, 1158, 96, 3365353257] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1973 : certOK3 1481 [1973, 2114, 12249, 75887, 1158, 96, 3365353257] = true := ok1481_1973C.down
private def ok1481_1979C : PLift (certOK3 1481 [1979, 2112, 12212, 75199, 1158, 96, 3375577095] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1979 : certOK3 1481 [1979, 2112, 12212, 75199, 1158, 96, 3375577095] = true := ok1481_1979C.down
private def ok1481_1987C : PLift (certOK3 1481 [1987, 2109, 12163, 74295, 1158, 96, 3389208879] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1987 : certOK3 1481 [1987, 2109, 12163, 74295, 1158, 96, 3389208879] = true := ok1481_1987C.down
private def ok1481_1993C : PLift (certOK3 1481 [1993, 2107, 12126, 73627, 1158, 96, 3399432717] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1993 : certOK3 1481 [1993, 2107, 12126, 73627, 1158, 96, 3399432717] = true := ok1481_1993C.down
private def ok1481_1997C : PLift (certOK3 1481 [1997, 2105, 12102, 73186, 1158, 96, 3406248609] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1997 : certOK3 1481 [1997, 2105, 12102, 73186, 1158, 96, 3406248609] = true := ok1481_1997C.down
private def ok1481_1999C : PLift (certOK3 1481 [1999, 2104, 12090, 72967, 1158, 96, 3409656555] = true) := ⟨by decide +kernel⟩
private lemma ok1481_1999 : certOK3 1481 [1999, 2104, 12090, 72967, 1158, 96, 3409656555] = true := ok1481_1999C.down
private def ok1481_2003C : PLift (certOK3 1481 [2003, 2103, 12066, 72531, 1158, 96, 3416472447] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2003 : certOK3 1481 [2003, 2103, 12066, 72531, 1158, 96, 3416472447] = true := ok1481_2003C.down
private def ok1481_2011C : PLift (certOK3 1481 [2011, 2100, 12018, 71670, 1158, 96, 3430104231] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2011 : certOK3 1481 [2011, 2100, 12018, 71670, 1158, 96, 3430104231] = true := ok1481_2011C.down
private def ok1481_2017C : PLift (certOK3 1481 [2017, 2098, 11982, 71033, 1158, 96, 3440328069] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2017 : certOK3 1481 [2017, 2098, 11982, 71033, 1158, 96, 3440328069] = true := ok1481_2017C.down
private def ok1481_2027C : PLift (certOK3 1481 [2027, 2094, 11923, 69987, 1158, 96, 3457367799] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2027 : certOK3 1481 [2027, 2094, 11923, 69987, 1158, 96, 3457367799] = true := ok1481_2027C.down
private def ok1481_2029C : PLift (certOK3 1481 [2029, 2093, 11911, 69781, 1158, 96, 3460775745] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2029 : certOK3 1481 [2029, 2093, 11911, 69781, 1158, 96, 3460775745] = true := ok1481_2029C.down
private def ok1481_2039C : PLift (certOK3 1481 [2039, 2090, 11853, 68760, 1158, 96, 3477815475] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2039 : certOK3 1481 [2039, 2090, 11853, 68760, 1158, 96, 3477815475] = true := ok1481_2039C.down
private def ok1481_2053C : PLift (certOK3 1481 [2053, 2085, 11772, 67365, 1158, 96, 3501671097] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2053 : certOK3 1481 [2053, 2085, 11772, 67365, 1158, 96, 3501671097] = true := ok1481_2053C.down
private def ok1481_2063C : PLift (certOK3 1481 [2063, 2082, 11715, 66391, 1158, 96, 3518710827] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2063 : certOK3 1481 [2063, 2082, 11715, 66391, 1158, 96, 3518710827] = true := ok1481_2063C.down
private def ok1481_2069C : PLift (certOK3 1481 [2069, 2080, 11681, 65815, 1158, 96, 3528934665] = true) := ⟨by decide +kernel⟩
private lemma ok1481_2069 : certOK3 1481 [2069, 2080, 11681, 65815, 1158, 96, 3528934665] = true := ok1481_2069C.down

private def window1481C : PLift (windowOK4 1481 1483 2076 [1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069] = true) := ⟨by decide +kernel⟩

private lemma chain1481 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1481,1,false)] (1481 + 2) 4 (10^21) := by
  refine linkG4 window1481C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1481_1483, boxG3 ok1481_1487, boxG3 ok1481_1489, boxG3 ok1481_1493, boxG3 ok1481_1499, boxG3 ok1481_1511, boxG3 ok1481_1523, boxG3 ok1481_1531, boxG3 ok1481_1543, boxG3 ok1481_1549, boxG3 ok1481_1553, boxG3 ok1481_1559, boxG3 ok1481_1567, boxG3 ok1481_1571, boxG3 ok1481_1579, boxG3 ok1481_1583, boxG3 ok1481_1597, boxG3 ok1481_1601, boxG3 ok1481_1607, boxG3 ok1481_1609, boxG3 ok1481_1613, boxG3 ok1481_1619, boxG3 ok1481_1621, boxG3 ok1481_1627, boxG3 ok1481_1637, boxG3 ok1481_1657, boxG3 ok1481_1663, boxG3 ok1481_1667, boxG3 ok1481_1669, boxG3 ok1481_1693, boxG3 ok1481_1697, boxG3 ok1481_1699, boxG3 ok1481_1709, boxG3 ok1481_1721, boxG3 ok1481_1723, boxG3 ok1481_1733, boxG3 ok1481_1741, boxG3 ok1481_1747, boxG3 ok1481_1753, boxG3 ok1481_1759, boxG3 ok1481_1777, boxG3 ok1481_1783, boxG3 ok1481_1787, boxG3 ok1481_1789, boxG3 ok1481_1801, boxG3 ok1481_1811, boxG3 ok1481_1823, boxG3 ok1481_1831, boxG3 ok1481_1847, boxG3 ok1481_1861, boxG3 ok1481_1867, boxG3 ok1481_1871, boxG3 ok1481_1873, boxG3 ok1481_1877, boxG3 ok1481_1879, boxG3 ok1481_1889, boxG3 ok1481_1901, boxG3 ok1481_1907, boxG3 ok1481_1913, boxG3 ok1481_1931, boxG3 ok1481_1933, boxG3 ok1481_1949, boxG3 ok1481_1951, boxG3 ok1481_1973, boxG3 ok1481_1979, boxG3 ok1481_1987, boxG3 ok1481_1993, boxG3 ok1481_1997, boxG3 ok1481_1999, boxG3 ok1481_2003, boxG3 ok1481_2011, boxG3 ok1481_2017, boxG3 ok1481_2027, boxG3 ok1481_2029, boxG3 ok1481_2039, boxG3 ok1481_2053, boxG3 ok1481_2063, boxG3 ok1481_2069]

private def ok1483_1487C : PLift (certOK3 1483 [1487, 2392, 16239, 176846, 4128, 344, 2540644113] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1487 : certOK3 1483 [1487, 2392, 16239, 176846, 4128, 344, 2540644113] = true := ok1483_1487C.down
private def ok1483_1489C : PLift (certOK3 1483 [1489, 2391, 16217, 176135, 4130, 344, 2544056655] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1489 : certOK3 1483 [1489, 2391, 16217, 176135, 4130, 344, 2544056655] = true := ok1483_1489C.down
private def ok1483_1493C : PLift (certOK3 1483 [1493, 2387, 16173, 174725, 4134, 344, 2550881739] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1493 : certOK3 1483 [1493, 2387, 16173, 174725, 4134, 344, 2550881739] = true := ok1483_1493C.down
private def ok1483_1499C : PLift (certOK3 1483 [1499, 2382, 16109, 172638, 4140, 345, 2561119365] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1499 : certOK3 1483 [1499, 2382, 16109, 172638, 4140, 345, 2561119365] = true := ok1483_1499C.down
private def ok1483_1511C : PLift (certOK3 1483 [1511, 2372, 15981, 168563, 4152, 346, 2581594617] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1511 : certOK3 1483 [1511, 2372, 15981, 168563, 4152, 346, 2581594617] = true := ok1483_1511C.down
private def ok1483_1523C : PLift (certOK3 1483 [1523, 2362, 15855, 164615, 4164, 347, 2602069869] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1523 : certOK3 1483 [1523, 2362, 15855, 164615, 4164, 347, 2602069869] = true := ok1483_1523C.down
private def ok1483_1531C : PLift (certOK3 1483 [1531, 2356, 15772, 162051, 4172, 348, 2615720037] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1531 : certOK3 1483 [1531, 2356, 15772, 162051, 4172, 348, 2615720037] = true := ok1483_1531C.down
private def ok1483_1543C : PLift (certOK3 1483 [1543, 2347, 15650, 158305, 4184, 349, 2636195289] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1543 : certOK3 1483 [1543, 2347, 15650, 158305, 4184, 349, 2636195289] = true := ok1483_1543C.down
private def ok1483_1549C : PLift (certOK3 1483 [1549, 2342, 15589, 156475, 4190, 349, 2646432915] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1549 : certOK3 1483 [1549, 2342, 15589, 156475, 4190, 349, 2646432915] = true := ok1483_1549C.down
private def ok1483_1553C : PLift (certOK3 1483 [1553, 2339, 15549, 155270, 4194, 349, 2653257999] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1553 : certOK3 1483 [1553, 2339, 15549, 155270, 4194, 349, 2653257999] = true := ok1483_1553C.down
private def ok1483_1559C : PLift (certOK3 1483 [1559, 2334, 15489, 153487, 4200, 350, 2663495625] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1559 : certOK3 1483 [1559, 2334, 15489, 153487, 4200, 350, 2663495625] = true := ok1483_1559C.down
private def ok1483_1567C : PLift (certOK3 1483 [1567, 2328, 15410, 151151, 4208, 351, 2677145793] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1567 : certOK3 1483 [1567, 2328, 15410, 151151, 4208, 351, 2677145793] = true := ok1483_1567C.down
private def ok1483_1571C : PLift (certOK3 1483 [1571, 2325, 15371, 150001, 4212, 351, 2683970877] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1571 : certOK3 1483 [1571, 2325, 15371, 150001, 4212, 351, 2683970877] = true := ok1483_1571C.down
private def ok1483_1579C : PLift (certOK3 1483 [1579, 2320, 15293, 147735, 4220, 352, 2697621045] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1579 : certOK3 1483 [1579, 2320, 15293, 147735, 4220, 352, 2697621045] = true := ok1483_1579C.down
private def ok1483_1583C : PLift (certOK3 1483 [1583, 2317, 15254, 146619, 4224, 352, 2704446129] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1583 : certOK3 1483 [1583, 2317, 15254, 146619, 4224, 352, 2704446129] = true := ok1483_1583C.down
private def ok1483_1597C : PLift (certOK3 1483 [1597, 2307, 15121, 142802, 4238, 353, 2728333923] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1597 : certOK3 1483 [1597, 2307, 15121, 142802, 4238, 353, 2728333923] = true := ok1483_1597C.down
private def ok1483_1601C : PLift (certOK3 1483 [1601, 2304, 15083, 141735, 4242, 353, 2735159007] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1601 : certOK3 1483 [1601, 2304, 15083, 141735, 4242, 353, 2735159007] = true := ok1483_1601C.down
private def ok1483_1607C : PLift (certOK3 1483 [1607, 2300, 15027, 140156, 4248, 354, 2745396633, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1607 : certOK3 1483 [1607, 2300, 15027, 140156, 4248, 354, 2745396633, 4242] = true := ok1483_1607C.down
private def ok1483_1609C : PLift (certOK3 1483 [1609, 2299, 15008, 139634, 4250, 354, 2748809175] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1609 : certOK3 1483 [1609, 2299, 15008, 139634, 4250, 354, 2748809175] = true := ok1483_1609C.down
private def ok1483_1613C : PLift (certOK3 1483 [1613, 2296, 14971, 138599, 4254, 354, 2755634259] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1613 : certOK3 1483 [1613, 2296, 14971, 138599, 4254, 354, 2755634259] = true := ok1483_1613C.down
private def ok1483_1619C : PLift (certOK3 1483 [1619, 2292, 14916, 137066, 4260, 355, 2765871885] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1619 : certOK3 1483 [1619, 2292, 14916, 137066, 4260, 355, 2765871885] = true := ok1483_1619C.down
private def ok1483_1621C : PLift (certOK3 1483 [1621, 2291, 14897, 136560, 4262, 355, 2769284427] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1621 : certOK3 1483 [1621, 2291, 14897, 136560, 4262, 355, 2769284427] = true := ok1483_1621C.down
private def ok1483_1627C : PLift (certOK3 1483 [1627, 2287, 14842, 135057, 4268, 356, 2779522053] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1627 : certOK3 1483 [1627, 2287, 14842, 135057, 4268, 356, 2779522053] = true := ok1483_1627C.down
private def ok1483_1637C : PLift (certOK3 1483 [1637, 2280, 14752, 132600, 4278, 356, 2796584763] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1637 : certOK3 1483 [1637, 2280, 14752, 132600, 4278, 356, 2796584763] = true := ok1483_1637C.down
private def ok1483_1657C : PLift (certOK3 1483 [1657, 2267, 14574, 127862, 4298, 358, 2830710183] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1657 : certOK3 1483 [1657, 2267, 14574, 127862, 4298, 358, 2830710183] = true := ok1483_1657C.down
private def ok1483_1663C : PLift (certOK3 1483 [1663, 2264, 14521, 126484, 4304, 359, 2840947809] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1663 : certOK3 1483 [1663, 2264, 14521, 126484, 4304, 359, 2840947809] = true := ok1483_1663C.down
private def ok1483_1667C : PLift (certOK3 1483 [1667, 2261, 14486, 125577, 4308, 359, 2847772893] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1667 : certOK3 1483 [1667, 2261, 14486, 125577, 4308, 359, 2847772893] = true := ok1483_1667C.down
private def ok1483_1669C : PLift (certOK3 1483 [1669, 2260, 14469, 125127, 4310, 359, 2851185435] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1669 : certOK3 1483 [1669, 2260, 14469, 125127, 4310, 359, 2851185435] = true := ok1483_1669C.down
private def ok1483_1693C : PLift (certOK3 1483 [1693, 2246, 14264, 119886, 4334, 361, 2892135939] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1693 : certOK3 1483 [1693, 2246, 14264, 119886, 4334, 361, 2892135939] = true := ok1483_1693C.down
private def ok1483_1697C : PLift (certOK3 1483 [1697, 2243, 14230, 119042, 4338, 361, 2898961023] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1697 : certOK3 1483 [1697, 2243, 14230, 119042, 4338, 361, 2898961023] = true := ok1483_1697C.down
private def ok1483_1699C : PLift (certOK3 1483 [1699, 2242, 14214, 118622, 4340, 362, 2902373565] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1699 : certOK3 1483 [1699, 2242, 14214, 118622, 4340, 362, 2902373565] = true := ok1483_1699C.down
private def ok1483_1709C : PLift (certOK3 1483 [1709, 2236, 14131, 116555, 4350, 362, 2919436275] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1709 : certOK3 1483 [1709, 2236, 14131, 116555, 4350, 362, 2919436275] = true := ok1483_1709C.down
private def ok1483_1721C : PLift (certOK3 1483 [1721, 2229, 14032, 114136, 4362, 363, 2939911527] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1721 : certOK3 1483 [1721, 2229, 14032, 114136, 4362, 363, 2939911527] = true := ok1483_1721C.down
private def ok1483_1723C : PLift (certOK3 1483 [1723, 2228, 14016, 113740, 4364, 364, 2943324069] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1723 : certOK3 1483 [1723, 2228, 14016, 113740, 4364, 364, 2943324069] = true := ok1483_1723C.down
private def ok1483_1733C : PLift (certOK3 1483 [1733, 2223, 13935, 111784, 4374, 364, 2960386779] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1733 : certOK3 1483 [1733, 2223, 13935, 111784, 4374, 364, 2960386779] = true := ok1483_1733C.down
private def ok1483_1741C : PLift (certOK3 1483 [1741, 2218, 13871, 110252, 4382, 365, 2974036947] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1741 : certOK3 1483 [1741, 2218, 13871, 110252, 4382, 365, 2974036947] = true := ok1483_1741C.down
private def ok1483_1747C : PLift (certOK3 1483 [1747, 2215, 13823, 109121, 4388, 366, 2984274573] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1747 : certOK3 1483 [1747, 2215, 13823, 109121, 4388, 366, 2984274573] = true := ok1483_1747C.down
private def ok1483_1753C : PLift (certOK3 1483 [1753, 2212, 13776, 108006, 4394, 366, 2994512199] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1753 : certOK3 1483 [1753, 2212, 13776, 108006, 4394, 366, 2994512199] = true := ok1483_1753C.down
private def ok1483_1759C : PLift (certOK3 1483 [1759, 2209, 13729, 106906, 4400, 367, 3004749825] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1759 : certOK3 1483 [1759, 2209, 13729, 106906, 4400, 367, 3004749825] = true := ok1483_1759C.down
private def ok1483_1777C : PLift (certOK3 1483 [1777, 2199, 13590, 103694, 4418, 368, 3035462703] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1777 : certOK3 1483 [1777, 2199, 13590, 103694, 4418, 368, 3035462703] = true := ok1483_1777C.down
private def ok1483_1783C : PLift (certOK3 1483 [1783, 2196, 13544, 102651, 4424, 369, 3045700329] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1783 : certOK3 1483 [1783, 2196, 13544, 102651, 4424, 369, 3045700329] = true := ok1483_1783C.down
private def ok1483_1787C : PLift (certOK3 1483 [1787, 2194, 13514, 101964, 4428, 369, 3052525413] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1787 : certOK3 1483 [1787, 2194, 13514, 101964, 4428, 369, 3052525413] = true := ok1483_1787C.down
private def ok1483_1789C : PLift (certOK3 1483 [1789, 2193, 13499, 101623, 4430, 369, 3055937955] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1789 : certOK3 1483 [1789, 2193, 13499, 101623, 4430, 369, 3055937955] = true := ok1483_1789C.down
private def ok1483_1801C : PLift (certOK3 1483 [1801, 2187, 13409, 99608, 4442, 370, 3076413207] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1801 : certOK3 1483 [1801, 2187, 13409, 99608, 4442, 370, 3076413207] = true := ok1483_1801C.down
private def ok1483_1811C : PLift (certOK3 1483 [1811, 2183, 13335, 97968, 4452, 371, 3093475917] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1811 : certOK3 1483 [1811, 2183, 13335, 97968, 4452, 371, 3093475917] = true := ok1483_1811C.down
private def ok1483_1823C : PLift (certOK3 1483 [1823, 2177, 13247, 96049, 1158, 96, 3113951169] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1823 : certOK3 1483 [1823, 2177, 13247, 96049, 1158, 96, 3113951169] = true := ok1483_1823C.down
private def ok1483_1831C : PLift (certOK3 1483 [1831, 2173, 13190, 94796, 1158, 96, 3127601337] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1831 : certOK3 1483 [1831, 2173, 13190, 94796, 1158, 96, 3127601337] = true := ok1483_1831C.down
private def ok1483_1847C : PLift (certOK3 1483 [1847, 2166, 13075, 92357, 1158, 96, 3154901673] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1847 : certOK3 1483 [1847, 2166, 13075, 92357, 1158, 96, 3154901673] = true := ok1483_1847C.down
private def ok1483_1861C : PLift (certOK3 1483 [1861, 2159, 12977, 90290, 1158, 96, 3178789467] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1861 : certOK3 1483 [1861, 2159, 12977, 90290, 1158, 96, 3178789467] = true := ok1483_1861C.down
private def ok1483_1867C : PLift (certOK3 1483 [1867, 2157, 12935, 89424, 1158, 96, 3189027093] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1867 : certOK3 1483 [1867, 2157, 12935, 89424, 1158, 96, 3189027093] = true := ok1483_1867C.down
private def ok1483_1871C : PLift (certOK3 1483 [1871, 2155, 12908, 88852, 1158, 96, 3195852177] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1871 : certOK3 1483 [1871, 2155, 12908, 88852, 1158, 96, 3195852177] = true := ok1483_1871C.down
private def ok1483_1873C : PLift (certOK3 1483 [1873, 2154, 12894, 88568, 1158, 96, 3199264719] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1873 : certOK3 1483 [1873, 2154, 12894, 88568, 1158, 96, 3199264719] = true := ok1483_1873C.down
private def ok1483_1877C : PLift (certOK3 1483 [1877, 2152, 12866, 88003, 1158, 96, 3206089803] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1877 : certOK3 1483 [1877, 2152, 12866, 88003, 1158, 96, 3206089803] = true := ok1483_1877C.down
private def ok1483_1879C : PLift (certOK3 1483 [1879, 2151, 12853, 87723, 1158, 96, 3209502345] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1879 : certOK3 1483 [1879, 2151, 12853, 87723, 1158, 96, 3209502345] = true := ok1483_1879C.down
private def ok1483_1889C : PLift (certOK3 1483 [1889, 2147, 12785, 86339, 1158, 96, 3226565055] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1889 : certOK3 1483 [1889, 2147, 12785, 86339, 1158, 96, 3226565055] = true := ok1483_1889C.down
private def ok1483_1901C : PLift (certOK3 1483 [1901, 2142, 12704, 84716, 1158, 96, 3247040307] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1901 : certOK3 1483 [1901, 2142, 12704, 84716, 1158, 96, 3247040307] = true := ok1483_1901C.down
private def ok1483_1907C : PLift (certOK3 1483 [1907, 2139, 12664, 83919, 1158, 96, 3257277933] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1907 : certOK3 1483 [1907, 2139, 12664, 83919, 1158, 96, 3257277933] = true := ok1483_1907C.down
private def ok1483_1913C : PLift (certOK3 1483 [1913, 2137, 12624, 83133, 1158, 96, 3267515559] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1913 : certOK3 1483 [1913, 2137, 12624, 83133, 1158, 96, 3267515559] = true := ok1483_1913C.down
private def ok1483_1931C : PLift (certOK3 1483 [1931, 2129, 12507, 80832, 1158, 96, 3298228437] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1931 : certOK3 1483 [1931, 2129, 12507, 80832, 1158, 96, 3298228437] = true := ok1483_1931C.down
private def ok1483_1933C : PLift (certOK3 1483 [1933, 2129, 12494, 80582, 1158, 96, 3301640979] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1933 : certOK3 1483 [1933, 2129, 12494, 80582, 1158, 96, 3301640979] = true := ok1483_1933C.down
private def ok1483_1949C : PLift (certOK3 1483 [1949, 2122, 12391, 78616, 1158, 96, 3328941315] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1949 : certOK3 1483 [1949, 2122, 12391, 78616, 1158, 96, 3328941315] = true := ok1483_1949C.down
private def ok1483_1951C : PLift (certOK3 1483 [1951, 2121, 12379, 78374, 1158, 96, 3332353857] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1951 : certOK3 1483 [1951, 2121, 12379, 78374, 1158, 96, 3332353857] = true := ok1483_1951C.down
private def ok1483_1973C : PLift (certOK3 1483 [1973, 2113, 12241, 75784, 1158, 96, 3369891819] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1973 : certOK3 1483 [1973, 2113, 12241, 75784, 1158, 96, 3369891819] = true := ok1483_1973C.down
private def ok1483_1979C : PLift (certOK3 1483 [1979, 2110, 12204, 75098, 1158, 96, 3380129445] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1979 : certOK3 1483 [1979, 2110, 12204, 75098, 1158, 96, 3380129445] = true := ok1483_1979C.down
private def ok1483_1987C : PLift (certOK3 1483 [1987, 2107, 12155, 74195, 1158, 96, 3393779613] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1987 : certOK3 1483 [1987, 2107, 12155, 74195, 1158, 96, 3393779613] = true := ok1483_1987C.down
private def ok1483_1993C : PLift (certOK3 1483 [1993, 2105, 12118, 73528, 1158, 96, 3404017239] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1993 : certOK3 1483 [1993, 2105, 12118, 73528, 1158, 96, 3404017239] = true := ok1483_1993C.down
private def ok1483_1997C : PLift (certOK3 1483 [1997, 2104, 12094, 73087, 1158, 96, 3410842323] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1997 : certOK3 1483 [1997, 2104, 12094, 73087, 1158, 96, 3410842323] = true := ok1483_1997C.down
private def ok1483_1999C : PLift (certOK3 1483 [1999, 2103, 12082, 72868, 1158, 96, 3414254865] = true) := ⟨by decide +kernel⟩
private lemma ok1483_1999 : certOK3 1483 [1999, 2103, 12082, 72868, 1158, 96, 3414254865] = true := ok1483_1999C.down
private def ok1483_2003C : PLift (certOK3 1483 [2003, 2102, 12058, 72433, 1158, 96, 3421079949] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2003 : certOK3 1483 [2003, 2102, 12058, 72433, 1158, 96, 3421079949] = true := ok1483_2003C.down
private def ok1483_2011C : PLift (certOK3 1483 [2011, 2099, 12010, 71573, 1158, 96, 3434730117] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2011 : certOK3 1483 [2011, 2099, 12010, 71573, 1158, 96, 3434730117] = true := ok1483_2011C.down
private def ok1483_2017C : PLift (certOK3 1483 [2017, 2096, 11974, 70937, 1158, 96, 3444967743] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2017 : certOK3 1483 [2017, 2096, 11974, 70937, 1158, 96, 3444967743] = true := ok1483_2017C.down
private def ok1483_2027C : PLift (certOK3 1483 [2027, 2093, 11915, 69893, 1158, 96, 3462030453] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2027 : certOK3 1483 [2027, 2093, 11915, 69893, 1158, 96, 3462030453] = true := ok1483_2027C.down
private def ok1483_2029C : PLift (certOK3 1483 [2029, 2092, 11903, 69687, 1158, 96, 3465442995] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2029 : certOK3 1483 [2029, 2092, 11903, 69687, 1158, 96, 3465442995] = true := ok1483_2029C.down
private def ok1483_2039C : PLift (certOK3 1483 [2039, 2089, 11845, 68668, 1158, 96, 3482505705] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2039 : certOK3 1483 [2039, 2089, 11845, 68668, 1158, 96, 3482505705] = true := ok1483_2039C.down
private def ok1483_2053C : PLift (certOK3 1483 [2053, 2084, 11764, 67274, 1158, 96, 3506393499] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2053 : certOK3 1483 [2053, 2084, 11764, 67274, 1158, 96, 3506393499] = true := ok1483_2053C.down
private def ok1483_2063C : PLift (certOK3 1483 [2063, 2080, 11707, 66301, 1158, 96, 3523456209] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2063 : certOK3 1483 [2063, 2080, 11707, 66301, 1158, 96, 3523456209] = true := ok1483_2063C.down
private def ok1483_2069C : PLift (certOK3 1483 [2069, 2078, 11673, 65726, 1158, 96, 3533693835] = true) := ⟨by decide +kernel⟩
private lemma ok1483_2069 : certOK3 1483 [2069, 2078, 11673, 65726, 1158, 96, 3533693835] = true := ok1483_2069C.down

private def window1483C : PLift (windowOK4 1483 1485 2075 [1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069] = true) := ⟨by decide +kernel⟩

private lemma chain1483 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1483,1,false)] (1483 + 2) 4 (10^21) := by
  refine linkG4 window1483C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1483_1487, boxG3 ok1483_1489, boxG3 ok1483_1493, boxG3 ok1483_1499, boxG3 ok1483_1511, boxG3 ok1483_1523, boxG3 ok1483_1531, boxG3 ok1483_1543, boxG3 ok1483_1549, boxG3 ok1483_1553, boxG3 ok1483_1559, boxG3 ok1483_1567, boxG3 ok1483_1571, boxG3 ok1483_1579, boxG3 ok1483_1583, boxG3 ok1483_1597, boxG3 ok1483_1601, boxG3 ok1483_1607, boxG3 ok1483_1609, boxG3 ok1483_1613, boxG3 ok1483_1619, boxG3 ok1483_1621, boxG3 ok1483_1627, boxG3 ok1483_1637, boxG3 ok1483_1657, boxG3 ok1483_1663, boxG3 ok1483_1667, boxG3 ok1483_1669, boxG3 ok1483_1693, boxG3 ok1483_1697, boxG3 ok1483_1699, boxG3 ok1483_1709, boxG3 ok1483_1721, boxG3 ok1483_1723, boxG3 ok1483_1733, boxG3 ok1483_1741, boxG3 ok1483_1747, boxG3 ok1483_1753, boxG3 ok1483_1759, boxG3 ok1483_1777, boxG3 ok1483_1783, boxG3 ok1483_1787, boxG3 ok1483_1789, boxG3 ok1483_1801, boxG3 ok1483_1811, boxG3 ok1483_1823, boxG3 ok1483_1831, boxG3 ok1483_1847, boxG3 ok1483_1861, boxG3 ok1483_1867, boxG3 ok1483_1871, boxG3 ok1483_1873, boxG3 ok1483_1877, boxG3 ok1483_1879, boxG3 ok1483_1889, boxG3 ok1483_1901, boxG3 ok1483_1907, boxG3 ok1483_1913, boxG3 ok1483_1931, boxG3 ok1483_1933, boxG3 ok1483_1949, boxG3 ok1483_1951, boxG3 ok1483_1973, boxG3 ok1483_1979, boxG3 ok1483_1987, boxG3 ok1483_1993, boxG3 ok1483_1997, boxG3 ok1483_1999, boxG3 ok1483_2003, boxG3 ok1483_2011, boxG3 ok1483_2017, boxG3 ok1483_2027, boxG3 ok1483_2029, boxG3 ok1483_2039, boxG3 ok1483_2053, boxG3 ok1483_2063, boxG3 ok1483_2069]

private def ok1487_1489C : PLift (certOK3 1487 [1489, 2387, 16195, 175661, 5619, 468, 2550909315] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1489 : certOK3 1487 [1489, 2387, 16195, 175661, 5619, 468, 2550909315] = true := ok1487_1489C.down
private def ok1487_1493C : PLift (certOK3 1487 [1493, 2384, 16152, 174255, 4138, 345, 2557752783, 4134] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1493 : certOK3 1487 [1493, 2384, 16152, 174255, 4138, 345, 2557752783, 4134] = true := ok1487_1493C.down
private def ok1487_1499C : PLift (certOK3 1487 [1499, 2379, 16087, 172174, 4144, 345, 2568017985] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1499 : certOK3 1487 [1499, 2379, 16087, 172174, 4144, 345, 2568017985] = true := ok1487_1499C.down
private def ok1487_1511C : PLift (certOK3 1487 [1511, 2369, 15959, 168110, 4156, 346, 2588548389] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1511 : certOK3 1487 [1511, 2369, 15959, 168110, 4156, 346, 2588548389] = true := ok1487_1511C.down
private def ok1487_1523C : PLift (certOK3 1487 [1523, 2359, 15834, 164172, 4168, 347, 2609078793] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1523 : certOK3 1487 [1523, 2359, 15834, 164172, 4168, 347, 2609078793] = true := ok1487_1523C.down
private def ok1487_1531C : PLift (certOK3 1487 [1531, 2353, 15751, 161615, 4176, 348, 2622765729, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1531 : certOK3 1487 [1531, 2353, 15751, 161615, 4176, 348, 2622765729, 4170] = true := ok1487_1531C.down
private def ok1487_1543C : PLift (certOK3 1487 [1543, 2343, 15629, 157879, 4188, 349, 2643296133, 4182] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1543 : certOK3 1487 [1543, 2343, 15629, 157879, 4188, 349, 2643296133, 4182] = true := ok1487_1543C.down
private def ok1487_1549C : PLift (certOK3 1487 [1549, 2339, 15568, 156054, 4194, 349, 2653561335] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1549 : certOK3 1487 [1549, 2339, 15568, 156054, 4194, 349, 2653561335] = true := ok1487_1549C.down
private def ok1487_1553C : PLift (certOK3 1487 [1553, 2336, 15528, 154852, 4198, 350, 2660404803] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1553 : certOK3 1487 [1553, 2336, 15528, 154852, 4198, 350, 2660404803] = true := ok1487_1553C.down
private def ok1487_1559C : PLift (certOK3 1487 [1559, 2331, 15468, 153074, 4204, 350, 2670670005] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1559 : certOK3 1487 [1559, 2331, 15468, 153074, 4204, 350, 2670670005] = true := ok1487_1559C.down
private def ok1487_1567C : PLift (certOK3 1487 [1567, 2325, 15389, 150744, 4212, 351, 2684356941] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1567 : certOK3 1487 [1567, 2325, 15389, 150744, 4212, 351, 2684356941] = true := ok1487_1567C.down
private def ok1487_1571C : PLift (certOK3 1487 [1571, 2322, 15350, 149597, 4216, 351, 2691200409] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1571 : certOK3 1487 [1571, 2322, 15350, 149597, 4216, 351, 2691200409] = true := ok1487_1571C.down
private def ok1487_1579C : PLift (certOK3 1487 [1579, 2316, 15273, 147338, 4224, 352, 2704887345] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1579 : certOK3 1487 [1579, 2316, 15273, 147338, 4224, 352, 2704887345] = true := ok1487_1579C.down
private def ok1487_1583C : PLift (certOK3 1487 [1583, 2314, 15234, 146225, 4228, 352, 2711730813] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1583 : certOK3 1487 [1583, 2314, 15234, 146225, 4228, 352, 2711730813] = true := ok1487_1583C.down
private def ok1487_1597C : PLift (certOK3 1487 [1597, 2304, 15100, 142418, 4242, 353, 2735682951] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1597 : certOK3 1487 [1597, 2304, 15100, 142418, 4242, 353, 2735682951] = true := ok1487_1597C.down
private def ok1487_1601C : PLift (certOK3 1487 [1601, 2301, 15063, 141354, 4246, 354, 2742526419, 4242] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1601 : certOK3 1487 [1601, 2301, 15063, 141354, 4246, 354, 2742526419, 4242] = true := ok1487_1601C.down
private def ok1487_1607C : PLift (certOK3 1487 [1607, 2297, 15007, 139779, 4252, 354, 2752791621] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1607 : certOK3 1487 [1607, 2297, 15007, 139779, 4252, 354, 2752791621] = true := ok1487_1607C.down
private def ok1487_1609C : PLift (certOK3 1487 [1609, 2295, 14988, 139259, 4254, 354, 2756213355] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1609 : certOK3 1487 [1609, 2295, 14988, 139259, 4254, 354, 2756213355] = true := ok1487_1609C.down
private def ok1487_1613C : PLift (certOK3 1487 [1613, 2293, 14951, 138227, 4258, 355, 2763056823, 4254] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1613 : certOK3 1487 [1613, 2293, 14951, 138227, 4258, 355, 2763056823, 4254] = true := ok1487_1613C.down
private def ok1487_1619C : PLift (certOK3 1487 [1619, 2289, 14895, 136697, 4264, 355, 2773322025] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1619 : certOK3 1487 [1619, 2289, 14895, 136697, 4264, 355, 2773322025] = true := ok1487_1619C.down
private def ok1487_1621C : PLift (certOK3 1487 [1621, 2287, 14877, 136193, 4266, 355, 2776743759] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1621 : certOK3 1487 [1621, 2287, 14877, 136193, 4266, 355, 2776743759] = true := ok1487_1621C.down
private def ok1487_1627C : PLift (certOK3 1487 [1627, 2283, 14822, 134693, 4272, 356, 2787008961] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1627 : certOK3 1487 [1627, 2283, 14822, 134693, 4272, 356, 2787008961] = true := ok1487_1627C.down
private def ok1487_1637C : PLift (certOK3 1487 [1637, 2277, 14732, 132243, 4282, 357, 2804117631] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1637 : certOK3 1487 [1637, 2277, 14732, 132243, 4282, 357, 2804117631] = true := ok1487_1637C.down
private def ok1487_1657C : PLift (certOK3 1487 [1657, 2264, 14554, 127518, 4302, 358, 2838334971] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1657 : certOK3 1487 [1657, 2264, 14554, 127518, 4302, 358, 2838334971] = true := ok1487_1657C.down
private def ok1487_1663C : PLift (certOK3 1487 [1663, 2260, 14502, 126144, 4308, 359, 2848600173] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1663 : certOK3 1487 [1663, 2260, 14502, 126144, 4308, 359, 2848600173] = true := ok1487_1663C.down
private def ok1487_1667C : PLift (certOK3 1487 [1667, 2258, 14467, 125239, 4312, 359, 2855443641] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1667 : certOK3 1487 [1667, 2258, 14467, 125239, 4312, 359, 2855443641] = true := ok1487_1667C.down
private def ok1487_1669C : PLift (certOK3 1487 [1669, 2257, 14449, 124790, 4314, 359, 2858865375] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1669 : certOK3 1487 [1669, 2257, 14449, 124790, 4314, 359, 2858865375] = true := ok1487_1669C.down
private def ok1487_1693C : PLift (certOK3 1487 [1693, 2242, 14245, 119564, 4338, 361, 2899926183] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1693 : certOK3 1487 [1693, 2242, 14245, 119564, 4338, 361, 2899926183] = true := ok1487_1693C.down
private def ok1487_1697C : PLift (certOK3 1487 [1697, 2240, 14211, 118721, 4342, 362, 2906769651] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1697 : certOK3 1487 [1697, 2240, 14211, 118721, 4342, 362, 2906769651] = true := ok1487_1697C.down
private def ok1487_1699C : PLift (certOK3 1487 [1699, 2239, 14194, 118303, 4344, 362, 2910191385] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1699 : certOK3 1487 [1699, 2239, 14194, 118303, 4344, 362, 2910191385] = true := ok1487_1699C.down
private def ok1487_1709C : PLift (certOK3 1487 [1709, 2233, 14111, 116241, 4354, 363, 2927300055, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1709 : certOK3 1487 [1709, 2233, 14111, 116241, 4354, 363, 2927300055, 4350] = true := ok1487_1709C.down
private def ok1487_1721C : PLift (certOK3 1487 [1721, 2226, 14013, 113829, 4366, 364, 2947830459] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1721 : certOK3 1487 [1721, 2226, 14013, 113829, 4366, 364, 2947830459] = true := ok1487_1721C.down
private def ok1487_1723C : PLift (certOK3 1487 [1723, 2225, 13997, 113434, 4368, 364, 2951252193, 4362] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1723 : certOK3 1487 [1723, 2225, 13997, 113434, 4368, 364, 2951252193, 4362] = true := ok1487_1723C.down
private def ok1487_1733C : PLift (certOK3 1487 [1733, 2220, 13916, 111484, 4378, 365, 2968360863] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1733 : certOK3 1487 [1733, 2220, 13916, 111484, 4378, 365, 2968360863] = true := ok1487_1733C.down
private def ok1487_1741C : PLift (certOK3 1487 [1741, 2215, 13852, 109956, 4386, 365, 2982047799] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1741 : certOK3 1487 [1741, 2215, 13852, 109956, 4386, 365, 2982047799] = true := ok1487_1741C.down
private def ok1487_1747C : PLift (certOK3 1487 [1747, 2212, 13805, 108828, 4392, 366, 2992313001, 4386] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1747 : certOK3 1487 [1747, 2212, 13805, 108828, 4392, 366, 2992313001, 4386] = true := ok1487_1747C.down
private def ok1487_1753C : PLift (certOK3 1487 [1753, 2209, 13758, 107716, 4398, 366, 3002578203] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1753 : certOK3 1487 [1753, 2209, 13758, 107716, 4398, 366, 3002578203] = true := ok1487_1753C.down
private def ok1487_1759C : PLift (certOK3 1487 [1759, 2206, 13711, 106618, 4404, 367, 3012843405] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1759 : certOK3 1487 [1759, 2206, 13711, 106618, 4404, 367, 3012843405] = true := ok1487_1759C.down
private def ok1487_1777C : PLift (certOK3 1487 [1777, 2197, 13572, 103415, 4422, 368, 3043639011] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1777 : certOK3 1487 [1777, 2197, 13572, 103415, 4422, 368, 3043639011] = true := ok1487_1777C.down
private def ok1487_1783C : PLift (certOK3 1487 [1783, 2194, 13526, 102375, 4428, 369, 3053904213, 4422] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1783 : certOK3 1487 [1783, 2194, 13526, 102375, 4428, 369, 3053904213, 4422] = true := ok1487_1783C.down
private def ok1487_1787C : PLift (certOK3 1487 [1787, 2191, 13496, 101690, 4432, 369, 3060747681] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1787 : certOK3 1487 [1787, 2191, 13496, 101690, 4432, 369, 3060747681] = true := ok1487_1787C.down
private def ok1487_1789C : PLift (certOK3 1487 [1789, 2190, 13481, 101350, 4434, 369, 3064169415] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1789 : certOK3 1487 [1789, 2190, 13481, 101350, 4434, 369, 3064169415] = true := ok1487_1789C.down
private def ok1487_1801C : PLift (certOK3 1487 [1801, 2185, 13391, 99340, 4446, 370, 3084699819] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1801 : certOK3 1487 [1801, 2185, 13391, 99340, 4446, 370, 3084699819] = true := ok1487_1801C.down
private def ok1487_1811C : PLift (certOK3 1487 [1811, 2180, 13317, 97705, 4456, 371, 3101808489] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1811 : certOK3 1487 [1811, 2180, 13317, 97705, 4456, 371, 3101808489] = true := ok1487_1811C.down
private def ok1487_1823C : PLift (certOK3 1487 [1823, 2174, 13230, 95790, 4464, 372, 3122338893] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1823 : certOK3 1487 [1823, 2174, 13230, 95790, 4464, 372, 3122338893] = true := ok1487_1823C.down
private def ok1487_1831C : PLift (certOK3 1487 [1831, 2170, 13172, 94541, 1158, 96, 3136025829] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1831 : certOK3 1487 [1831, 2170, 13172, 94541, 1158, 96, 3136025829] = true := ok1487_1831C.down
private def ok1487_1847C : PLift (certOK3 1487 [1847, 2163, 13058, 92108, 1158, 96, 3163399701] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1847 : certOK3 1487 [1847, 2163, 13058, 92108, 1158, 96, 3163399701] = true := ok1487_1847C.down
private def ok1487_1861C : PLift (certOK3 1487 [1861, 2156, 12960, 90047, 1158, 96, 3187351839] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1861 : certOK3 1487 [1861, 2156, 12960, 90047, 1158, 96, 3187351839] = true := ok1487_1861C.down
private def ok1487_1867C : PLift (certOK3 1487 [1867, 2154, 12918, 89183, 1158, 96, 3197617041] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1867 : certOK3 1487 [1867, 2154, 12918, 89183, 1158, 96, 3197617041] = true := ok1487_1867C.down
private def ok1487_1871C : PLift (certOK3 1487 [1871, 2152, 12890, 88613, 1158, 96, 3204460509] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1871 : certOK3 1487 [1871, 2152, 12890, 88613, 1158, 96, 3204460509] = true := ok1487_1871C.down
private def ok1487_1873C : PLift (certOK3 1487 [1873, 2151, 12877, 88330, 1158, 96, 3207882243] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1873 : certOK3 1487 [1873, 2151, 12877, 88330, 1158, 96, 3207882243] = true := ok1487_1873C.down
private def ok1487_1877C : PLift (certOK3 1487 [1877, 2149, 12849, 87767, 1158, 96, 3214725711] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1877 : certOK3 1487 [1877, 2149, 12849, 87767, 1158, 96, 3214725711] = true := ok1487_1877C.down
private def ok1487_1879C : PLift (certOK3 1487 [1879, 2148, 12835, 87487, 1158, 96, 3218147445] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1879 : certOK3 1487 [1879, 2148, 12835, 87487, 1158, 96, 3218147445] = true := ok1487_1879C.down
private def ok1487_1889C : PLift (certOK3 1487 [1889, 2144, 12768, 86106, 1158, 96, 3235256115] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1889 : certOK3 1487 [1889, 2144, 12768, 86106, 1158, 96, 3235256115] = true := ok1487_1889C.down
private def ok1487_1901C : PLift (certOK3 1487 [1901, 2139, 12687, 84488, 1158, 96, 3255786519] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1901 : certOK3 1487 [1901, 2139, 12687, 84488, 1158, 96, 3255786519] = true := ok1487_1901C.down
private def ok1487_1907C : PLift (certOK3 1487 [1907, 2136, 12647, 83694, 1158, 96, 3266051721] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1907 : certOK3 1487 [1907, 2136, 12647, 83694, 1158, 96, 3266051721] = true := ok1487_1907C.down
private def ok1487_1913C : PLift (certOK3 1487 [1913, 2134, 12607, 82909, 1158, 96, 3276316923] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1913 : certOK3 1487 [1913, 2134, 12607, 82909, 1158, 96, 3276316923] = true := ok1487_1913C.down
private def ok1487_1931C : PLift (certOK3 1487 [1931, 2127, 12490, 80615, 1158, 96, 3307112529] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1931 : certOK3 1487 [1931, 2127, 12490, 80615, 1158, 96, 3307112529] = true := ok1487_1931C.down
private def ok1487_1933C : PLift (certOK3 1487 [1933, 2126, 12477, 80365, 1158, 96, 3310534263] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1933 : certOK3 1487 [1933, 2126, 12477, 80365, 1158, 96, 3310534263] = true := ok1487_1933C.down
private def ok1487_1949C : PLift (certOK3 1487 [1949, 2119, 12375, 78404, 1158, 96, 3337908135] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1949 : certOK3 1487 [1949, 2119, 12375, 78404, 1158, 96, 3337908135] = true := ok1487_1949C.down
private def ok1487_1951C : PLift (certOK3 1487 [1951, 2119, 12362, 78163, 1158, 96, 3341329869] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1951 : certOK3 1487 [1951, 2119, 12362, 78163, 1158, 96, 3341329869] = true := ok1487_1951C.down
private def ok1487_1973C : PLift (certOK3 1487 [1973, 2110, 12224, 75580, 1158, 96, 3378968943] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1973 : certOK3 1487 [1973, 2110, 12224, 75580, 1158, 96, 3378968943] = true := ok1487_1973C.down
private def ok1487_1979C : PLift (certOK3 1487 [1979, 2108, 12187, 74896, 1158, 96, 3389234145] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1979 : certOK3 1487 [1979, 2108, 12187, 74896, 1158, 96, 3389234145] = true := ok1487_1979C.down
private def ok1487_1987C : PLift (certOK3 1487 [1987, 2105, 12138, 73996, 1158, 96, 3402921081] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1987 : certOK3 1487 [1987, 2105, 12138, 73996, 1158, 96, 3402921081] = true := ok1487_1987C.down
private def ok1487_1993C : PLift (certOK3 1487 [1993, 2103, 12102, 73330, 1158, 96, 3413186283] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1993 : certOK3 1487 [1993, 2103, 12102, 73330, 1158, 96, 3413186283] = true := ok1487_1993C.down
private def ok1487_1997C : PLift (certOK3 1487 [1997, 2101, 12077, 72891, 1158, 96, 3420029751] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1997 : certOK3 1487 [1997, 2101, 12077, 72891, 1158, 96, 3420029751] = true := ok1487_1997C.down
private def ok1487_1999C : PLift (certOK3 1487 [1999, 2100, 12065, 72672, 1158, 96, 3423451485] = true) := ⟨by decide +kernel⟩
private lemma ok1487_1999 : certOK3 1487 [1999, 2100, 12065, 72672, 1158, 96, 3423451485] = true := ok1487_1999C.down
private def ok1487_2003C : PLift (certOK3 1487 [2003, 2099, 12041, 72238, 1158, 96, 3430294953] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2003 : certOK3 1487 [2003, 2099, 12041, 72238, 1158, 96, 3430294953] = true := ok1487_2003C.down
private def ok1487_2011C : PLift (certOK3 1487 [2011, 2096, 11993, 71380, 1158, 96, 3443981889] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2011 : certOK3 1487 [2011, 2096, 11993, 71380, 1158, 96, 3443981889] = true := ok1487_2011C.down
private def ok1487_2017C : PLift (certOK3 1487 [2017, 2094, 11958, 70746, 1158, 96, 3454247091] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2017 : certOK3 1487 [2017, 2094, 11958, 70746, 1158, 96, 3454247091] = true := ok1487_2017C.down
private def ok1487_2027C : PLift (certOK3 1487 [2027, 2090, 11899, 69705, 1158, 96, 3471355761] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2027 : certOK3 1487 [2027, 2090, 11899, 69705, 1158, 96, 3471355761] = true := ok1487_2027C.down
private def ok1487_2029C : PLift (certOK3 1487 [2029, 2089, 11887, 69499, 1158, 96, 3474777495] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2029 : certOK3 1487 [2029, 2089, 11887, 69499, 1158, 96, 3474777495] = true := ok1487_2029C.down
private def ok1487_2039C : PLift (certOK3 1487 [2039, 2086, 11829, 68483, 1158, 96, 3491886165] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2039 : certOK3 1487 [2039, 2086, 11829, 68483, 1158, 96, 3491886165] = true := ok1487_2039C.down
private def ok1487_2053C : PLift (certOK3 1487 [2053, 2081, 11748, 67093, 1158, 96, 3515838303] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2053 : certOK3 1487 [2053, 2081, 11748, 67093, 1158, 96, 3515838303] = true := ok1487_2053C.down
private def ok1487_2063C : PLift (certOK3 1487 [2063, 2078, 11691, 66123, 1158, 96, 3532946973] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2063 : certOK3 1487 [2063, 2078, 11691, 66123, 1158, 96, 3532946973] = true := ok1487_2063C.down
private def ok1487_2069C : PLift (certOK3 1487 [2069, 2076, 11657, 65550, 1158, 96, 3543212175] = true) := ⟨by decide +kernel⟩
private lemma ok1487_2069 : certOK3 1487 [2069, 2076, 11657, 65550, 1158, 96, 3543212175] = true := ok1487_2069C.down

private def window1487C : PLift (windowOK4 1487 1489 2073 [1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069] = true) := ⟨by decide +kernel⟩

private lemma chain1487 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1487,1,false)] (1487 + 2) 4 (10^21) := by
  refine linkG4 window1487C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1487_1489, boxG3 ok1487_1493, boxG3 ok1487_1499, boxG3 ok1487_1511, boxG3 ok1487_1523, boxG3 ok1487_1531, boxG3 ok1487_1543, boxG3 ok1487_1549, boxG3 ok1487_1553, boxG3 ok1487_1559, boxG3 ok1487_1567, boxG3 ok1487_1571, boxG3 ok1487_1579, boxG3 ok1487_1583, boxG3 ok1487_1597, boxG3 ok1487_1601, boxG3 ok1487_1607, boxG3 ok1487_1609, boxG3 ok1487_1613, boxG3 ok1487_1619, boxG3 ok1487_1621, boxG3 ok1487_1627, boxG3 ok1487_1637, boxG3 ok1487_1657, boxG3 ok1487_1663, boxG3 ok1487_1667, boxG3 ok1487_1669, boxG3 ok1487_1693, boxG3 ok1487_1697, boxG3 ok1487_1699, boxG3 ok1487_1709, boxG3 ok1487_1721, boxG3 ok1487_1723, boxG3 ok1487_1733, boxG3 ok1487_1741, boxG3 ok1487_1747, boxG3 ok1487_1753, boxG3 ok1487_1759, boxG3 ok1487_1777, boxG3 ok1487_1783, boxG3 ok1487_1787, boxG3 ok1487_1789, boxG3 ok1487_1801, boxG3 ok1487_1811, boxG3 ok1487_1823, boxG3 ok1487_1831, boxG3 ok1487_1847, boxG3 ok1487_1861, boxG3 ok1487_1867, boxG3 ok1487_1871, boxG3 ok1487_1873, boxG3 ok1487_1877, boxG3 ok1487_1879, boxG3 ok1487_1889, boxG3 ok1487_1901, boxG3 ok1487_1907, boxG3 ok1487_1913, boxG3 ok1487_1931, boxG3 ok1487_1933, boxG3 ok1487_1949, boxG3 ok1487_1951, boxG3 ok1487_1973, boxG3 ok1487_1979, boxG3 ok1487_1987, boxG3 ok1487_1993, boxG3 ok1487_1997, boxG3 ok1487_1999, boxG3 ok1487_2003, boxG3 ok1487_2011, boxG3 ok1487_2017, boxG3 ok1487_2027, boxG3 ok1487_2029, boxG3 ok1487_2039, boxG3 ok1487_2053, boxG3 ok1487_2063, boxG3 ok1487_2069]

private def ok1489_1493C : PLift (certOK3 1489 [1493, 2382, 16141, 174021, 4140, 345, 2561188305] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1493 : certOK3 1489 [1493, 2382, 16141, 174021, 4140, 345, 2561188305] = true := ok1489_1493C.down
private def ok1489_1499C : PLift (certOK3 1489 [1499, 2377, 16076, 171943, 4146, 345, 2571467295] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1499 : certOK3 1489 [1499, 2377, 16076, 171943, 4146, 345, 2571467295] = true := ok1489_1499C.down
private def ok1489_1511C : PLift (certOK3 1489 [1511, 2367, 15949, 167884, 4158, 346, 2592025275] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1511 : certOK3 1489 [1511, 2367, 15949, 167884, 4158, 346, 2592025275] = true := ok1489_1511C.down
private def ok1489_1523C : PLift (certOK3 1489 [1523, 2357, 15823, 163952, 4170, 347, 2612583255] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1523 : certOK3 1489 [1523, 2357, 15823, 163952, 4170, 347, 2612583255] = true := ok1489_1523C.down
private def ok1489_1531C : PLift (certOK3 1489 [1531, 2351, 15740, 161398, 4178, 348, 2626288575, 4170] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1531 : certOK3 1489 [1531, 2351, 15740, 161398, 4178, 348, 2626288575, 4170] = true := ok1489_1531C.down
private def ok1489_1543C : PLift (certOK3 1489 [1543, 2342, 15618, 157667, 4190, 349, 2646846555] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1543 : certOK3 1489 [1543, 2342, 15618, 157667, 4190, 349, 2646846555] = true := ok1489_1543C.down
private def ok1489_1549C : PLift (certOK3 1489 [1549, 2337, 15558, 155844, 4196, 350, 2657125545] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1549 : certOK3 1489 [1549, 2337, 15558, 155844, 4196, 350, 2657125545] = true := ok1489_1549C.down
private def ok1489_1553C : PLift (certOK3 1489 [1553, 2334, 15518, 154644, 4200, 350, 2663978205] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1553 : certOK3 1489 [1553, 2334, 15518, 154644, 4200, 350, 2663978205] = true := ok1489_1553C.down
private def ok1489_1559C : PLift (certOK3 1489 [1559, 2329, 15458, 152868, 4206, 350, 2674257195] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1559 : certOK3 1489 [1559, 2329, 15458, 152868, 4206, 350, 2674257195] = true := ok1489_1559C.down
private def ok1489_1567C : PLift (certOK3 1489 [1567, 2324, 15379, 150542, 4214, 351, 2687962515] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1567 : certOK3 1489 [1567, 2324, 15379, 150542, 4214, 351, 2687962515] = true := ok1489_1567C.down
private def ok1489_1571C : PLift (certOK3 1489 [1571, 2321, 15340, 149396, 4218, 351, 2694815175] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1571 : certOK3 1489 [1571, 2321, 15340, 149396, 4218, 351, 2694815175] = true := ok1489_1571C.down
private def ok1489_1579C : PLift (certOK3 1489 [1579, 2315, 15262, 147140, 4226, 352, 2708520495] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1579 : certOK3 1489 [1579, 2315, 15262, 147140, 4226, 352, 2708520495] = true := ok1489_1579C.down
private def ok1489_1583C : PLift (certOK3 1489 [1583, 2312, 15224, 146029, 4230, 352, 2715373155] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1583 : certOK3 1489 [1583, 2312, 15224, 146029, 4230, 352, 2715373155] = true := ok1489_1583C.down
private def ok1489_1597C : PLift (certOK3 1489 [1597, 2302, 15090, 142226, 4244, 354, 2739357465] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1597 : certOK3 1489 [1597, 2302, 15090, 142226, 4244, 354, 2739357465] = true := ok1489_1597C.down
private def ok1489_1601C : PLift (certOK3 1489 [1601, 2299, 15053, 141164, 4248, 354, 2746210125] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1601 : certOK3 1489 [1601, 2299, 15053, 141164, 4248, 354, 2746210125] = true := ok1489_1601C.down
private def ok1489_1607C : PLift (certOK3 1489 [1607, 2295, 14997, 139591, 4254, 354, 2756489115] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1607 : certOK3 1489 [1607, 2295, 14997, 139591, 4254, 354, 2756489115] = true := ok1489_1607C.down
private def ok1489_1609C : PLift (certOK3 1489 [1609, 2294, 14978, 139072, 4256, 355, 2759915445] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1609 : certOK3 1489 [1609, 2294, 14978, 139072, 4256, 355, 2759915445] = true := ok1489_1609C.down
private def ok1489_1613C : PLift (certOK3 1489 [1613, 2291, 14941, 138041, 4260, 355, 2766768105] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1613 : certOK3 1489 [1613, 2291, 14941, 138041, 4260, 355, 2766768105] = true := ok1489_1613C.down
private def ok1489_1619C : PLift (certOK3 1489 [1619, 2287, 14885, 136514, 4266, 355, 2777047095] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1619 : certOK3 1489 [1619, 2287, 14885, 136514, 4266, 355, 2777047095] = true := ok1489_1619C.down
private def ok1489_1621C : PLift (certOK3 1489 [1621, 2286, 14867, 136010, 4268, 356, 2780473425] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1621 : certOK3 1489 [1621, 2286, 14867, 136010, 4268, 356, 2780473425] = true := ok1489_1621C.down
private def ok1489_1627C : PLift (certOK3 1489 [1627, 2282, 14812, 134512, 4274, 356, 2790752415] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1627 : certOK3 1489 [1627, 2282, 14812, 134512, 4274, 356, 2790752415] = true := ok1489_1627C.down
private def ok1489_1637C : PLift (certOK3 1489 [1637, 2275, 14722, 132065, 4284, 357, 2807884065] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1637 : certOK3 1489 [1637, 2275, 14722, 132065, 4284, 357, 2807884065] = true := ok1489_1637C.down
private def ok1489_1657C : PLift (certOK3 1489 [1657, 2263, 14544, 127346, 4304, 359, 2842147365] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1657 : certOK3 1489 [1657, 2263, 14544, 127346, 4304, 359, 2842147365] = true := ok1489_1657C.down
private def ok1489_1663C : PLift (certOK3 1489 [1663, 2259, 14492, 125975, 4310, 359, 2852426355] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1663 : certOK3 1489 [1663, 2259, 14492, 125975, 4310, 359, 2852426355] = true := ok1489_1663C.down
private def ok1489_1667C : PLift (certOK3 1489 [1667, 2256, 14457, 125071, 4314, 359, 2859279015] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1667 : certOK3 1489 [1667, 2256, 14457, 125071, 4314, 359, 2859279015] = true := ok1489_1667C.down
private def ok1489_1669C : PLift (certOK3 1489 [1669, 2255, 14440, 124622, 4316, 360, 2862705345] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1669 : certOK3 1489 [1669, 2255, 14440, 124622, 4316, 360, 2862705345] = true := ok1489_1669C.down
private def ok1489_1693C : PLift (certOK3 1489 [1693, 2241, 14235, 119403, 4340, 362, 2903821305] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1693 : certOK3 1489 [1693, 2241, 14235, 119403, 4340, 362, 2903821305] = true := ok1489_1693C.down
private def ok1489_1697C : PLift (certOK3 1489 [1697, 2239, 14202, 118562, 4344, 362, 2910673965] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1697 : certOK3 1489 [1697, 2239, 14202, 118562, 4344, 362, 2910673965] = true := ok1489_1697C.down
private def ok1489_1699C : PLift (certOK3 1489 [1699, 2237, 14185, 118144, 4346, 362, 2914100295] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1699 : certOK3 1489 [1699, 2237, 14185, 118144, 4346, 362, 2914100295] = true := ok1489_1699C.down
private def ok1489_1709C : PLift (certOK3 1489 [1709, 2232, 14102, 116085, 4356, 363, 2931231945, 4350] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1709 : certOK3 1489 [1709, 2232, 14102, 116085, 4356, 363, 2931231945, 4350] = true := ok1489_1709C.down
private def ok1489_1721C : PLift (certOK3 1489 [1721, 2225, 14004, 113676, 4368, 364, 2951789925] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1721 : certOK3 1489 [1721, 2225, 14004, 113676, 4368, 364, 2951789925] = true := ok1489_1721C.down
private def ok1489_1723C : PLift (certOK3 1489 [1723, 2224, 13987, 113281, 4370, 364, 2955216255] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1723 : certOK3 1489 [1723, 2224, 13987, 113281, 4370, 364, 2955216255] = true := ok1489_1723C.down
private def ok1489_1733C : PLift (certOK3 1489 [1733, 2218, 13907, 111334, 4380, 365, 2972347905] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1733 : certOK3 1489 [1733, 2218, 13907, 111334, 4380, 365, 2972347905] = true := ok1489_1733C.down
private def ok1489_1741C : PLift (certOK3 1489 [1741, 2214, 13843, 109808, 4388, 366, 2986053225] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1741 : certOK3 1489 [1741, 2214, 13843, 109808, 4388, 366, 2986053225] = true := ok1489_1741C.down
private def ok1489_1747C : PLift (certOK3 1489 [1747, 2211, 13795, 108682, 4394, 366, 2996332215] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1747 : certOK3 1489 [1747, 2211, 13795, 108682, 4394, 366, 2996332215] = true := ok1489_1747C.down
private def ok1489_1753C : PLift (certOK3 1489 [1753, 2208, 13748, 107571, 4400, 367, 3006611205] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1753 : certOK3 1489 [1753, 2208, 13748, 107571, 4400, 367, 3006611205] = true := ok1489_1753C.down
private def ok1489_1759C : PLift (certOK3 1489 [1759, 2204, 13701, 106475, 4406, 367, 3016890195] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1759 : certOK3 1489 [1759, 2204, 13701, 106475, 4406, 367, 3016890195] = true := ok1489_1759C.down
private def ok1489_1777C : PLift (certOK3 1489 [1777, 2195, 13563, 103276, 4424, 369, 3047727165] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1777 : certOK3 1489 [1777, 2195, 13563, 103276, 4424, 369, 3047727165] = true := ok1489_1777C.down
private def ok1489_1783C : PLift (certOK3 1489 [1783, 2192, 13517, 102238, 4430, 369, 3058006155] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1783 : certOK3 1489 [1783, 2192, 13517, 102238, 4430, 369, 3058006155] = true := ok1489_1783C.down
private def ok1489_1787C : PLift (certOK3 1489 [1787, 2190, 13487, 101554, 4434, 369, 3064858815] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1787 : certOK3 1489 [1787, 2190, 13487, 101554, 4434, 369, 3064858815] = true := ok1489_1787C.down
private def ok1489_1789C : PLift (certOK3 1489 [1789, 2189, 13472, 101214, 4436, 370, 3068285145] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1789 : certOK3 1489 [1789, 2189, 13472, 101214, 4436, 370, 3068285145] = true := ok1489_1789C.down
private def ok1489_1801C : PLift (certOK3 1489 [1801, 2183, 13382, 99206, 4448, 371, 3088843125] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1801 : certOK3 1489 [1801, 2183, 13382, 99206, 4448, 371, 3088843125] = true := ok1489_1801C.down
private def ok1489_1811C : PLift (certOK3 1489 [1811, 2178, 13308, 97574, 4458, 371, 3105974775] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1811 : certOK3 1489 [1811, 2178, 13308, 97574, 4458, 371, 3105974775] = true := ok1489_1811C.down
private def ok1489_1823C : PLift (certOK3 1489 [1823, 2172, 13221, 95662, 4470, 372, 3126532755] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1823 : certOK3 1489 [1823, 2172, 13221, 95662, 4470, 372, 3126532755] = true := ok1489_1823C.down
private def ok1489_1831C : PLift (certOK3 1489 [1831, 2169, 13163, 94415, 1158, 96, 3140238075] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1831 : certOK3 1489 [1831, 2169, 13163, 94415, 1158, 96, 3140238075] = true := ok1489_1831C.down
private def ok1489_1847C : PLift (certOK3 1489 [1847, 2161, 13049, 91985, 1158, 96, 3167648715] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1847 : certOK3 1489 [1847, 2161, 13049, 91985, 1158, 96, 3167648715] = true := ok1489_1847C.down
private def ok1489_1861C : PLift (certOK3 1489 [1861, 2155, 12951, 89926, 1158, 96, 3191633025] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1861 : certOK3 1489 [1861, 2155, 12951, 89926, 1158, 96, 3191633025] = true := ok1489_1861C.down
private def ok1489_1867C : PLift (certOK3 1489 [1867, 2152, 12909, 89063, 1158, 96, 3201912015] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1867 : certOK3 1489 [1867, 2152, 12909, 89063, 1158, 96, 3201912015] = true := ok1489_1867C.down
private def ok1489_1871C : PLift (certOK3 1489 [1871, 2151, 12882, 88494, 1158, 96, 3208764675] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1871 : certOK3 1489 [1871, 2151, 12882, 88494, 1158, 96, 3208764675] = true := ok1489_1871C.down
private def ok1489_1873C : PLift (certOK3 1489 [1873, 2150, 12868, 88211, 1158, 96, 3212191005] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1873 : certOK3 1489 [1873, 2150, 12868, 88211, 1158, 96, 3212191005] = true := ok1489_1873C.down
private def ok1489_1877C : PLift (certOK3 1489 [1877, 2148, 12841, 87649, 1158, 96, 3219043665] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1877 : certOK3 1489 [1877, 2148, 12841, 87649, 1158, 96, 3219043665] = true := ok1489_1877C.down
private def ok1489_1879C : PLift (certOK3 1489 [1879, 2147, 12827, 87370, 1158, 96, 3222469995] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1879 : certOK3 1489 [1879, 2147, 12827, 87370, 1158, 96, 3222469995] = true := ok1489_1879C.down
private def ok1489_1889C : PLift (certOK3 1489 [1889, 2143, 12759, 85991, 1158, 96, 3239601645] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1889 : certOK3 1489 [1889, 2143, 12759, 85991, 1158, 96, 3239601645] = true := ok1489_1889C.down
private def ok1489_1901C : PLift (certOK3 1489 [1901, 2138, 12679, 84374, 1158, 96, 3260159625] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1901 : certOK3 1489 [1901, 2138, 12679, 84374, 1158, 96, 3260159625] = true := ok1489_1901C.down
private def ok1489_1907C : PLift (certOK3 1489 [1907, 2135, 12639, 83581, 1158, 96, 3270438615] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1907 : certOK3 1489 [1907, 2135, 12639, 83581, 1158, 96, 3270438615] = true := ok1489_1907C.down
private def ok1489_1913C : PLift (certOK3 1489 [1913, 2133, 12599, 82798, 1158, 96, 3280717605] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1913 : certOK3 1489 [1913, 2133, 12599, 82798, 1158, 96, 3280717605] = true := ok1489_1913C.down
private def ok1489_1931C : PLift (certOK3 1489 [1931, 2125, 12482, 80506, 1158, 96, 3311554575] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1931 : certOK3 1489 [1931, 2125, 12482, 80506, 1158, 96, 3311554575] = true := ok1489_1931C.down
private def ok1489_1933C : PLift (certOK3 1489 [1933, 2124, 12469, 80257, 1158, 96, 3314980905] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1933 : certOK3 1489 [1933, 2124, 12469, 80257, 1158, 96, 3314980905] = true := ok1489_1933C.down
private def ok1489_1949C : PLift (certOK3 1489 [1949, 2118, 12366, 78299, 1158, 96, 3342391545] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1949 : certOK3 1489 [1949, 2118, 12366, 78299, 1158, 96, 3342391545] = true := ok1489_1949C.down
private def ok1489_1951C : PLift (certOK3 1489 [1951, 2117, 12354, 78058, 1158, 96, 3345817875] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1951 : certOK3 1489 [1951, 2117, 12354, 78058, 1158, 96, 3345817875] = true := ok1489_1951C.down
private def ok1489_1973C : PLift (certOK3 1489 [1973, 2109, 12216, 75479, 1158, 96, 3383507505] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1973 : certOK3 1489 [1973, 2109, 12216, 75479, 1158, 96, 3383507505] = true := ok1489_1973C.down
private def ok1489_1979C : PLift (certOK3 1489 [1979, 2106, 12179, 74795, 1158, 96, 3393786495] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1979 : certOK3 1489 [1979, 2106, 12179, 74795, 1158, 96, 3393786495] = true := ok1489_1979C.down
private def ok1489_1987C : PLift (certOK3 1489 [1987, 2103, 12130, 73896, 1158, 96, 3407491815] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1987 : certOK3 1489 [1987, 2103, 12130, 73896, 1158, 96, 3407491815] = true := ok1489_1987C.down
private def ok1489_1993C : PLift (certOK3 1489 [1993, 2101, 12094, 73232, 1158, 96, 3417770805] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1993 : certOK3 1489 [1993, 2101, 12094, 73232, 1158, 96, 3417770805] = true := ok1489_1993C.down
private def ok1489_1997C : PLift (certOK3 1489 [1997, 2100, 12069, 72793, 1158, 96, 3424623465] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1997 : certOK3 1489 [1997, 2100, 12069, 72793, 1158, 96, 3424623465] = true := ok1489_1997C.down
private def ok1489_1999C : PLift (certOK3 1489 [1999, 2099, 12057, 72575, 1158, 96, 3428049795] = true) := ⟨by decide +kernel⟩
private lemma ok1489_1999 : certOK3 1489 [1999, 2099, 12057, 72575, 1158, 96, 3428049795] = true := ok1489_1999C.down
private def ok1489_2003C : PLift (certOK3 1489 [2003, 2098, 12033, 72141, 1158, 96, 3434902455] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2003 : certOK3 1489 [2003, 2098, 12033, 72141, 1158, 96, 3434902455] = true := ok1489_2003C.down
private def ok1489_2011C : PLift (certOK3 1489 [2011, 2095, 11985, 71285, 1158, 96, 3448607775] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2011 : certOK3 1489 [2011, 2095, 11985, 71285, 1158, 96, 3448607775] = true := ok1489_2011C.down
private def ok1489_2017C : PLift (certOK3 1489 [2017, 2092, 11950, 70651, 1158, 96, 3458886765] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2017 : certOK3 1489 [2017, 2092, 11950, 70651, 1158, 96, 3458886765] = true := ok1489_2017C.down
private def ok1489_2027C : PLift (certOK3 1489 [2027, 2089, 11891, 69611, 1158, 96, 3476018415] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2027 : certOK3 1489 [2027, 2089, 11891, 69611, 1158, 96, 3476018415] = true := ok1489_2027C.down
private def ok1489_2029C : PLift (certOK3 1489 [2029, 2088, 11879, 69406, 1158, 96, 3479444745] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2029 : certOK3 1489 [2029, 2088, 11879, 69406, 1158, 96, 3479444745] = true := ok1489_2029C.down
private def ok1489_2039C : PLift (certOK3 1489 [2039, 2085, 11821, 68391, 1158, 96, 3496576395] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2039 : certOK3 1489 [2039, 2085, 11821, 68391, 1158, 96, 3496576395] = true := ok1489_2039C.down
private def ok1489_2053C : PLift (certOK3 1489 [2053, 2080, 11740, 67003, 1158, 96, 3520560705] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2053 : certOK3 1489 [2053, 2080, 11740, 67003, 1158, 96, 3520560705] = true := ok1489_2053C.down
private def ok1489_2063C : PLift (certOK3 1489 [2063, 2076, 11683, 66034, 1158, 96, 3537692355] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2063 : certOK3 1489 [2063, 2076, 11683, 66034, 1158, 96, 3537692355] = true := ok1489_2063C.down
private def ok1489_2069C : PLift (certOK3 1489 [2069, 2074, 11650, 65462, 1158, 96, 3547971345] = true) := ⟨by decide +kernel⟩
private lemma ok1489_2069 : certOK3 1489 [2069, 2074, 11650, 65462, 1158, 96, 3547971345] = true := ok1489_2069C.down

private def window1489C : PLift (windowOK4 1489 1491 2072 [1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069] = true) := ⟨by decide +kernel⟩

private lemma chain1489 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1489,1,false)] (1489 + 2) 4 (10^21) := by
  refine linkG4 window1489C.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3 ok1489_1493, boxG3 ok1489_1499, boxG3 ok1489_1511, boxG3 ok1489_1523, boxG3 ok1489_1531, boxG3 ok1489_1543, boxG3 ok1489_1549, boxG3 ok1489_1553, boxG3 ok1489_1559, boxG3 ok1489_1567, boxG3 ok1489_1571, boxG3 ok1489_1579, boxG3 ok1489_1583, boxG3 ok1489_1597, boxG3 ok1489_1601, boxG3 ok1489_1607, boxG3 ok1489_1609, boxG3 ok1489_1613, boxG3 ok1489_1619, boxG3 ok1489_1621, boxG3 ok1489_1627, boxG3 ok1489_1637, boxG3 ok1489_1657, boxG3 ok1489_1663, boxG3 ok1489_1667, boxG3 ok1489_1669, boxG3 ok1489_1693, boxG3 ok1489_1697, boxG3 ok1489_1699, boxG3 ok1489_1709, boxG3 ok1489_1721, boxG3 ok1489_1723, boxG3 ok1489_1733, boxG3 ok1489_1741, boxG3 ok1489_1747, boxG3 ok1489_1753, boxG3 ok1489_1759, boxG3 ok1489_1777, boxG3 ok1489_1783, boxG3 ok1489_1787, boxG3 ok1489_1789, boxG3 ok1489_1801, boxG3 ok1489_1811, boxG3 ok1489_1823, boxG3 ok1489_1831, boxG3 ok1489_1847, boxG3 ok1489_1861, boxG3 ok1489_1867, boxG3 ok1489_1871, boxG3 ok1489_1873, boxG3 ok1489_1877, boxG3 ok1489_1879, boxG3 ok1489_1889, boxG3 ok1489_1901, boxG3 ok1489_1907, boxG3 ok1489_1913, boxG3 ok1489_1931, boxG3 ok1489_1933, boxG3 ok1489_1949, boxG3 ok1489_1951, boxG3 ok1489_1973, boxG3 ok1489_1979, boxG3 ok1489_1987, boxG3 ok1489_1993, boxG3 ok1489_1997, boxG3 ok1489_1999, boxG3 ok1489_2003, boxG3 ok1489_2011, boxG3 ok1489_2017, boxG3 ok1489_2027, boxG3 ok1489_2029, boxG3 ok1489_2039, boxG3 ok1489_2053, boxG3 ok1489_2063, boxG3 ok1489_2069]


private def band_okC : PLift (bandOK 1481 1493 [1481, 1483, 1487, 1489] = true) := ⟨by decide +kernel⟩

private lemma chains : ∀ q ∈ [1481, 1483, 1487, 1489], Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [chain1481, chain1483, chain1487, chain1489]

end Erdos470Band1481

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := Erdos470Band1481.bandG5 Erdos470Band1481.band_okC.down Erdos470Band1481.chains
