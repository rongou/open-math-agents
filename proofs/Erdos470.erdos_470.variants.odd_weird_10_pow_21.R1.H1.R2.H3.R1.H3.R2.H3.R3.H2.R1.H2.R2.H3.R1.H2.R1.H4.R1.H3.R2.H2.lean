import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2
import Mathlib


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1449 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1363 3 (10^21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1449 3 (10^21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2.H2 := fun connective covered => connective covered

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H4.R1.H3.R2.H2.R1.H1:
-- the linking hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H4.R1.H3.R2.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21).
-- Thanks: the pure-ℕ sigmaPE_u2 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box_u2-closure proofs of sibling steps (pull requests 235310 and 235023).

/-!
Linking step for the prefix 3, 5, 7, 11, 1319 with three more primes, the first at least 1363.
Split on that first tail prime q (odd, prime):
* q ≥ 1449: the last assumption.
* q ∈ {1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447}: the box_u2 (1319, q) is proved here (namespace Box1319xq), by the same
  certificate method as the sibling boxes: abundance caps p2 and p3, n < 10^21 leaves
  (e, a1) ∈ {(1,1), (2,1), (1,2)}, and exact interval lists cover Δ = σ(n) - 2n by proper
  divisors (one exceptional Δ handled by adding the divisor p2).
* Every other odd q in [1363, 1448] is composite.
-/

namespace Erdos470Link1319


private def Closes_u2 (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def LIMIT_u2 : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE_u2` and multiplicative divisor sum -/

private def sigmaPE_u2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE_u2 p e + p ^ (e + 1)

private lemma sigmaPE_pos_u2 (p e : ℕ) : 0 < sigmaPE_u2 p e := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih => simp only [sigmaPE_u2]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow_u2 (p e : ℕ) : p ^ e ≤ sigmaPE_u2 p e := by
  cases e with
  | zero => simp [sigmaPE_u2]
  | succ e => simp only [sigmaPE_u2]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum_u2 (p e : ℕ) :
    sigmaPE_u2 p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih => rw [sigmaPE_u2, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE_u2 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE_u2 p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum_u2]

private lemma sigmaPE_succ_eq_u2 (p e : ℕ) :
    sigmaPE_u2 p (e + 1) = 1 + p * sigmaPE_u2 p e := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih =>
    change sigmaPE_u2 p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE_u2 p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one_u2 {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE_u2 p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE_u2]; omega
  | succ e ih =>
    simp only [sigmaPE_u2]
    have h1 : (sigmaPE_u2 p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE_u2 p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt_u2 {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE_u2 p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one_u2 hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le_u2 {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE_u2 p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE_u2 p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt_u2 hp1 e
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
  have h3 : (sigmaPE_u2 p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE_u2 p e * (b - 1)) * p
        = sigmaPE_u2 p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE_u2 p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE_u2 p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime_u2 {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow_u2 {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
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

private lemma sum_divisors_eq_prod_sigmaPE_u2 : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE_u2 p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow_u2 hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime_u2 hcop, sum_divisors_prime_pow_eq_sigmaPE_u2 hp e,
      sum_divisors_eq_prod_sigmaPE_u2 tl htl_primes hpw'.2]

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

private def ValidIvs_u2 (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv_u2 (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv_u2 {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs_u2 S acc) :
    ValidIvs_u2 S (pushIv_u2 iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv_u2, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv_u2]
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

private def mergeIvsRev_u2 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev_u2 fuel xs [] (pushIv_u2 x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev_u2 fuel [] ys (pushIv_u2 y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev_u2 fuel xs (y :: ys) (pushIv_u2 x acc)
    else mergeIvsRev_u2 fuel (x :: xs) ys (pushIv_u2 y acc)

private lemma validIvs_mergeIvsRev_u2 {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs_u2 S xs → ValidIvs_u2 S ys → ValidIvs_u2 S acc →
      ValidIvs_u2 S (mergeIvsRev_u2 fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev_u2, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev_u2 fuel xs [] (pushIv_u2 x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv_u2 (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev_u2 fuel [] ys (pushIv_u2 y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv_u2 (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev_u2]
    split_ifs
    · exact validIvs_mergeIvsRev_u2 fuel xs (y :: ys) (pushIv_u2 x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv_u2 (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev_u2 fuel (x :: xs) ys (pushIv_u2 y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv_u2 (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs_u2 (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev_u2 (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs_u2 {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs_u2 S xs) (hys : ValidIvs_u2 S ys) :
    ValidIvs_u2 S (mergeIvs_u2 xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev_u2 _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs_u2 (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs_u2 ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs_u2 {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs_u2 S ivs) :
    ValidIvs_u2 (insert x S) (stepIvs_u2 ivs x) := by
  apply validIvs_mergeIvs_u2
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs_u2 : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs_u2 (subsetSumIvs_u2 xs) x

private lemma validIvs_subsetSumIvs_u2 : ∀ (l : List ℕ), l.Nodup → ValidIvs_u2 l.toFinset (subsetSumIvs_u2 l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs_u2, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs_u2 xs hnd'
    have hstep := validIvs_stepIvs_u2 hnot ih
    simpa [subsetSumIvs_u2, List.toFinset_cons] using hstep

private def nodupBool_u2 : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool_u2 xs

private lemma nodup_of_nodupBool_u2 : ∀ {l : List ℕ}, nodupBool_u2 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool_u2, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool_u2 h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym_u2 {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE_u2 p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE_u2 p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE_u2, S]
    · simpa [sigmaPE_u2, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE_u2 p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos_u2 p k)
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
      rw [sigmaPE_succ_eq_u2]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE_u2 p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq_u2]; dsimp only [Sk]; ring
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

private lemma pseudoperfect_of_complement_u2 {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega


namespace Box1319x1367

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1366 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1367 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1367 a1 * 1366 < 1367 ^ a1 * 1367 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1367) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1366 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1367 a1 * 1366)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1367 ^ a1 * 1367)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1367 * b2 * b3) := by ring

private lemma p2_lt_1801_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1801 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1801) (b3 := 1803) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1367 * 1801 * 1803 ≤
      2 * (1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155) <
      (2 * n) * ((1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155) := by
    calc s * ((1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155)
        = s * (1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1367 * 1801 * 1803) := hlt
      _ ≤ n * (2 * (1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1366 * (1801 - 1) * (1803 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2634_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1369 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2634 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1369) (b3 := 2634) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1367 * 1369 * 2634 ≤
      2 * (1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155) <
      (2 * n) * ((1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155) := by
    calc s * ((1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155)
        = s * (1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1367 * 1369 * 2634) := hlt
      _ ≤ n * (2 * (1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1366 * (1369 - 1) * (2634 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1369 ≤ p2) (hp3 : 1369 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1368 < p2 ^ a2 * 1369 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1369) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1368 < p3 ^ a3 * 1369 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1369) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1368 * 1368) <
      (p2 ^ a2 * p3 ^ a3) * (1369 * 1369) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1368 * 1368)
        = (sigmaPE_u2 p2 a2 * 1368) * (sigmaPE_u2 p3 a3 * 1368) := by ring
      _ < (p2 ^ a2 * 1369) * (p3 ^ a3 * 1369) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1369 * 1369) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1369 * 1369) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1368 * 1368) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1369 * 1369)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1368 * 1368)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1368 * 1368) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1367, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   694183105, 416509863, 297507045, 189322665, 138836621, 99169015, 63107555, 59501409,
   37864533, 27046095, 19833803, 12621511, 9015365, 5409219, 1803073, 1578885,
   1523445, 526295, 507815, 315777, 304689, 225555, 217635, 143535,
   138495, 105259, 101563, 75185, 72545, 47845, 46165, 45111,
   43527, 28707, 27699, 20505, 19785, 15037, 14509, 9569,
   9233, 6835, 6595, 4101, 3957, 1367, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1367, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   915627515495, 549376509297, 392411792355, 249716595135, 183125503099, 130803930785, 83238865045, 78482358471,
   49943319027, 35673799305, 26160786157, 16647773009, 11891266435, 7134759861, 2378253287, 2082549315,
   2009423955, 694183105, 669807985, 416509863, 401884791, 297507045, 287060565, 189322665,
   182674905, 138836621, 133961597, 99169015, 95686855, 63107555, 60891635, 59501409,
   57412113, 37864533, 36534981, 27046095, 26096415, 19833803, 19137371, 12621511,
   12178327, 9015365, 8698805, 5409219, 5219283, 1803073, 1739761, 1578885,
   1523445, 526295, 507815, 315777, 304689, 225555, 217635, 143535,
   138495, 105259, 101563, 75185, 72545, 47845, 46165, 45111,
   43527, 28707, 27699, 20505, 19785, 15037, 14509, 9569,
   9233, 6835, 6595, 4101, 3957, 1367, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1367 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   948948304535, 569368982721, 406692130515, 258804083055, 189789660907, 135564043505, 86268027685, 81338426103,
   51760816611, 36972011865, 27112808701, 17253605537, 12324003955, 7394402373, 2464800791, 2158335795,
   2082549315, 719445265, 694183105, 431667159, 416509863, 308333685, 297507045, 196212345,
   189322665, 143889053, 138836621, 102777895, 99169015, 65404115, 63107555, 61666737,
   59501409, 39242469, 37864533, 28030335, 27046095, 20555579, 19833803, 13080823,
   12621511, 9343445, 9015365, 5606067, 5409219, 1868689, 1803073, 1578885,
   1523445, 526295, 507815, 315777, 304689, 225555, 217635, 143535,
   138495, 105259, 101563, 75185, 72545, 47845, 46165, 45111,
   43527, 28707, 27699, 20505, 19785, 15037, 14509, 9569,
   9233, 6835, 6595, 4101, 3957, 1367, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1367 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a) &&
  decide (3844 ≤ d1) &&
  decide (2077921725 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3844) && decide (S - 3844 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2034) && decide (2465 ≤ iv.2)) &&
  (List.range 320).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3834) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1367,1,false)] 1369 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1367, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1369, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1367 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1367) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1371 : 1371 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1367 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1801 := p2_lt_1801_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2634 := p3_lt_2634_u2 hp2_1369 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1369 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1367 ≤ 1367 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1367) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1367 * 1369 * 1371 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1367 * 1369 * 1371 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1367 ^ 3 ≤ 1367 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1367 ^ 3 * 1369 * 1371 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1367 ^ 3 * 1369 * 1371 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1367 ^ 2 * 1369 * 1371 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1367 ^ 2))
        (le_trans hp2_1369 hp2_le_pow)) (le_trans hp3_1371 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1367 ^ 2 * 1369 * 1371 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1367))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1367 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1367 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3844 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2077921725 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3844 ≤ t → t ≤ (∑ d ∈ A0, d) - 3844 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3844 := of_decide_eq_true hcond.1
    have hhi : S0 - 3844 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1369 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1369
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3844 (lifted interval) vs Δ < 3844 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3844 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3844 + p2 * 3844 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1369; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2077921725 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3844 + p3 * 3844 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1371; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3844 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3844 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 320 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3834: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3834 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2034 := of_decide_eq_true hcond.1
        have hhi : 2465 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2034 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2465 := by clear * - hp2_1369 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1367,1,false)] 1369 2 (10^21) := boxC_u2.down

end Box1319x1367

namespace Box1319x1373

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1372 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1373 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1373 a1 * 1372 < 1373 ^ a1 * 1373 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1373) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1372 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1373 a1 * 1372)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1373 ^ a1 * 1373)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1373 * b2 * b3) := by ring

private lemma p2_lt_1796_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1796 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1796) (b3 := 1798) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1373 * 1796 * 1798 ≤
      2 * (1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155) <
      (2 * n) * ((1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155) := by
    calc s * ((1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155)
        = s * (1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1373 * 1796 * 1798) := hlt
      _ ≤ n * (2 * (1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1372 * (1796 - 1) * (1798 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2590_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1375 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2590 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1375) (b3 := 2590) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1373 * 1375 * 2590 ≤
      2 * (1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155) <
      (2 * n) * ((1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155) := by
    calc s * ((1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155)
        = s * (1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1373 * 1375 * 2590) := hlt
      _ ≤ n * (2 * (1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1372 * (1375 - 1) * (2590 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1375 ≤ p2) (hp3 : 1375 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1374 < p2 ^ a2 * 1375 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1375) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1374 < p3 ^ a3 * 1375 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1375) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1374 * 1374) <
      (p2 ^ a2 * p3 ^ a3) * (1375 * 1375) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1374 * 1374)
        = (sigmaPE_u2 p2 a2 * 1374) * (sigmaPE_u2 p3 a3 * 1374) := by ring
      _ < (p2 ^ a2 * 1375) * (p3 ^ a3 * 1375) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1375 * 1375) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1375 * 1375) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1374 * 1374) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1375 * 1375)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1374 * 1374)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1374 * 1374) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1373, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   697229995, 418337997, 298812855, 190153635, 139445999, 99604285, 63384545, 59762571,
   38030727, 27164805, 19920857, 12676909, 9054935, 5432961, 1810987, 1585815,
   1523445, 528605, 507815, 317163, 304689, 226545, 217635, 144165,
   138495, 105721, 101563, 75515, 72545, 48055, 46165, 45309,
   43527, 28833, 27699, 20595, 19785, 15103, 14509, 9611,
   9233, 6865, 6595, 4119, 3957, 1373, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1373, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   919646363405, 551787818043, 394134155745, 250812644565, 183929272681, 131378051915, 83604214855, 78826831149,
   50162528913, 35830377795, 26275610383, 16720842971, 11943459265, 7166075559, 2388691853, 2091689985,
   2009423955, 697229995, 669807985, 418337997, 401884791, 298812855, 287060565, 190153635,
   182674905, 139445999, 133961597, 99604285, 95686855, 63384545, 60891635, 59762571,
   57412113, 38030727, 36534981, 27164805, 26096415, 19920857, 19137371, 12676909,
   12178327, 9054935, 8698805, 5432961, 5219283, 1810987, 1739761, 1585815,
   1523445, 528605, 507815, 317163, 304689, 226545, 217635, 144165,
   138495, 105721, 101563, 75515, 72545, 48055, 46165, 45309,
   43527, 28833, 27699, 20595, 19785, 15103, 14509, 9611,
   9233, 6865, 6595, 4119, 3957, 1373, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1373 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   957296783135, 574378069881, 410270049915, 261080940855, 191459356627, 136756683305, 87026980285, 82054009983,
   52216188171, 37297277265, 27351336661, 17405396057, 12432425755, 7459455453, 2486485151, 2177323995,
   2091689985, 725774665, 697229995, 435464799, 418337997, 311046285, 298812855, 197938545,
   190153635, 145154933, 139445999, 103682095, 99604285, 65979515, 63384545, 62209257,
   59762571, 39587709, 38030727, 28276935, 27164805, 20736419, 19920857, 13195903,
   12676909, 9425645, 9054935, 5655387, 5432961, 1885129, 1810987, 1585815,
   1523445, 528605, 507815, 317163, 304689, 226545, 217635, 144165,
   138495, 105721, 101563, 75515, 72545, 48055, 46165, 45309,
   43527, 28833, 27699, 20595, 19785, 15103, 14509, 9611,
   9233, 6865, 6595, 4119, 3957, 1373, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1373 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a) &&
  decide (3850 ≤ d1) &&
  decide (2087028735 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3850) && decide (S - 3850 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2051) && decide (2471 ≤ iv.2)) &&
  (List.range 321).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3846) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1373,1,false)] 1375 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1373, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1375, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1373 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1373) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1377 : 1377 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1373 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1796 := p2_lt_1796_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2590 := p3_lt_2590_u2 hp2_1375 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1375 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1373 ≤ 1373 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1373) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1373 * 1375 * 1377 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1373 * 1375 * 1377 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1373 ^ 3 ≤ 1373 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1373 ^ 3 * 1375 * 1377 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1373 ^ 3 * 1375 * 1377 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1373 ^ 2 * 1375 * 1377 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1373 ^ 2))
        (le_trans hp2_1375 hp2_le_pow)) (le_trans hp3_1377 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1373 ^ 2 * 1375 * 1377 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1373))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1373 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1373 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3850 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2087028735 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3850 ≤ t → t ≤ (∑ d ∈ A0, d) - 3850 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3850 := of_decide_eq_true hcond.1
    have hhi : S0 - 3850 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1375 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1375
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3850 (lifted interval) vs Δ < 3850 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3850 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3850 + p2 * 3850 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1375; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2087028735 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3850 + p3 * 3850 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1377; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3850 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3850 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 321 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3846: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3846 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2051 := of_decide_eq_true hcond.1
        have hhi : 2471 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2051 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2471 := by clear * - hp2_1375 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1373,1,false)] 1375 2 (10^21) := boxC_u2.down

end Box1319x1373

namespace Box1319x1381

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1380 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1381 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1381 a1 * 1380 < 1381 ^ a1 * 1381 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1381) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1380 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1381 a1 * 1380)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1381 ^ a1 * 1381)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1381 * b2 * b3) := by ring

private lemma p2_lt_1789_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1789 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1789) (b3 := 1791) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1381 * 1789 * 1791 ≤
      2 * (1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155) <
      (2 * n) * ((1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155) := by
    calc s * ((1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155)
        = s * (1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1381 * 1789 * 1791) := hlt
      _ ≤ n * (2 * (1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1380 * (1789 - 1) * (1791 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2535_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1383 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2535 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1383) (b3 := 2535) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1381 * 1383 * 2535 ≤
      2 * (1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155) <
      (2 * n) * ((1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155) := by
    calc s * ((1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155)
        = s * (1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1381 * 1383 * 2535) := hlt
      _ ≤ n * (2 * (1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1380 * (1383 - 1) * (2535 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1383 ≤ p2) (hp3 : 1383 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1382 < p2 ^ a2 * 1383 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1383) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1382 < p3 ^ a3 * 1383 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1383) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1382 * 1382) <
      (p2 ^ a2 * p3 ^ a3) * (1383 * 1383) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1382 * 1382)
        = (sigmaPE_u2 p2 a2 * 1382) * (sigmaPE_u2 p3 a3 * 1382) := by ring
      _ < (p2 ^ a2 * 1383) * (p3 ^ a3 * 1383) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1383 * 1383) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1383 * 1383) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1382 * 1382) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1383 * 1383)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1382 * 1382)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1382 * 1382) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1381, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   701292515, 420775509, 300553935, 191261595, 140258503, 100184645, 63753865, 60110787,
   38252319, 27323085, 20036929, 12750773, 9107695, 5464617, 1821539, 1595055,
   1523445, 531685, 507815, 319011, 304689, 227865, 217635, 145005,
   138495, 106337, 101563, 75955, 72545, 48335, 46165, 45573,
   43527, 29001, 27699, 20715, 19785, 15191, 14509, 9667,
   9233, 6905, 6595, 4143, 3957, 1381, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1381, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   925004827285, 555002896371, 396430640265, 252274043805, 185000965457, 132143546755, 84091347935, 79286128053,
   50454808761, 36039149115, 26428709351, 16818269587, 12013049705, 7207829823, 2402609941, 2103877545,
   2009423955, 701292515, 669807985, 420775509, 401884791, 300553935, 287060565, 191261595,
   182674905, 140258503, 133961597, 100184645, 95686855, 63753865, 60891635, 60110787,
   57412113, 38252319, 36534981, 27323085, 26096415, 20036929, 19137371, 12750773,
   12178327, 9107695, 8698805, 5464617, 5219283, 1821539, 1739761, 1595055,
   1523445, 531685, 507815, 319011, 304689, 227865, 217635, 145005,
   138495, 106337, 101563, 75955, 72545, 48335, 46165, 45573,
   43527, 29001, 27699, 20715, 19785, 15191, 14509, 9667,
   9233, 6905, 6595, 4143, 3957, 1381, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1381 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   968484963215, 581090977929, 415064984235, 264132262695, 193696992643, 138354994745, 88044087565, 83012996847,
   52826452539, 37733180385, 27670998949, 17608817513, 12577726795, 7546636077, 2515545359, 2202770955,
   2103877545, 734256985, 701292515, 440554191, 420775509, 314681565, 300553935, 200251905,
   191261595, 146851397, 140258503, 104893855, 100184645, 66750635, 63753865, 62936313,
   60110787, 40050381, 38252319, 28607415, 27323085, 20978771, 20036929, 13350127,
   12750773, 9535805, 9107695, 5721483, 5464617, 1907161, 1821539, 1595055,
   1523445, 531685, 507815, 319011, 304689, 227865, 217635, 145005,
   138495, 106337, 101563, 75955, 72545, 48335, 46165, 45573,
   43527, 29001, 27699, 20715, 19785, 15191, 14509, 9667,
   9233, 6905, 6595, 4143, 3957, 1381, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1381 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a) &&
  decide (3858 ≤ d1) &&
  decide (2099171415 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3858) && decide (S - 3858 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2058) && decide (2463 ≤ iv.2)) &&
  (List.range 321).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3846) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1381,1,false)] 1383 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1381, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1383, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1381 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1381) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1385 : 1385 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1789 := p2_lt_1789_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2535 := p3_lt_2535_u2 hp2_1383 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1383 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1381 ≤ 1381 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1381) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1381 * 1383 * 1385 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1381 * 1383 * 1385 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1381 ^ 3 ≤ 1381 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1381 ^ 3 * 1383 * 1385 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1381 ^ 3 * 1383 * 1385 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1381 ^ 2 * 1383 * 1385 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1381 ^ 2))
        (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1381 ^ 2 * 1383 * 1385 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1381))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1381 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1381 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3858 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2099171415 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3858 ≤ t → t ≤ (∑ d ∈ A0, d) - 3858 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3858 := of_decide_eq_true hcond.1
    have hhi : S0 - 3858 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1383 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1383
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3858 (lifted interval) vs Δ < 3858 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3858 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3858 + p2 * 3858 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1383; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2099171415 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3858 + p3 * 3858 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1385; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3858 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3858 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 321 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3846: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3846 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2058 := of_decide_eq_true hcond.1
        have hhi : 2463 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2058 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2463 := by clear * - hp2_1383 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1381,1,false)] 1383 2 (10^21) := boxC_u2.down

end Box1319x1381

namespace Box1319x1399

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1398 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1399 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1399 a1 * 1398 < 1399 ^ a1 * 1399 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1399) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1398 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1399 a1 * 1398)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1399 ^ a1 * 1399)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1399 * b2 * b3) := by ring

private lemma p2_lt_1774_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1774 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1774) (b3 := 1776) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1399 * 1774 * 1776 ≤
      2 * (1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155) <
      (2 * n) * ((1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155) := by
    calc s * ((1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155)
        = s * (1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1399 * 1774 * 1776) := hlt
      _ ≤ n * (2 * (1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1398 * (1774 - 1) * (1776 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2421_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1401 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2421 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1401) (b3 := 2421) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1399 * 1401 * 2421 ≤
      2 * (1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155) <
      (2 * n) * ((1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155) := by
    calc s * ((1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155)
        = s * (1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1399 * 1401 * 2421) := hlt
      _ ≤ n * (2 * (1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1398 * (1401 - 1) * (2421 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1401 ≤ p2) (hp3 : 1401 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1400 < p2 ^ a2 * 1401 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1401) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1400 < p3 ^ a3 * 1401 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1401) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1400 * 1400) <
      (p2 ^ a2 * p3 ^ a3) * (1401 * 1401) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1400 * 1400)
        = (sigmaPE_u2 p2 a2 * 1400) * (sigmaPE_u2 p3 a3 * 1400) := by ring
      _ < (p2 ^ a2 * 1401) * (p3 ^ a3 * 1401) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1401 * 1401) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1401 * 1401) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1400 * 1400) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1401 * 1401)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1400 * 1400)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1400 * 1400) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1399, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   710433185, 426259911, 304471365, 193754505, 142086637, 101490455, 64584835, 60894273,
   38750901, 27679215, 20298091, 12916967, 9226405, 5535843, 1845281, 1615845,
   1523445, 538615, 507815, 323169, 304689, 230835, 217635, 146895,
   138495, 107723, 101563, 76945, 72545, 48965, 46167, 46165,
   43527, 29379, 27699, 20985, 19785, 15389, 14509, 9793,
   9233, 6995, 6595, 4197, 3957, 1399, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1399, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   937061371015, 562236822609, 401597730435, 255562192095, 187412274203, 133865910145, 85187397365, 80319546087,
   51112438419, 36508884585, 26773182029, 17037479473, 12169628195, 7301776917, 2433925639, 2131299555,
   2009423955, 710433185, 669807985, 426259911, 401884791, 304471365, 287060565, 193754505,
   182674905, 142086637, 133961597, 101490455, 95686855, 64584835, 60894273, 60891635,
   57412113, 38750901, 36534981, 27679215, 26096415, 20298091, 19137371, 12916967,
   12178327, 9226405, 8698805, 5535843, 5219283, 1845281, 1739761, 1615845,
   1523445, 538615, 507815, 323169, 304689, 230835, 217635, 146895,
   138495, 107723, 101563, 76945, 72545, 48965, 46167, 46165,
   43527, 29379, 27699, 20985, 19785, 15389, 14509, 9793,
   9233, 6995, 6595, 4197, 3957, 1399, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1399 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   993896025815, 596337615489, 425955439635, 271062552495, 198779205163, 141985146545, 90354184165, 85191087927,
   54212510499, 38723221785, 28397029309, 18070836833, 12907740595, 7744644357, 2581548119, 2260567155,
   2131299555, 753522385, 710433185, 452113431, 426259911, 322938165, 304471365, 205506105,
   193754505, 150704477, 142086637, 107646055, 101490455, 68502035, 64587633, 64584835,
   60894273, 41101221, 38750901, 29358015, 27679215, 21529211, 20298091, 13700407,
   12916967, 9786005, 9226405, 5871603, 5535843, 1957201, 1845281, 1615845,
   1523445, 538615, 507815, 323169, 304689, 230835, 217635, 146895,
   138495, 107723, 101563, 76945, 72545, 48965, 46167, 46165,
   43527, 29379, 27699, 20985, 19785, 15389, 14509, 9793,
   9233, 6995, 6595, 4197, 3957, 1399, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1399 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a) &&
  decide (3876 ≤ d1) &&
  decide (2126492445 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3876) && decide (S - 3876 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2097) && decide (2469 ≤ iv.2)) &&
  (List.range 323).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3870) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1399,1,false)] 1401 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1399, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1401, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1399 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1399) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1403 : 1403 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1774 := p2_lt_1774_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2421 := p3_lt_2421_u2 hp2_1401 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1401 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1399 ≤ 1399 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1399) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1399 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1399 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1399 ^ 3 ≤ 1399 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1399 ^ 3 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1399 ^ 3 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1399 ^ 2 * 1401 * 1403 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1399 ^ 2))
        (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1399 ^ 2 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1399))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1399 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1399 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3876 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2126492445 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3876 ≤ t → t ≤ (∑ d ∈ A0, d) - 3876 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3876 := of_decide_eq_true hcond.1
    have hhi : S0 - 3876 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1401 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1401
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3876 (lifted interval) vs Δ < 3876 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3876 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3876 + p2 * 3876 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1401; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2126492445 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3876 + p3 * 3876 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1403; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3876 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3876 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 323 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3870: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3870 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2097 := of_decide_eq_true hcond.1
        have hhi : 2469 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2097 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2469 := by clear * - hp2_1401 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1399,1,false)] 1401 2 (10^21) := boxC_u2.down

end Box1319x1399

namespace Box1319x1409

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1408 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1409 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1409 a1 * 1408 < 1409 ^ a1 * 1409 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1409) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1408 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1409 a1 * 1408)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1409 ^ a1 * 1409)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1409 * b2 * b3) := by ring

private lemma p2_lt_1766_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1766 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1766) (b3 := 1768) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1409 * 1766 * 1768 ≤
      2 * (1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155) <
      (2 * n) * ((1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155) := by
    calc s * ((1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155)
        = s * (1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1409 * 1766 * 1768) := hlt
      _ ≤ n * (2 * (1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1408 * (1766 - 1) * (1768 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2363_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1411 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2363 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1411) (b3 := 2363) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1409 * 1411 * 2363 ≤
      2 * (1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155) <
      (2 * n) * ((1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155) := by
    calc s * ((1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155)
        = s * (1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1409 * 1411 * 2363) := hlt
      _ ≤ n * (2 * (1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1408 * (1411 - 1) * (2363 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1411 ≤ p2) (hp3 : 1411 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1410 < p2 ^ a2 * 1411 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1411) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1410 < p3 ^ a3 * 1411 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1411) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1410 * 1410) <
      (p2 ^ a2 * p3 ^ a3) * (1411 * 1411) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1410 * 1410)
        = (sigmaPE_u2 p2 a2 * 1410) * (sigmaPE_u2 p3 a3 * 1410) := by ring
      _ < (p2 ^ a2 * 1411) * (p3 ^ a3 * 1411) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1411 * 1411) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1411 * 1411) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1410 * 1410) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1411 * 1411)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1410 * 1410)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1410 * 1410) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1409, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   715511335, 429306801, 306647715, 195139455, 143102267, 102215905, 65046485, 61329543,
   39027891, 27877065, 20443181, 13009297, 9292355, 5575413, 1858471, 1627395,
   1523445, 542465, 507815, 325479, 304689, 232485, 217635, 147945,
   138495, 108493, 101563, 77495, 72545, 49315, 46497, 46165,
   43527, 29589, 27699, 21135, 19785, 15499, 14509, 9863,
   9233, 7045, 6595, 4227, 3957, 1409, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1409, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   943759450865, 566255670519, 404468336085, 257388941145, 188751890173, 134822778695, 85796313715, 80893667217,
   51477788229, 36769848735, 26964555739, 17159262743, 12256616245, 7353969747, 2451323249, 2146534005,
   2009423955, 715511335, 669807985, 429306801, 401884791, 306647715, 287060565, 195139455,
   182674905, 143102267, 133961597, 102215905, 95686855, 65046485, 61329543, 60891635,
   57412113, 39027891, 36534981, 27877065, 26096415, 20443181, 19137371, 13009297,
   12178327, 9292355, 8698805, 5575413, 5219283, 1858471, 1739761, 1627395,
   1523445, 542465, 507815, 325479, 304689, 232485, 217635, 147945,
   138495, 108493, 101563, 77495, 72545, 49315, 46497, 46165,
   43527, 29589, 27699, 21135, 19785, 15499, 14509, 9863,
   9233, 7045, 6595, 4227, 3957, 1409, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1409 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1008155471015, 604893282609, 432066630435, 274951492095, 201631094203, 144022210145, 91650497365, 86413326087,
   54990298419, 39278784585, 28804442029, 18330099473, 13092928195, 7855756917, 2618585639, 2292999555,
   2146534005, 764333185, 715511335, 458599911, 429306801, 327571365, 306647715, 208454505,
   195139455, 152866637, 143102267, 109190455, 102215905, 69484835, 65514273, 65046485,
   61329543, 41690901, 39027891, 29779215, 27877065, 21838091, 20443181, 13896967,
   13009297, 9926405, 9292355, 5955843, 5575413, 1985281, 1858471, 1627395,
   1523445, 542465, 507815, 325479, 304689, 232485, 217635, 147945,
   138495, 108493, 101563, 77495, 72545, 49315, 46497, 46165,
   43527, 29589, 27699, 21135, 19785, 15499, 14509, 9863,
   9233, 7045, 6595, 4227, 3957, 1409, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1409 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a) &&
  decide (3886 ≤ d1) &&
  decide (2141670795 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3886) && decide (S - 3886 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2117) && decide (2471 ≤ iv.2)) &&
  (List.range 324).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3882) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1409,1,false)] 1411 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1409, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1411, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1409 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1409) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1413 : 1413 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1766 := p2_lt_1766_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2363 := p3_lt_2363_u2 hp2_1411 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1411 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1409 ≤ 1409 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1409) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1409 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1409 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1409 ^ 3 ≤ 1409 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1409 ^ 3 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1409 ^ 3 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1409 ^ 2 * 1411 * 1413 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1409 ^ 2))
        (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1409 ^ 2 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1409))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1409 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1409 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3886 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2141670795 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3886 ≤ t → t ≤ (∑ d ∈ A0, d) - 3886 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3886 := of_decide_eq_true hcond.1
    have hhi : S0 - 3886 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1411 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1411
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3886 (lifted interval) vs Δ < 3886 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3886 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3886 + p2 * 3886 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1411; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2141670795 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3886 + p3 * 3886 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1413; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3886 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3886 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 324 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3882: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3882 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2117 := of_decide_eq_true hcond.1
        have hhi : 2471 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2117 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2471 := by clear * - hp2_1411 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1409,1,false)] 1411 2 (10^21) := boxC_u2.down

end Box1319x1409

namespace Box1319x1423

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1422 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1423 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1423 a1 * 1422 < 1423 ^ a1 * 1423 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1423) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1422 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1423 a1 * 1422)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1423 ^ a1 * 1423)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1423 * b2 * b3) := by ring

private lemma p2_lt_1755_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1755 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1755) (b3 := 1757) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1423 * 1755 * 1757 ≤
      2 * (1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155) <
      (2 * n) * ((1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155) := by
    calc s * ((1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155)
        = s * (1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1423 * 1755 * 1757) := hlt
      _ ≤ n * (2 * (1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1422 * (1755 - 1) * (1757 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2287_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1425 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2287 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1425) (b3 := 2287) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1423 * 1425 * 2287 ≤
      2 * (1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155) <
      (2 * n) * ((1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155) := by
    calc s * ((1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155)
        = s * (1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1423 * 1425 * 2287) := hlt
      _ ≤ n * (2 * (1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1422 * (1425 - 1) * (2287 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1425 ≤ p2) (hp3 : 1425 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1424 < p2 ^ a2 * 1425 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1425) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1424 < p3 ^ a3 * 1425 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1425) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1424 * 1424) <
      (p2 ^ a2 * p3 ^ a3) * (1425 * 1425) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1424 * 1424)
        = (sigmaPE_u2 p2 a2 * 1424) * (sigmaPE_u2 p3 a3 * 1424) := by ring
      _ < (p2 ^ a2 * 1425) * (p3 ^ a3 * 1425) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1425 * 1425) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1425 * 1425) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1424 * 1424) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1425 * 1425)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1424 * 1424)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1424 * 1424) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1423, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   722620745, 433572447, 309694605, 197078385, 144524149, 103231535, 65692795, 61938921,
   39415677, 28154055, 20646307, 13138559, 9384685, 5630811, 1876937, 1643565,
   1523445, 547855, 507815, 328713, 304689, 234795, 217635, 149415,
   138495, 109571, 101563, 78265, 72545, 49805, 46959, 46165,
   43527, 29883, 27699, 21345, 19785, 15653, 14509, 9961,
   9233, 7115, 6595, 4269, 3957, 1423, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1423, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   953136762655, 571882057593, 408487183995, 259946389815, 190627352531, 136162394665, 86648796605, 81697436799,
   51989277963, 37135198545, 27232478933, 17329759321, 12378399515, 7427039709, 2475679903, 2167862235,
   2009423955, 722620745, 669807985, 433572447, 401884791, 309694605, 287060565, 197078385,
   182674905, 144524149, 133961597, 103231535, 95686855, 65692795, 61938921, 60891635,
   57412113, 39415677, 36534981, 28154055, 26096415, 20646307, 19137371, 13138559,
   12178327, 9384685, 8698805, 5630811, 5219283, 1876937, 1739761, 1643565,
   1523445, 547855, 507815, 328713, 304689, 234795, 217635, 149415,
   138495, 109571, 101563, 78265, 72545, 49805, 46959, 46165,
   43527, 29883, 27699, 21345, 19785, 15653, 14509, 9961,
   9233, 7115, 6595, 4269, 3957, 1423, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1423 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1028289320135, 616973592081, 440695422915, 280442541855, 205657864027, 146898474305, 93480847285, 88139084583,
   56088508371, 40063220265, 29379694861, 18696169457, 13354406755, 8012644053, 2670881351, 2338792995,
   2167862235, 779597665, 722620745, 467758599, 433572447, 334113285, 309694605, 212617545,
   197078385, 155919533, 144524149, 111371095, 103231535, 70872515, 66822657, 65692795,
   61938921, 42523509, 39415677, 30373935, 28154055, 22274219, 20646307, 14174503,
   13138559, 10124645, 9384685, 6074787, 5630811, 2024929, 1876937, 1643565,
   1523445, 547855, 507815, 328713, 304689, 234795, 217635, 149415,
   138495, 109571, 101563, 78265, 72545, 49805, 46959, 46165,
   43527, 29883, 27699, 21345, 19785, 15653, 14509, 9961,
   9233, 7115, 6595, 4269, 3957, 1423, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1423 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a) &&
  decide (3900 ≤ d1) &&
  decide (2162920485 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3900) && decide (S - 3900 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2140) && decide (2469 ≤ iv.2)) &&
  (List.range 325).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3894) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1423,1,false)] 1425 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1423, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1425, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1423 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1423) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1427 : 1427 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1755 := p2_lt_1755_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2287 := p3_lt_2287_u2 hp2_1425 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1425 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1423 ≤ 1423 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1423) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1423 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1423 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1423 ^ 3 ≤ 1423 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1423 ^ 3 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1423 ^ 3 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1423 ^ 2 * 1425 * 1427 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1423 ^ 2))
        (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1423 ^ 2 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1423))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1423 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1423 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3900 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2162920485 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3900 ≤ t → t ≤ (∑ d ∈ A0, d) - 3900 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3900 := of_decide_eq_true hcond.1
    have hhi : S0 - 3900 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1425 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1425
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3900 (lifted interval) vs Δ < 3900 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3900 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3900 + p2 * 3900 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1425; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2162920485 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3900 + p3 * 3900 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1427; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3900 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3900 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 325 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3894: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3894 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2140 := of_decide_eq_true hcond.1
        have hhi : 2469 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2140 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2469 := by clear * - hp2_1425 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1423,1,false)] 1425 2 (10^21) := boxC_u2.down

end Box1319x1423

namespace Box1319x1427

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1426 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1427 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1427 a1 * 1426 < 1427 ^ a1 * 1427 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1427) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1426 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1427 a1 * 1426)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1427 ^ a1 * 1427)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1427 * b2 * b3) := by ring

private lemma p2_lt_1752_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1752 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1752) (b3 := 1754) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1427 * 1752 * 1754 ≤
      2 * (1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155) <
      (2 * n) * ((1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155) := by
    calc s * ((1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155)
        = s * (1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1427 * 1752 * 1754) := hlt
      _ ≤ n * (2 * (1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1426 * (1752 - 1) * (1754 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2267_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1429 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2267 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1429) (b3 := 2267) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1427 * 1429 * 2267 ≤
      2 * (1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155) <
      (2 * n) * ((1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155) := by
    calc s * ((1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155)
        = s * (1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1427 * 1429 * 2267) := hlt
      _ ≤ n * (2 * (1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1426 * (1429 - 1) * (2267 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1429 ≤ p2) (hp3 : 1429 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1428 < p2 ^ a2 * 1429 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1429) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1428 < p3 ^ a3 * 1429 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1429) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1428 * 1428) <
      (p2 ^ a2 * p3 ^ a3) * (1429 * 1429) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1428 * 1428)
        = (sigmaPE_u2 p2 a2 * 1428) * (sigmaPE_u2 p3 a3 * 1428) := by ring
      _ < (p2 ^ a2 * 1429) * (p3 ^ a3 * 1429) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1429 * 1429) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1429 * 1429) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1428 * 1428) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1429 * 1429)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1428 * 1428)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1428 * 1428) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1427, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   724652005, 434791203, 310565145, 197632365, 144930401, 103521715, 65877455, 62113029,
   39526473, 28233195, 20704343, 13175491, 9411065, 5646639, 1882213, 1648185,
   1523445, 549395, 507815, 329637, 304689, 235455, 217635, 149835,
   138495, 109879, 101563, 78485, 72545, 49945, 47091, 46165,
   43527, 29967, 27699, 21405, 19785, 15697, 14509, 9989,
   9233, 7135, 6595, 4281, 3957, 1427, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1427, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   955815994595, 573489596757, 409635426255, 260677089435, 191163198919, 136545142085, 86892363145, 81927085251,
   52135417887, 37239584205, 27309028417, 17378472629, 12413194735, 7447916841, 2482638947, 2173956015,
   2009423955, 724652005, 669807985, 434791203, 401884791, 310565145, 287060565, 197632365,
   182674905, 144930401, 133961597, 103521715, 95686855, 65877455, 62113029, 60891635,
   57412113, 39526473, 36534981, 28233195, 26096415, 20704343, 19137371, 13175491,
   12178327, 9411065, 8698805, 5646639, 5219283, 1882213, 1739761, 1648185,
   1523445, 549395, 507815, 329637, 304689, 235455, 217635, 149835,
   138495, 109879, 101563, 78485, 72545, 49945, 47091, 46165,
   43527, 29967, 27699, 21405, 19785, 15697, 14509, 9989,
   9233, 7135, 6595, 4281, 3957, 1427, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1427 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1034078411135, 620447046681, 443176461915, 282021384855, 206815682227, 147725487305, 94007128285, 88635292383,
   56404276971, 40288769265, 29545097461, 18801425657, 13429589755, 8057753853, 2685917951, 2351959995,
   2173956015, 783986665, 724652005, 470391999, 434791203, 335994285, 310565145, 213814545,
   197632365, 156797333, 144930401, 111998095, 103521715, 71271515, 67198857, 65877455,
   62113029, 42762909, 39526473, 30544935, 28233195, 22399619, 20704343, 14254303,
   13175491, 10181645, 9411065, 6108987, 5646639, 2036329, 1882213, 1648185,
   1523445, 549395, 507815, 329637, 304689, 235455, 217635, 149835,
   138495, 109879, 101563, 78485, 72545, 49945, 47091, 46165,
   43527, 29967, 27699, 21405, 19785, 15697, 14509, 9989,
   9233, 7135, 6595, 4281, 3957, 1427, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1427 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a) &&
  decide (3904 ≤ d1) &&
  decide (2168991825 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3904) && decide (S - 3904 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2143) && decide (2465 ≤ iv.2)) &&
  (List.range 325).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3894) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1427,1,false)] 1429 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1427, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1429, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1427 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1427) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1431 : 1431 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1752 := p2_lt_1752_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2267 := p3_lt_2267_u2 hp2_1429 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1429 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1427 ≤ 1427 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1427) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1427 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1427 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1427 ^ 3 ≤ 1427 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1427 ^ 3 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1427 ^ 3 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1427 ^ 2 * 1429 * 1431 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1427 ^ 2))
        (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1427 ^ 2 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1427))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1427 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1427 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3904 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2168991825 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3904 ≤ t → t ≤ (∑ d ∈ A0, d) - 3904 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3904 := of_decide_eq_true hcond.1
    have hhi : S0 - 3904 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1429 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1429
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3904 (lifted interval) vs Δ < 3904 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3904 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3904 + p2 * 3904 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1429; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2168991825 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3904 + p3 * 3904 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1431; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3904 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3904 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 325 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3894: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3894 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2143 := of_decide_eq_true hcond.1
        have hhi : 2465 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2143 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2465 := by clear * - hp2_1429 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1427,1,false)] 1429 2 (10^21) := boxC_u2.down

end Box1319x1427

namespace Box1319x1429

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1428 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1429 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1429 a1 * 1428 < 1429 ^ a1 * 1429 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1429) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1428 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1429 a1 * 1428)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1429 ^ a1 * 1429)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1429 * b2 * b3) := by ring

private lemma p2_lt_1751_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1751 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1751) (b3 := 1753) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1429 * 1751 * 1753 ≤
      2 * (1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155) <
      (2 * n) * ((1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155) := by
    calc s * ((1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155)
        = s * (1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1429 * 1751 * 1753) := hlt
      _ ≤ n * (2 * (1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1428 * (1751 - 1) * (1753 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2257_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1431 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2257 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1431) (b3 := 2257) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1429 * 1431 * 2257 ≤
      2 * (1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155) <
      (2 * n) * ((1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155) := by
    calc s * ((1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155)
        = s * (1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1429 * 1431 * 2257) := hlt
      _ ≤ n * (2 * (1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1428 * (1431 - 1) * (2257 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1431 ≤ p2) (hp3 : 1431 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1430 < p2 ^ a2 * 1431 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1431) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1430 < p3 ^ a3 * 1431 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1431) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1430 * 1430) <
      (p2 ^ a2 * p3 ^ a3) * (1431 * 1431) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1430 * 1430)
        = (sigmaPE_u2 p2 a2 * 1430) * (sigmaPE_u2 p3 a3 * 1430) := by ring
      _ < (p2 ^ a2 * 1431) * (p3 ^ a3 * 1431) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1431 * 1431) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1431 * 1431) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1430 * 1430) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1431 * 1431)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1430 * 1430)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1430 * 1430) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1429, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   725667635, 435400581, 311000415, 197909355, 145133527, 103666805, 65969785, 62200083,
   39581871, 28272765, 20733361, 13193957, 9424255, 5654553, 1884851, 1650495,
   1523445, 550165, 507815, 330099, 304689, 235785, 217635, 150045,
   138495, 110033, 101563, 78595, 72545, 50015, 47157, 46165,
   43527, 30009, 27699, 21435, 19785, 15719, 14509, 10003,
   9233, 7145, 6595, 4287, 3957, 1429, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1429, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   957155610565, 574293366339, 410209547385, 261042439245, 191431122113, 136736515795, 87014146415, 82041909477,
   52208487849, 37291777035, 27347303159, 17402829283, 12430592345, 7458355407, 2486118469, 2177002905,
   2009423955, 725667635, 669807985, 435400581, 401884791, 311000415, 287060565, 197909355,
   182674905, 145133527, 133961597, 103666805, 95686855, 65969785, 62200083, 60891635,
   57412113, 39581871, 36534981, 28272765, 26096415, 20733361, 19137371, 13193957,
   12178327, 9424255, 8698805, 5654553, 5219283, 1884851, 1739761, 1650495,
   1523445, 550165, 507815, 330099, 304689, 235785, 217635, 150045,
   138495, 110033, 101563, 78595, 72545, 50015, 47157, 46165,
   43527, 30009, 27699, 21435, 19785, 15719, 14509, 10003,
   9233, 7145, 6595, 4287, 3957, 1429, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1429 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1036979050415, 622187430249, 444419593035, 282812468295, 207395810083, 148139864345, 94270822765, 88883918607,
   56562493659, 40401781185, 29627972869, 18854164553, 13467260395, 8080356237, 2693452079, 2358557355,
   2177002905, 786185785, 725667635, 471711471, 435400581, 336936765, 311000415, 214414305,
   197909355, 157237157, 145133527, 112312255, 103666805, 71471435, 67387353, 65969785,
   62200083, 42882861, 39581871, 30630615, 28272765, 22462451, 20733361, 14294287,
   13193957, 10210205, 9424255, 6126123, 5654553, 2042041, 1884851, 1650495,
   1523445, 550165, 507815, 330099, 304689, 235785, 217635, 150045,
   138495, 110033, 101563, 78595, 72545, 50015, 47157, 46165,
   43527, 30009, 27699, 21435, 19785, 15719, 14509, 10003,
   9233, 7145, 6595, 4287, 3957, 1429, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1429 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a) &&
  decide (3906 ≤ d1) &&
  decide (2172027495 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3906) && decide (S - 3906 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2144) && decide (2463 ≤ iv.2)) &&
  (List.range 325).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3894) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1429,1,false)] 1431 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1429, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1431, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1429 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1429) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1433 : 1433 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1751 := p2_lt_1751_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2257 := p3_lt_2257_u2 hp2_1431 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1431 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1429 ≤ 1429 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1429) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1429 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1429 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1429 ^ 3 ≤ 1429 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1429 ^ 3 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1429 ^ 3 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1429 ^ 2 * 1431 * 1433 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1429 ^ 2))
        (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1429 ^ 2 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1429))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1429 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1429 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3906 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2172027495 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3906 ≤ t → t ≤ (∑ d ∈ A0, d) - 3906 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3906 := of_decide_eq_true hcond.1
    have hhi : S0 - 3906 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1431 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1431
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3906 (lifted interval) vs Δ < 3906 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3906 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3906 + p2 * 3906 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1431; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2172027495 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3906 + p3 * 3906 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1433; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3906 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3906 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 325 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3894: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3894 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2144 := of_decide_eq_true hcond.1
        have hhi : 2463 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2144 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2463 := by clear * - hp2_1431 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1429,1,false)] 1431 2 (10^21) := boxC_u2.down

end Box1319x1429

namespace Box1319x1433

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1432 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1433 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1433 a1 * 1432 < 1433 ^ a1 * 1433 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1433) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1432 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1433 a1 * 1432)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1433 ^ a1 * 1433)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1433 * b2 * b3) := by ring

private lemma p2_lt_1748_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1748 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1748) (b3 := 1750) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1433 * 1748 * 1750 ≤
      2 * (1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155) <
      (2 * n) * ((1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155) := by
    calc s * ((1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155)
        = s * (1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1433 * 1748 * 1750) := hlt
      _ ≤ n * (2 * (1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1432 * (1748 - 1) * (1750 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2237_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1435 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2237 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1435) (b3 := 2237) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1433 * 1435 * 2237 ≤
      2 * (1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155) <
      (2 * n) * ((1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155) := by
    calc s * ((1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155)
        = s * (1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1433 * 1435 * 2237) := hlt
      _ ≤ n * (2 * (1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1432 * (1435 - 1) * (2237 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1435 ≤ p2) (hp3 : 1435 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1434 < p2 ^ a2 * 1435 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1435) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1434 < p3 ^ a3 * 1435 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1435) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1434 * 1434) <
      (p2 ^ a2 * p3 ^ a3) * (1435 * 1435) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1434 * 1434)
        = (sigmaPE_u2 p2 a2 * 1434) * (sigmaPE_u2 p3 a3 * 1434) := by ring
      _ < (p2 ^ a2 * 1435) * (p3 ^ a3 * 1435) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1435 * 1435) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1435 * 1435) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1434 * 1434) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1435 * 1435)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1434 * 1434)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1434 * 1434) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1433, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   727698895, 436619337, 311870955, 198463335, 145539779, 103956985, 66154445, 62374191,
   39692667, 28351905, 20791397, 13230889, 9450635, 5670381, 1890127, 1655115,
   1523445, 551705, 507815, 331023, 304689, 236445, 217635, 150465,
   138495, 110341, 101563, 78815, 72545, 50155, 47289, 46165,
   43527, 30093, 27699, 21495, 19785, 15763, 14509, 10031,
   9233, 7165, 6595, 4299, 3957, 1433, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1433, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   959834842505, 575900905503, 411357789645, 261773138865, 191966968501, 137119263215, 87257712955, 82271557929,
   52354627773, 37396162695, 27423852643, 17451542591, 12465387565, 7479232539, 2493077513, 2183096685,
   2009423955, 727698895, 669807985, 436619337, 401884791, 311870955, 287060565, 198463335,
   182674905, 145539779, 133961597, 103956985, 95686855, 66154445, 62374191, 60891635,
   57412113, 39692667, 36534981, 28351905, 26096415, 20791397, 19137371, 13230889,
   12178327, 9450635, 8698805, 5670381, 5219283, 1890127, 1739761, 1655115,
   1523445, 551705, 507815, 331023, 304689, 236445, 217635, 150465,
   138495, 110341, 101563, 78815, 72545, 50155, 47289, 46165,
   43527, 30093, 27699, 21495, 19785, 15763, 14509, 10031,
   9233, 7165, 6595, 4299, 3957, 1433, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1433 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1042792516535, 625675509921, 446911078515, 284397959055, 208558503307, 148970359505, 94799319685, 89382215703,
   56879591811, 40628279865, 29794071901, 18959863937, 13542759955, 8125655973, 2708551991, 2371779795,
   2183096685, 790593265, 727698895, 474355959, 436619337, 338825685, 311870955, 215616345,
   198463335, 158118653, 145539779, 112941895, 103956985, 71872115, 67765137, 66154445,
   62374191, 43123269, 39692667, 30802335, 28351905, 22588379, 20791397, 14374423,
   13230889, 10267445, 9450635, 6160467, 5670381, 2053489, 1890127, 1655115,
   1523445, 551705, 507815, 331023, 304689, 236445, 217635, 150465,
   138495, 110341, 101563, 78815, 72545, 50155, 47289, 46165,
   43527, 30093, 27699, 21495, 19785, 15763, 14509, 10031,
   9233, 7165, 6595, 4299, 3957, 1433, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1433 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a) &&
  decide (3910 ≤ d1) &&
  decide (2178098835 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3910) && decide (S - 3910 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2159) && decide (2471 ≤ iv.2)) &&
  (List.range 326).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3906) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1433,1,false)] 1435 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1433, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1435, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1433 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1433) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1437 : 1437 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1748 := p2_lt_1748_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2237 := p3_lt_2237_u2 hp2_1435 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1435 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1433 ≤ 1433 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1433) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1433 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1433 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1433 ^ 3 ≤ 1433 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1433 ^ 3 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1433 ^ 3 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1433 ^ 2 * 1435 * 1437 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1433 ^ 2))
        (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1433 ^ 2 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1433))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1433 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1433 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3910 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2178098835 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3910 ≤ t → t ≤ (∑ d ∈ A0, d) - 3910 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3910 := of_decide_eq_true hcond.1
    have hhi : S0 - 3910 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1435 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1435
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3910 (lifted interval) vs Δ < 3910 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3910 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3910 + p2 * 3910 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1435; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2178098835 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3910 + p3 * 3910 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1437; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3910 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3910 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 326 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3906: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3906 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2159 := of_decide_eq_true hcond.1
        have hhi : 2471 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2159 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2471 := by clear * - hp2_1435 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1433,1,false)] 1435 2 (10^21) := boxC_u2.down

end Box1319x1433

namespace Box1319x1439

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1438 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1439 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1439 a1 * 1438 < 1439 ^ a1 * 1439 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1439) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1438 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1439 a1 * 1438)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1439 ^ a1 * 1439)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1439 * b2 * b3) := by ring

private lemma p2_lt_1743_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1743 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1743) (b3 := 1745) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1439 * 1743 * 1745 ≤
      2 * (1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155) <
      (2 * n) * ((1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155) := by
    calc s * ((1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155)
        = s * (1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1439 * 1743 * 1745) := hlt
      _ ≤ n * (2 * (1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1438 * (1743 - 1) * (1745 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2209_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1441 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2209 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1441) (b3 := 2209) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1439 * 1441 * 2209 ≤
      2 * (1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155) <
      (2 * n) * ((1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155) := by
    calc s * ((1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155)
        = s * (1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1439 * 1441 * 2209) := hlt
      _ ≤ n * (2 * (1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1438 * (1441 - 1) * (2209 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1441 ≤ p2) (hp3 : 1441 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1440 < p2 ^ a2 * 1441 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1441) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1440 < p3 ^ a3 * 1441 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1441) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1440 * 1440) <
      (p2 ^ a2 * p3 ^ a3) * (1441 * 1441) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1440 * 1440)
        = (sigmaPE_u2 p2 a2 * 1440) * (sigmaPE_u2 p3 a3 * 1440) := by ring
      _ < (p2 ^ a2 * 1441) * (p3 ^ a3 * 1441) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1441 * 1441) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1441 * 1441) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1440 * 1440) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1441 * 1441)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1440 * 1440)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1440 * 1440) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1439, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   730745785, 438447471, 313176765, 199294305, 146149157, 104392255, 66431435, 62635353,
   39858861, 28470615, 20878451, 13286287, 9490205, 5694123, 1898041, 1662045,
   1523445, 554015, 507815, 332409, 304689, 237435, 217635, 151095,
   138495, 110803, 101563, 79145, 72545, 50365, 47487, 46165,
   43527, 30219, 27699, 21585, 19785, 15829, 14509, 10073,
   9233, 7195, 6595, 4317, 3957, 1439, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1439, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   963853690415, 578312214249, 413080153035, 262869188295, 192770738083, 137693384345, 87623062765, 82616030607,
   52573837659, 37552741185, 27538676869, 17524612553, 12517580395, 7510548237, 2503516079, 2192237355,
   2009423955, 730745785, 669807985, 438447471, 401884791, 313176765, 287060565, 199294305,
   182674905, 146149157, 133961597, 104392255, 95686855, 66431435, 62635353, 60891635,
   57412113, 39858861, 36534981, 28470615, 26096415, 20878451, 19137371, 13286287,
   12178327, 9490205, 8698805, 5694123, 5219283, 1898041, 1739761, 1662045,
   1523445, 554015, 507815, 332409, 304689, 237435, 217635, 151095,
   138495, 110803, 101563, 79145, 72545, 50365, 47487, 46165,
   43527, 30219, 27699, 21585, 19785, 15829, 14509, 10073,
   9233, 7195, 6595, 4317, 3957, 1439, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1439 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1051543184615, 630925910769, 450661364835, 286784504895, 210308636923, 150220454945, 95594834965, 90132272967,
   57356900979, 40969214985, 30044090989, 19118966993, 13656404995, 8193842997, 2731280999, 2391682755,
   2192237355, 797227585, 730745785, 478336551, 438447471, 341668965, 313176765, 217425705,
   199294305, 159445517, 146149157, 113889655, 104392255, 72475235, 68333793, 66431435,
   62635353, 43485141, 39858861, 31060815, 28470615, 22777931, 20878451, 14495047,
   13286287, 10353605, 9490205, 6212163, 5694123, 2070721, 1898041, 1662045,
   1523445, 554015, 507815, 332409, 304689, 237435, 217635, 151095,
   138495, 110803, 101563, 79145, 72545, 50365, 47487, 46165,
   43527, 30219, 27699, 21585, 19785, 15829, 14509, 10073,
   9233, 7195, 6595, 4317, 3957, 1439, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1439 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a) &&
  decide (3916 ≤ d1) &&
  decide (2187205845 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3916) && decide (S - 3916 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2164) && decide (2465 ≤ iv.2)) &&
  (List.range 326).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3906) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1439,1,false)] 1441 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1439, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1441, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1439 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1439) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1443 : 1443 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1743 := p2_lt_1743_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2209 := p3_lt_2209_u2 hp2_1441 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1441 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1439 ≤ 1439 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1439) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1439 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1439 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1439 ^ 3 ≤ 1439 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1439 ^ 3 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1439 ^ 3 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1439 ^ 2 * 1441 * 1443 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1439 ^ 2))
        (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1439 ^ 2 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1439))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1439 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1439 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3916 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2187205845 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3916 ≤ t → t ≤ (∑ d ∈ A0, d) - 3916 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3916 := of_decide_eq_true hcond.1
    have hhi : S0 - 3916 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1441 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1441
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3916 (lifted interval) vs Δ < 3916 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3916 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3916 + p2 * 3916 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1441; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2187205845 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3916 + p3 * 3916 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1443; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3916 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3916 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 326 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3906: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3906 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2164 := of_decide_eq_true hcond.1
        have hhi : 2465 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2164 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2465 := by clear * - hp2_1441 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1439,1,false)] 1441 2 (10^21) := boxC_u2.down

end Box1319x1439

namespace Box1319x1447

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1318 * 1446 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1319 * 1447 * b2 * b3) := by
  have hA : sigmaPE_u2 1319 e * 1318 < 1319 ^ e * 1319 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1319) (by decide) le_rfl e
  have hB : sigmaPE_u2 1447 a1 * 1446 < 1447 ^ a1 * 1447 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1447) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1318 * 1446 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1319 e * 1318) * (sigmaPE_u2 1447 a1 * 1446)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1319 ^ e * 1319) * (1447 ^ a1 * 1447)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1319 * 1447 * b2 * b3) := by ring

private lemma p2_lt_1738_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1738 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1738) (b3 := 1740) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1319 * 1447 * 1738 * 1740 ≤
      2 * (1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155) <
      (2 * n) * ((1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155) := by
    calc s * ((1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155)
        = s * (1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1447 * 1738 * 1740) := hlt
      _ ≤ n * (2 * (1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1446 * (1738 - 1) * (1740 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2172_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1449 ≤ p2)
    (hAb : 2 * (1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2172 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1449) (b3 := 2172) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1319 * 1447 * 1449 * 2172 ≤
      2 * (1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155 := by norm_num
  set n := 1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155) <
      (2 * n) * ((1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155) := by
    calc s * ((1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155)
        = s * (1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155 := by ring
      _ < n * (2304 * 1319 * 1447 * 1449 * 2172) := hlt
      _ ≤ n * (2 * (1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1318 * 1446 * (1449 - 1) * (2172 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1449 ≤ p2) (hp3 : 1449 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1448 < p2 ^ a2 * 1449 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1449) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1448 < p3 ^ a3 * 1449 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1449) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1448 * 1448) <
      (p2 ^ a2 * p3 ^ a3) * (1449 * 1449) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1448 * 1448)
        = (sigmaPE_u2 p2 a2 * 1448) * (sigmaPE_u2 p3 a3 * 1448) := by ring
      _ < (p2 ^ a2 * 1449) * (p3 ^ a3 * 1449) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1449 * 1449) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1449 * 1449) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1448 * 1448) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1449 * 1449)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1448 * 1448)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1448 * 1448) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1319 * 1447, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   734808305, 440884983, 314917845, 200402265, 146961661, 104972615, 66800755, 62983569,
   40080453, 28628895, 20994523, 13360151, 9542965, 5725779, 1908593, 1671285,
   1523445, 557095, 507815, 334257, 304689, 238755, 217635, 151935,
   138495, 111419, 101563, 79585, 72545, 50645, 47751, 46165,
   43527, 30387, 27699, 21705, 19785, 15917, 14509, 10129,
   9233, 7235, 6595, 4341, 3957, 1447, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 ^ 2 * 1447, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   969212154295, 581527292577, 415376637555, 264330587535, 193842430859, 138458879185, 88110195845, 83075327511,
   52866117507, 37761512505, 27691775837, 17622039169, 12587170835, 7552302501, 2517434167, 2204424915,
   2009423955, 734808305, 669807985, 440884983, 401884791, 314917845, 287060565, 200402265,
   182674905, 146961661, 133961597, 104972615, 95686855, 66800755, 62983569, 60891635,
   57412113, 40080453, 36534981, 28628895, 26096415, 20994523, 19137371, 13360151,
   12178327, 9542965, 8698805, 5725779, 5219283, 1908593, 1739761, 1671285,
   1523445, 557095, 507815, 334257, 304689, 238755, 217635, 151935,
   138495, 111419, 101563, 79585, 72545, 50645, 47751, 46165,
   43527, 30387, 27699, 21705, 19785, 15917, 14509, 10129,
   9233, 7235, 6595, 4341, 3957, 1447, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1319 * 1447 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1063267617335, 637960570401, 455686121715, 289982077455, 212653523467, 151895373905, 96660692485, 91137224343,
   57996415491, 41426011065, 30379074781, 19332138497, 13808670355, 8285202213, 2761734071, 2418349395,
   2204424915, 806116465, 734808305, 483669879, 440884983, 345478485, 314917845, 219849945,
   200402265, 161223293, 146961661, 115159495, 104972615, 73283315, 69095697, 66800755,
   62983569, 43969989, 40080453, 31407135, 28628895, 23031899, 20994523, 14656663,
   13360151, 10469045, 9542965, 6281427, 5725779, 2093809, 1908593, 1671285,
   1523445, 557095, 507815, 334257, 304689, 238755, 217635, 151935,
   138495, 111419, 101563, 79585, 72545, 50645, 47751, 46165,
   43527, 30387, 27699, 21705, 19785, 15917, 14509, 10129,
   9233, 7235, 6595, 4341, 3957, 1447, 1319, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1319 ^ e * 1447 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a) &&
  decide (3924 ≤ d1) &&
  decide (2199348525 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3924) && decide (S - 3924 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2181) && decide (2469 ≤ iv.2)) &&
  (List.range 327).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3918) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1447,1,false)] 1449 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1319, e), (1447, a1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_1449, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1319 e * (sigmaPE_u2 1447 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1319) e
    have h2 := pow_pos (by decide : 0 < 1447) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1451 : 1451 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1319 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1738 := p2_lt_1738_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2172 := p3_lt_2172_u2 hp2_1449 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1449 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1319 ≤ 1319 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1319) he_lo
  have hB_le_pow : 1447 ≤ 1447 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1447) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1319 ^ 3 ≤ 1319 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 ^ 3 * 1447 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 3 * 1447 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1447 ^ 3 ≤ 1447 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1319 * 1447 ^ 3 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 * 1447 ^ 3 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1319 ^ 2 * 1447 ^ 2 * 1449 * 1451 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1319 ^ 2 * 1447 ^ 2))
        (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1319 ^ 2 * 1447 ^ 2 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1319))).mul
        (Odd.pow (by decide : Odd 1447))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  -- Extract the verified certificate for (e, a1)
  have hck := List.all_eq_true.mp all_ok_u2 (e, a1) hpair
  dsimp only [checkPair_u2] at hck
  set L0 := baseOf_u2 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1319 ^ e * 1447 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u2 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u2 A0 ivs0 := validIvs_subsetSumIvs_u2 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1319 e * sigmaPE_u2 1447 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3924 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2199348525 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3924 ≤ t → t ≤ (∑ d ∈ A0, d) - 3924 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3924 := of_decide_eq_true hcond.1
    have hhi : S0 - 3924 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → 1449 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1449
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 3924 (lifted interval) vs Δ < 3924 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3924 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3924 + p2 * 3924 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1449; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2199348525 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3924 + p3 * 3924 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1451; omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 = S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) + d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3924 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3924 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 327 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3918: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3918 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2181 := of_decide_eq_true hcond.1
        have hhi : 2469 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2181 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2469 := by clear * - hp2_1449 hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)⟩

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1447,1,false)] 1449 2 (10^21) := boxC_u2.down

end Box1319x1447

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma link_u2
    (h1367 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1367,1,false)] 1369 2 (10^21))
    (h1373 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1373,1,false)] 1375 2 (10^21))
    (h1381 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1381,1,false)] 1383 2 (10^21))
    (h1399 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1399,1,false)] 1401 2 (10^21))
    (h1409 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1409,1,false)] 1411 2 (10^21))
    (h1423 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1423,1,false)] 1425 2 (10^21))
    (h1427 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1427,1,false)] 1429 2 (10^21))
    (h1429 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1429,1,false)] 1431 2 (10^21))
    (h1433 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1433,1,false)] 1435 2 (10^21))
    (h1439 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1439,1,false)] 1441 2 (10^21))
    (h1447 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(1447,1,false)] 1449 2 (10^21))
    (hrest3 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1449 3 (10^21)) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1363 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1449 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1367 ∨ q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433 ∨ q = 1439 ∨ q = 1447 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 681 ≤ k := by omega
    have hk2 : k ≤ 723 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1367 (xs ++ [(1367, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1367 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1373 (xs ++ [(1373, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1373 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1381 (xs ++ [(1381, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1381 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1399 (xs ++ [(1399, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1399 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1409 (xs ++ [(1409, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1409 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1423 (xs ++ [(1423, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1423 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1427 (xs ++ [(1427, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1427 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1429 (xs ++ [(1429, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1429 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1433 (xs ++ [(1433, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1433 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1439 (xs ++ [(1439, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1439 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1447 (xs ++ [(1447, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1447 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Link1319

private theorem h_1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1.H1 := by
  intro hrest
  exact Erdos470Link1319.link_u2 Erdos470Link1319.Box1319x1367.box_u2 Erdos470Link1319.Box1319x1373.box_u2 Erdos470Link1319.Box1319x1381.box_u2 Erdos470Link1319.Box1319x1399.box_u2 Erdos470Link1319.Box1319x1409.box_u2 Erdos470Link1319.Box1319x1423.box_u2 Erdos470Link1319.Box1319x1427.box_u2 Erdos470Link1319.Box1319x1429.box_u2 Erdos470Link1319.Box1319x1433.box_u2 Erdos470Link1319.Box1319x1439.box_u2 Erdos470Link1319.Box1319x1447.box_u2 hrest

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H4.R1.H3.R2.H2.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H4.R1.H3.R2.H2.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the single slot after the prefix 3, 5, 7, 11, 1319, with the next tail prime at least 1449.
-- Thanks: the pure-ℕ sigmaPE_u4 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs of sibling steps (pull requests 235310 and 235023); the box method
-- (certificate search) is also bdolan02's.

/-!
n = 1155 · 1319^e · q1^b1 · q2^b2 · q3^b3 with 1449 ≤ q1 < q2 < q3.
If q1 ≥ 1627, the abundancy bound fails, so n is not abundant.
Otherwise q1 is a prime in [1449, 1627) and the two-prime box (1319, q1) closes it: abundance caps the last
two primes, n < 10^21 bounds the exponents, and interval lists of proper divisors cover σ(n) - 2n,
so n is pseudoperfect, not weird. All box data is checked by one kernel computation; the divisor lists
are generated and validated inside it.
-/

namespace Erdos470Single1319

private def Closes_u4 (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def LIMIT_u4 : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE_u4` and multiplicative divisor sum -/

private def sigmaPE_u4 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE_u4 p e + p ^ (e + 1)

private lemma sigmaPE_pos_u4 (p e : ℕ) : 0 < sigmaPE_u4 p e := by
  induction e with
  | zero => simp [sigmaPE_u4]
  | succ e ih => simp only [sigmaPE_u4]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow_u4 (p e : ℕ) : p ^ e ≤ sigmaPE_u4 p e := by
  cases e with
  | zero => simp [sigmaPE_u4]
  | succ e => simp only [sigmaPE_u4]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum_u4 (p e : ℕ) :
    sigmaPE_u4 p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE_u4]
  | succ e ih => rw [sigmaPE_u4, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE_u4 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE_u4 p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum_u4]

private lemma sigmaPE_succ_eq_u4 (p e : ℕ) :
    sigmaPE_u4 p (e + 1) = 1 + p * sigmaPE_u4 p e := by
  induction e with
  | zero => simp [sigmaPE_u4]
  | succ e ih =>
    change sigmaPE_u4 p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE_u4 p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one_u4 {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE_u4 p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE_u4]; omega
  | succ e ih =>
    simp only [sigmaPE_u4]
    have h1 : (sigmaPE_u4 p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE_u4 p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt_u4 {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE_u4 p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one_u4 hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le_u4 {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE_u4 p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE_u4 p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt_u4 hp1 e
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
  have h3 : (sigmaPE_u4 p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE_u4 p e * (b - 1)) * p
        = sigmaPE_u4 p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE_u4 p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE_u4 p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime_u4 {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow_u4 {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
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

private lemma sum_divisors_eq_prod_sigmaPE_u4 : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE_u4 p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow_u4 hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime_u4 hcop, sum_divisors_prime_pow_eq_sigmaPE_u4 hp e,
      sum_divisors_eq_prod_sigmaPE_u4 tl htl_primes hpw'.2]

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

private def ValidIvs_u4 (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv_u4 (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv_u4 {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs_u4 S acc) :
    ValidIvs_u4 S (pushIv_u4 iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv_u4, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv_u4]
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

private def mergeIvsRev_u4 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev_u4 fuel xs [] (pushIv_u4 x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev_u4 fuel [] ys (pushIv_u4 y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev_u4 fuel xs (y :: ys) (pushIv_u4 x acc)
    else mergeIvsRev_u4 fuel (x :: xs) ys (pushIv_u4 y acc)

private lemma validIvs_mergeIvsRev_u4 {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs_u4 S xs → ValidIvs_u4 S ys → ValidIvs_u4 S acc →
      ValidIvs_u4 S (mergeIvsRev_u4 fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev_u4, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev_u4 fuel xs [] (pushIv_u4 x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv_u4 (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev_u4 fuel [] ys (pushIv_u4 y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv_u4 (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev_u4]
    split_ifs
    · exact validIvs_mergeIvsRev_u4 fuel xs (y :: ys) (pushIv_u4 x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv_u4 (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev_u4 fuel (x :: xs) ys (pushIv_u4 y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv_u4 (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs_u4 (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev_u4 (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs_u4 {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs_u4 S xs) (hys : ValidIvs_u4 S ys) :
    ValidIvs_u4 S (mergeIvs_u4 xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev_u4 _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs_u4 (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs_u4 ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs_u4 {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs_u4 S ivs) :
    ValidIvs_u4 (insert x S) (stepIvs_u4 ivs x) := by
  apply validIvs_mergeIvs_u4
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs_u4 : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs_u4 (subsetSumIvs_u4 xs) x

private lemma validIvs_subsetSumIvs_u4 : ∀ (l : List ℕ), l.Nodup → ValidIvs_u4 l.toFinset (subsetSumIvs_u4 l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs_u4, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs_u4 xs hnd'
    have hstep := validIvs_stepIvs_u4 hnot ih
    simpa [subsetSumIvs_u4, List.toFinset_cons] using hstep

private def nodupBool_u4 : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool_u4 xs

private lemma nodup_of_nodupBool_u4 : ∀ {l : List ℕ}, nodupBool_u4 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool_u4, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool_u4 h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym_u4 {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE_u4 p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE_u4 p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE_u4, S]
    · simpa [sigmaPE_u4, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE_u4 p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos_u4 p k)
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
      rw [sigmaPE_succ_eq_u4]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE_u4 p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq_u4]; dsimp only [Sk]; ring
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

private lemma pseudoperfect_of_complement_u4 {n : ℕ} (hn : 0 < n)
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

private lemma ratio4_u4 {p1 p2 p3 p4 e1 e2 e3 e4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 2304 * b1 * b2 * b3 * b4 ≤ 2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 1155) :
    2304 * sigmaPE_u4 p1 e1 * sigmaPE_u4 p2 e2 * sigmaPE_u4 p3 e3 * sigmaPE_u4 p4 e4 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
  have h1 := sigmaPE_mul_sub_lt_of_le_u4 hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le_u4 hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le_u4 hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le_u4 hb4 hp4 e4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
  set s := sigmaPE_u4 p1 e1 * sigmaPE_u4 p2 e2 * sigmaPE_u4 p3 e3 * sigmaPE_u4 p4 e4 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4) := by
    calc s * M = sigmaPE_u4 p1 e1 * (b1 - 1) * (sigmaPE_u4 p2 e2 * (b2 - 1)) * (sigmaPE_u4 p3 e3 * (b3 - 1)) *
          (sigmaPE_u4 p4 e4 * (b4 - 1)) := by rw [hs, hM]; ring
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
  calc 2304 * sigmaPE_u4 p1 e1 * sigmaPE_u4 p2 e2 * sigmaPE_u4 p3 e3 * sigmaPE_u4 p4 e4 = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by rw [hN]; ring

private lemma sigma_tail_lt_twoG_u4 {C p2 a2 p3 a3 : ℕ} (hC : 2 ≤ C) (hCC : C * C ≤ 2 * ((C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) :
    sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u4 p2 a2 * (C - 1) < p2 ^ a2 * C := sigmaPE_mul_sub_lt_of_le_u4 hC hp2 a2
  have hq3 : sigmaPE_u4 p3 a3 * (C - 1) < p3 ^ a3 * C := sigmaPE_mul_sub_lt_of_le_u4 hC hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) * ((C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3) * (C * C) := by
    calc (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) * ((C - 1) * (C - 1))
        = (sigmaPE_u4 p2 a2 * (C - 1)) * (sigmaPE_u4 p3 a3 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (C * C) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * ((C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3) * (C * C)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * ((C - 1) * (C - 1))) := Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * ((C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def checkPairG_u4 (A B LL EX m1 m2 K Smin : ℕ) (L : List ℕ) (e a : ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A ^ e * B ^ a
  let ivs := subsetSumIvs_u4 L
  nodupBool_u4 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u4 A e * sigmaPE_u4 B a) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ m1) && decide (m2 ≤ iv.2)) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    decide (t = EX) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum_u4 (A B cap2 cap3 LL EX m1 m2 K Smin : ℕ) : Prop :=
  1155 < A ∧ A < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ 2 ≤ cap2 ∧ 2 ≤ cap3 ∧
  2304 * A * B * cap2 * (cap2 + 2) ≤ 2 * ((A - 1) * (B - 1) * (cap2 - 1) * (cap2 + 2 - 1)) * 1155 ∧
  2304 * A * B * (B + 2) * cap3 ≤ 2 * ((A - 1) * (B - 1) * (B + 2 - 1) * (cap3 - 1)) * 1155 ∧
  1000000000000000000000 ≤ 1155 * A ^ 3 * B * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A * B ^ 3 * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A ^ 2 * B ^ 2 * (B + 2) * (B + 4) ∧
  (B + 2) * (B + 2) ≤ 2 * ((B + 2 - 1) * (B + 2 - 1)) ∧
  2 ≤ LL ∧ LL ≤ 12 * K + 6 ∧
  2 * LL + cap2 * LL ≤ Smin + 1 ∧ 2 * LL + cap3 * LL ≤ Smin * (B + 2) + 1 ∧
  m1 + cap2 ≤ EX + 1 ∧ EX ≤ m2 + (B + 2)

private def boxNumD_u4 (A B cap2 cap3 LL EX m1 m2 K Smin : ℕ) :
    Decidable (boxNum_u4 A B cap2 cap3 LL EX m1 m2 K Smin) := by
  delta boxNum_u4; infer_instance

private def boxOK_u4 (A B cap2 cap3 LL EX m1 m2 K Smin : ℕ) (b11 b21 b12 : List ℕ) : Bool :=
  @decide (boxNum_u4 A B cap2 cap3 LL EX m1 m2 K Smin) (boxNumD_u4 A B cap2 cap3 LL EX m1 m2 K Smin) &&
  checkPairG_u4 A B LL EX m1 m2 K Smin b11 1 1 &&
  checkPairG_u4 A B LL EX m1 m2 K Smin b21 2 1 &&
  checkPairG_u4 A B LL EX m1 m2 K Smin b12 1 2

private lemma boxG_u4 {A B cap2 cap3 LL EX m1 m2 K Smin : ℕ} {b11 b21 b12 : List ℕ}
    (hok : boxOK_u4 A B cap2 cap3 LL EX m1 m2 K Smin b11 b21 b12 = true) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 2 (10^21) := by
  simp only [boxOK_u4, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnumb, hc11⟩, hc21⟩, hc12⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap3_2, hcap2, hcap3, hlimA, hlimB, hlimAB, hCC,
    hLL2, hLLK, hstep2c, hstep3c, hm1, hm2⟩ :=
    @of_decide_eq_true _ (boxNumD_u4 A B cap2 cap3 LL EX m1 m2 K Smin) hnumb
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u4 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1 = 2304 := by decide
    calc sigmaPE_u4 3 1 * (sigmaPE_u4 5 1 * (sigmaPE_u4 7 1 * (sigmaPE_u4 11 1 *
          (sigmaPE_u4 A e * (sigmaPE_u4 B a1 * (sigmaPE_u4 p2 a2 * (sigmaPE_u4 p3 a3 * 1)))))))
        = (sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1) *
          sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 := by ring
      _ = 2304 * sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 := by rw [hc]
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < cap2 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio4_u4 (b1 := A) (b2 := B) (b3 := cap2) (b4 := cap2 + 2)
      (by omega) (by omega) hcap2_2 (by omega) le_rfl le_rfl (by omega) (by omega) hcap2))
  have hp3_lt : p3 < cap3 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio4_u4 (b1 := A) (b2 := B) (b3 := B + 2) (b4 := cap3)
      (by omega) (by omega) (by omega) hcap3_2 le_rfl le_rfl hp2_C (by omega) hcap3))
  have hsq : sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_twoG_u4 (C := B + 2) (by omega) hCC hp2_C (by omega)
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
  obtain ⟨L0, hck⟩ : ∃ L, checkPairG_u4 A B LL EX m1 m2 K Smin L e a1 = true := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨b11, hc11⟩, ⟨b21, hc21⟩, ⟨b12, hc12⟩]
  dsimp only [checkPairG_u4] at hck
  set S0 := L0.sum
  set d1 := 1155 * A ^ e * B ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u4 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool_u4 hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs_u4 A0 ivs0 := validIvs_subsetSumIvs_u4 L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u4 A e * sigmaPE_u4 B a1 := of_decide_eq_true hsig_b
  have hd1_ge : LL ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : Smin ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) := by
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
        cover_mul_prime_pow_sym_u4 hLLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : Smin * (B + 2) ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact Nat.mul_le_mul hS0_ge (le_trans hp2_C (le_trans hp2_le_pow (sigmaPE_ge_pow_u4 p2 a2)))
      have hstep3 : 2 * LL + p3 * LL ≤ (∑ d ∈ A1, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp3_lt.le
        omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u4 hLLpos (by omega) hndvd_A1_p3 hstep3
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
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE_u4 p3 a3 = S0 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) + d1
            = d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) =
          S0 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) + d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u4 p3 a3 - LL := by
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
      · have hD : Δ = EX := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ m1 := of_decide_eq_true hcond.1
        have hhi : m2 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : m1 ≤ Δ - p2 := by clear * - hp2_lt hD hm1; omega
        have hrem_hi : Δ - p2 ≤ m2 := by clear * - hp2_C hD hm2; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge hLL2; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD hm1; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u4 hn_pos hAb_div hT hTsum)


/- ### Part 6: Divisor lists generated in the kernel, the tail bound and the window -/

private def divs1155_u4 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def insDesc_u4 (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y < x then x :: y :: ys else y :: insDesc_u4 x ys

private def sortDesc_u4 : List ℕ → List ℕ
  | [] => []
  | x :: xs => insDesc_u4 x (sortDesc_u4 xs)

private def genBase_u4 (A B e a : ℕ) : List ℕ :=
  sortDesc_u4 (((List.range (e + 1)).flatMap fun i => (List.range (a + 1)).flatMap fun j =>
    divs1155_u4.map fun d => d * A ^ i * B ^ j).filter (fun d => decide (d ≠ 1155 * A ^ e * B ^ a)))

private def certOK_u4 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK_u4 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0)
    (c.getD 6 0) (c.getD 7 0) (c.getD 8 0)
    (genBase_u4 A (c.getD 0 0) 1 1) (genBase_u4 A (c.getD 0 0) 2 1) (genBase_u4 A (c.getD 0 0) 1 2)

private def tailNum_u4 (A Q : ℕ) : Prop :=
  1155 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
  2304 * A * Q * (Q + 2) * (Q + 4) ≤ 2 * ((A - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155

private def tailNumD_u4 (A Q : ℕ) : Decidable (tailNum_u4 A Q) := by
  delta tailNum_u4; infer_instance

private def tailOK_u4 (A Q : ℕ) : Bool := @decide (tailNum_u4 A Q) (tailNumD_u4 A Q)

private lemma tailG_u4 {A Q : ℕ} (hok : tailOK_u4 A Q = true) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] Q 3 (10^21) := by
  obtain ⟨hA1155, _, hQ2, hc⟩ := @of_decide_eq_true _ (tailNumD_u4 A Q) hok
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u4 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1 = 2304 := by decide
    calc sigmaPE_u4 3 1 * (sigmaPE_u4 5 1 * (sigmaPE_u4 7 1 * (sigmaPE_u4 11 1 *
          (sigmaPE_u4 A e * (sigmaPE_u4 q1 b1 * (sigmaPE_u4 q2 b2 * (sigmaPE_u4 q3 b3 * 1)))))))
        = (sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1) *
          sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 := by ring
      _ = 2304 * sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 := by rw [hc]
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  exact absurd hAb_raw (not_lt.mpr (ratio4_u4 (b1 := A) (b2 := Q) (b3 := Q + 2) (b4 := Q + 4)
    (by omega) hQ2 (by omega) (by omega) le_rfl hq1 (by omega) (by omega) hc))

private def winBody_u4 (Q : ℕ) (Bs : List ℕ) (m : ℕ) : Bool :=
  decide (Q ≤ m) ||
  (List.range 42).any (fun d => decide (2 ≤ d) && decide (d < m) && decide (m % d = 0)) ||
  Bs.contains m

private def windowOK_u4 (A HI Q : ℕ) (Bs : List ℕ) : Bool :=
  tailOK_u4 A Q && decide (HI % 2 = 1) &&
  (List.range ((Q - HI) / 2 + 1)).all (fun k => winBody_u4 Q Bs (HI + 2 * k))

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

private lemma linkG_u4 {A HI Q : ℕ} {Bs : List ℕ} (hok : windowOK_u4 A HI Q Bs = true)
    (hbox : ∀ q ∈ Bs, Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q,1,false)]
      (q + 2) 2 (10^21)) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 3 (10^21) := by
  simp only [windowOK_u4, Bool.and_eq_true] at hok
  obtain ⟨⟨htail, hHIodd⟩, hwin⟩ := hok
  have hHI : HI % 2 = 1 := of_decide_eq_true hHIodd
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : Q ≤ q
  · exact tailG_u4 htail xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  obtain ⟨j, hj⟩ := hqodd
  have hk : (q - HI) / 2 ∈ List.range ((Q - HI) / 2 + 1) := List.mem_range.mpr (by omega)
  have hm : HI + 2 * ((q - HI) / 2) = q := by omega
  have hck := List.all_eq_true.mp hwin _ hk
  rw [hm] at hck
  simp only [winBody_u4, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) hbig
  · exfalso
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hsmall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hd2, hdq⟩, hdm⟩ := hd
    rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h | h <;> omega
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

private def ok1451C_u4 : PLift (certOK_u4 1319 [1451, 1735, 2154, 3928, 3918, 2184, 2465, 327, 2205419865] = true) := ⟨by decide +kernel⟩
private lemma ok1451_u4 : certOK_u4 1319 [1451, 1735, 2154, 3928, 3918, 2184, 2465, 327, 2205419865] = true := ok1451C_u4.down

private def ok1453C_u4 : PLift (certOK_u4 1319 [1453, 1733, 2145, 3930, 3918, 2186, 2463, 327, 2208455535] = true) := ⟨by decide +kernel⟩
private lemma ok1453_u4 : certOK_u4 1319 [1453, 1733, 2145, 3930, 3918, 2186, 2463, 327, 2208455535] = true := ok1453C_u4.down

private def ok1459C_u4 : PLift (certOK_u4 1319 [1459, 1729, 2120, 3936, 3930, 2202, 2469, 328, 2217562545] = true) := ⟨by decide +kernel⟩
private lemma ok1459_u4 : certOK_u4 1319 [1459, 1729, 2120, 3936, 3930, 2202, 2469, 328, 2217562545] = true := ok1459C_u4.down

private def ok1471C_u4 : PLift (certOK_u4 1319 [1471, 1721, 2071, 3948, 3942, 2222, 2469, 329, 2235776565] = true) := ⟨by decide +kernel⟩
private lemma ok1471_u4 : certOK_u4 1319 [1471, 1721, 2071, 3948, 3942, 2222, 2469, 329, 2235776565] = true := ok1471C_u4.down

private def ok1481C_u4 : PLift (certOK_u4 1319 [1481, 1714, 2032, 3955, 3954, 2241, 2471, 330, 2250954915] = true) := ⟨by decide +kernel⟩
private lemma ok1481_u4 : certOK_u4 1319 [1481, 1714, 2032, 3955, 3954, 2241, 2471, 330, 2250954915] = true := ok1481C_u4.down

private def ok1483C_u4 : PLift (certOK_u4 1319 [1483, 1713, 2025, 3960, 3954, 2242, 2469, 330, 2253990585] = true) := ⟨by decide +kernel⟩
private lemma ok1483_u4 : certOK_u4 1319 [1483, 1713, 2025, 3960, 3954, 2242, 2469, 330, 2253990585] = true := ok1483C_u4.down

private def ok1487C_u4 : PLift (certOK_u4 1319 [1487, 1710, 2010, 3960, 3954, 2245, 2465, 330, 2260061925] = true) := ⟨by decide +kernel⟩
private lemma ok1487_u4 : certOK_u4 1319 [1487, 1710, 2010, 3960, 3954, 2245, 2465, 330, 2260061925] = true := ok1487C_u4.down

private def ok1489C_u4 : PLift (certOK_u4 1319 [1489, 1709, 2003, 3960, 3954, 2246, 2463, 330, 2263097595] = true) := ⟨by decide +kernel⟩
private lemma ok1489_u4 : certOK_u4 1319 [1489, 1709, 2003, 3960, 3954, 2246, 2463, 330, 2263097595] = true := ok1489C_u4.down

private def ok1493C_u4 : PLift (certOK_u4 1319 [1493, 1706, 1988, 3960, 3954, 2249, 2459, 330, 2269168935] = true) := ⟨by decide +kernel⟩
private lemma ok1493_u4 : certOK_u4 1319 [1493, 1706, 1988, 3960, 3954, 2249, 2459, 330, 2269168935] = true := ok1493C_u4.down

private def ok1499C_u4 : PLift (certOK_u4 1319 [1499, 1702, 1967, 1711, 1710, 9, 209, 143, 2278275945] = true) := ⟨by decide +kernel⟩
private lemma ok1499_u4 : certOK_u4 1319 [1499, 1702, 1967, 1711, 1710, 9, 209, 143, 2278275945] = true := ok1499C_u4.down

private def ok1511C_u4 : PLift (certOK_u4 1319 [1511, 1694, 1927, 1699, 1698, 5, 185, 142, 2296489965] = true) := ⟨by decide +kernel⟩
private lemma ok1511_u4 : certOK_u4 1319 [1511, 1694, 1927, 1699, 1698, 5, 185, 142, 2296489965] = true := ok1511C_u4.down

private def ok1523C_u4 : PLift (certOK_u4 1319 [1523, 1687, 1889, 1699, 1698, 12, 173, 142, 2314703985] = true) := ⟨by decide +kernel⟩
private lemma ok1523_u4 : certOK_u4 1319 [1523, 1687, 1889, 1699, 1698, 12, 173, 142, 2314703985] = true := ok1523C_u4.down

private def ok1531C_u4 : PLift (certOK_u4 1319 [1531, 1682, 1865, 1687, 1686, 5, 153, 141, 2326846665] = true) := ⟨by decide +kernel⟩
private lemma ok1531_u4 : certOK_u4 1319 [1531, 1682, 1865, 1687, 1686, 5, 153, 141, 2326846665] = true := ok1531C_u4.down

private def ok1543C_u4 : PLift (certOK_u4 1319 [1543, 1675, 1831, 1687, 1686, 12, 141, 141, 2345060685] = true) := ⟨by decide +kernel⟩
private lemma ok1543_u4 : certOK_u4 1319 [1543, 1675, 1831, 1687, 1686, 12, 141, 141, 2345060685] = true := ok1543C_u4.down

private def ok1549C_u4 : PLift (certOK_u4 1319 [1549, 1671, 1814, 1675, 1674, 4, 123, 140, 2354167695] = true) := ⟨by decide +kernel⟩
private lemma ok1549_u4 : certOK_u4 1319 [1549, 1671, 1814, 1675, 1674, 4, 123, 140, 2354167695] = true := ok1549C_u4.down

private def ok1553C_u4 : PLift (certOK_u4 1319 [1553, 1669, 1803, 1675, 1674, 6, 119, 140, 2360239035] = true) := ⟨by decide +kernel⟩
private lemma ok1553_u4 : certOK_u4 1319 [1553, 1669, 1803, 1675, 1674, 6, 119, 140, 2360239035] = true := ok1553C_u4.down

private def ok1559C_u4 : PLift (certOK_u4 1319 [1559, 1666, 1787, 1675, 1674, 9, 113, 140, 2369346045] = true) := ⟨by decide +kernel⟩
private lemma ok1559_u4 : certOK_u4 1319 [1559, 1666, 1787, 1675, 1674, 9, 113, 140, 2369346045] = true := ok1559C_u4.down

private def ok1567C_u4 : PLift (certOK_u4 1319 [1567, 1661, 1766, 1675, 1674, 14, 105, 140, 2381488725] = true) := ⟨by decide +kernel⟩
private lemma ok1567_u4 : certOK_u4 1319 [1567, 1661, 1766, 1675, 1674, 14, 105, 140, 2381488725] = true := ok1567C_u4.down

private def ok1571C_u4 : PLift (certOK_u4 1319 [1571, 1659, 1756, 1663, 1662, 4, 89, 139, 2387560065] = true) := ⟨by decide +kernel⟩
private lemma ok1571_u4 : certOK_u4 1319 [1571, 1659, 1756, 1663, 1662, 4, 89, 139, 2387560065] = true := ok1571C_u4.down

private def ok1579C_u4 : PLift (certOK_u4 1319 [1579, 1654, 1737, 1663, 1662, 9, 81, 139, 2399702745] = true) := ⟨by decide +kernel⟩
private lemma ok1579_u4 : certOK_u4 1319 [1579, 1654, 1737, 1663, 1662, 9, 81, 139, 2399702745] = true := ok1579C_u4.down

private def ok1583C_u4 : PLift (certOK_u4 1319 [1583, 1652, 1727, 1663, 1662, 11, 77, 139, 2405774085] = true) := ⟨by decide +kernel⟩
private lemma ok1583_u4 : certOK_u4 1319 [1583, 1652, 1727, 1663, 1662, 11, 77, 139, 2405774085] = true := ok1583C_u4.down

private def ok1597C_u4 : PLift (certOK_u4 1319 [1597, 1645, 1695, 1651, 1650, 6, 51, 138, 2427023775] = true) := ⟨by decide +kernel⟩
private lemma ok1597_u4 : certOK_u4 1319 [1597, 1645, 1695, 1651, 1650, 6, 51, 138, 2427023775] = true := ok1597C_u4.down

private def ok1601C_u4 : PLift (certOK_u4 1319 [1601, 1643, 1686, 1651, 1650, 8, 47, 138, 2433095115] = true) := ⟨by decide +kernel⟩
private lemma ok1601_u4 : certOK_u4 1319 [1601, 1643, 1686, 1651, 1650, 8, 47, 138, 2433095115] = true := ok1601C_u4.down

private def ok1607C_u4 : PLift (certOK_u4 1319 [1607, 1640, 1673, 1651, 1650, 11, 41, 138, 2442202125] = true) := ⟨by decide +kernel⟩
private lemma ok1607_u4 : certOK_u4 1319 [1607, 1640, 1673, 1651, 1650, 11, 41, 138, 2442202125] = true := ok1607C_u4.down

private def ok1609C_u4 : PLift (certOK_u4 1319 [1609, 1638, 1668, 1651, 1650, 13, 39, 138, 2445237795] = true) := ⟨by decide +kernel⟩
private lemma ok1609_u4 : certOK_u4 1319 [1609, 1638, 1668, 1651, 1650, 13, 39, 138, 2445237795] = true := ok1609C_u4.down

private def ok1613C_u4 : PLift (certOK_u4 1319 [1613, 1636, 1660, 1639, 1638, 3, 23, 137, 2451309135] = true) := ⟨by decide +kernel⟩
private lemma ok1613_u4 : certOK_u4 1319 [1613, 1636, 1660, 1639, 1638, 3, 23, 137, 2451309135] = true := ok1613C_u4.down

private def ok1619C_u4 : PLift (certOK_u4 1319 [1619, 1633, 1647, 1639, 1638, 6, 17, 137, 2460416145] = true) := ⟨by decide +kernel⟩
private lemma ok1619_u4 : certOK_u4 1319 [1619, 1633, 1647, 1639, 1638, 6, 17, 137, 2460416145] = true := ok1619C_u4.down

private def ok1621C_u4 : PLift (certOK_u4 1319 [1621, 1632, 1643, 1639, 1638, 7, 15, 137, 2463451815] = true) := ⟨by decide +kernel⟩
private lemma ok1621_u4 : certOK_u4 1319 [1621, 1632, 1643, 1639, 1638, 7, 15, 137, 2463451815] = true := ok1621C_u4.down

private lemma window_ok_u4 : windowOK_u4 1319 1449 1627 [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621] = true := by decide +kernel

private lemma boxes_u4 : ∀ q ∈ [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621], Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false),(q,1,false)]
    (q + 2) 2 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG_u4 ok1451_u4, boxG_u4 ok1453_u4, boxG_u4 ok1459_u4, boxG_u4 ok1471_u4, boxG_u4 ok1481_u4, boxG_u4 ok1483_u4, boxG_u4 ok1487_u4, boxG_u4 ok1489_u4, boxG_u4 ok1493_u4, boxG_u4 ok1499_u4, boxG_u4 ok1511_u4, boxG_u4 ok1523_u4, boxG_u4 ok1531_u4, boxG_u4 ok1543_u4, boxG_u4 ok1549_u4, boxG_u4 ok1553_u4, boxG_u4 ok1559_u4, boxG_u4 ok1567_u4, boxG_u4 ok1571_u4, boxG_u4 ok1579_u4, boxG_u4 ok1583_u4, boxG_u4 ok1597_u4, boxG_u4 ok1601_u4, boxG_u4 ok1607_u4, boxG_u4 ok1609_u4, boxG_u4 ok1613_u4, boxG_u4 ok1619_u4, boxG_u4 ok1621_u4]

end Erdos470Single1319

private theorem h_3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1.H2 := Erdos470Single1319.linkG_u4 Erdos470Single1319.window_ok_u4 Erdos470Single1319.boxes_u4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2.H2 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1.main h_1 h_3
