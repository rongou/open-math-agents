import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1
import Mathlib


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1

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
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1455 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1383 3 (10^21)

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
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1455 3 (10^21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1.H4 := fun connective covered => connective covered

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R2.H3.R1.H4.R1.H1:
-- the linking hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R2.H3.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21).
-- Thanks: the pure-ℕ sigmaPE_u2 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box_u2-closure proofs of sibling steps (pull requests 235310 and 235023).

/-!
Linking step for the prefix 3, 5, 7, 11, 1279 with three more primes, the first at least 1383.
Split on that first tail prime q (odd, prime):
* q ≥ 1455: the last assumption.
* q ∈ {1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453}: the box_u2 (1279, q) is proved here (namespace Box1279xq), by the same
  certificate method as the sibling boxes: abundance caps p2 and p3, n < 10^21 leaves
  (e, a1) ∈ {(1,1), (2,1), (1,2)}, and exact interval lists cover Δ = σ(n) - 2n by proper
  divisors (one exceptional Δ handled by adding the divisor p2).
* Every other odd q in [1383, 1454] is composite.
-/

namespace Erdos470Link1279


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


namespace Box1279x1399

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1398 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1399 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1399 a1 * 1398 < 1399 ^ a1 * 1399 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1399) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1398 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1399 a1 * 1398)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1399 ^ a1 * 1399)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1399 * b2 * b3) := by ring

private lemma p2_lt_1812_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1812 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1812) (b3 := 1814) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1399 * 1812 * 1814 ≤
      2 * (1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155) <
      (2 * n) * ((1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155) := by
    calc s * ((1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155)
        = s * (1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1399 * 1812 * 1814) := hlt
      _ ≤ n * (2 * (1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1398 * (1812 - 1) * (1814 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2568_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1401 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2568 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1401) (b3 := 2568) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1399 * 1401 * 2568 ≤
      2 * (1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155) <
      (2 * n) * ((1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155) := by
    calc s * ((1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155)
        = s * (1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1399 * 1401 * 2568) := hlt
      _ ≤ n * (2 * (1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1398 * (1401 - 1) * (2568 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1399, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   688888585, 413333151, 295237965, 187878705, 137777717, 98412655, 62626235, 59047593,
   37575741, 26839815, 19682531, 12525247, 8946605, 5367963, 1789321, 1615845,
   1477245, 538615, 492415, 323169, 295449, 230835, 211035, 146895,
   134295, 107723, 98483, 76945, 70345, 48965, 46167, 44765,
   42207, 29379, 26859, 20985, 19185, 15389, 14069, 9793,
   8953, 6995, 6395, 4197, 3837, 1399, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1399, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   881088500215, 528653100129, 377609357235, 240296863695, 176217700043, 125869785745, 80098954565, 75521871447,
   48059372739, 34328123385, 25173957149, 16019790913, 11442707795, 6865624677, 2288541559, 2066665755,
   1889396355, 688888585, 629798785, 413333151, 377879271, 295237965, 269913765, 187878705,
   171763305, 137777717, 125959757, 98412655, 89971255, 62626235, 59047593, 57254435,
   53982753, 37575741, 34352661, 26839815, 24537615, 19682531, 17994251, 12525247,
   11450887, 8946605, 8179205, 5367963, 4907523, 1789321, 1635841, 1615845,
   1477245, 538615, 492415, 323169, 295449, 230835, 211035, 146895,
   134295, 107723, 98483, 76945, 70345, 48965, 46167, 44765,
   42207, 29379, 26859, 20985, 19185, 15389, 14069, 9793,
   8953, 6995, 6395, 4197, 3837, 1399, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1399 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   963755130415, 578253078249, 413037913035, 262842308295, 192751026083, 137679304345, 87614102765, 82607582607,
   52568461659, 37548901185, 27535860869, 17522820553, 12516300395, 7509780237, 2503260079, 2260567155,
   2066665755, 753522385, 688888585, 452113431, 413333151, 322938165, 295237965, 205506105,
   187878705, 150704477, 137777717, 107646055, 98412655, 68502035, 64587633, 62626235,
   59047593, 41101221, 37575741, 29358015, 26839815, 21529211, 19682531, 13700407,
   12525247, 9786005, 8946605, 5871603, 5367963, 1957201, 1789321, 1615845,
   1477245, 538615, 492415, 323169, 295449, 230835, 211035, 146895,
   134295, 107723, 98483, 76945, 70345, 48965, 46167, 44765,
   42207, 29379, 26859, 20985, 19185, 15389, 14069, 9793,
   8953, 6995, 6395, 4197, 3837, 1399, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1399 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a) &&
  decide (3836 ≤ d1) &&
  decide (2062102245 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3836) && decide (S - 3836 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2023) && decide (2433 ≤ iv.2)) &&
  (List.range 320).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3834) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1399,1,false)] 1401 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1399, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1399 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1812 := p2_lt_1812_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2568 := p3_lt_2568_u2 hp2_1401 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1401 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1399 ≤ 1399 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1399) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1399 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1399 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1399 ^ 3 ≤ 1399 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1399 ^ 3 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1399 ^ 3 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1399 ^ 2 * 1401 * 1403 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1399 ^ 2))
        (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1399 ^ 2 * 1401 * 1403 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1399 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1399 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3836 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2062102245 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3836 ≤ t → t ≤ (∑ d ∈ A0, d) - 3836 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3836 := of_decide_eq_true hcond.1
    have hhi : S0 - 3836 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3836 (lifted interval) vs Δ < 3836 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3836 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3836 + p2 * 3836 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1401; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2062102245 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3836 + p3 * 3836 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3836 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3836 with Δ % 12 = 6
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
        have hlo : iv.1 ≤ 2023 := of_decide_eq_true hcond.1
        have hhi : 2433 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2023 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2433 := by clear * - hp2_1401 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1399,1,false)] 1401 2 (10^21) := boxC_u2.down

end Box1279x1399

namespace Box1279x1409

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1408 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1409 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1409 a1 * 1408 < 1409 ^ a1 * 1409 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1409) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1408 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1409 a1 * 1408)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1409 ^ a1 * 1409)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1409 * b2 * b3) := by ring

private lemma p2_lt_1804_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1804 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1804) (b3 := 1806) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1409 * 1804 * 1806 ≤
      2 * (1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155) <
      (2 * n) * ((1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155) := by
    calc s * ((1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155)
        = s * (1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1409 * 1804 * 1806) := hlt
      _ ≤ n * (2 * (1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1408 * (1804 - 1) * (1806 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2503_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1411 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2503 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1411) (b3 := 2503) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1409 * 1411 * 2503 ≤
      2 * (1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155) <
      (2 * n) * ((1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155) := by
    calc s * ((1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155)
        = s * (1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1409 * 1411 * 2503) := hlt
      _ ≤ n * (2 * (1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1408 * (1411 - 1) * (2503 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1409, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   693812735, 416287641, 297348315, 189221655, 138762547, 99116105, 63073885, 59469663,
   37844331, 27031665, 19823221, 12614777, 9010555, 5406333, 1802111, 1627395,
   1477245, 542465, 492415, 325479, 295449, 232485, 211035, 147945,
   134295, 108493, 98483, 77495, 70345, 49315, 46497, 44765,
   42207, 29589, 26859, 21135, 19185, 15499, 14069, 9863,
   8953, 7045, 6395, 4227, 3837, 1409, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1409, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   887386488065, 532431892839, 380308494885, 242014496745, 177477297613, 126769498295, 80671498915, 76061698977,
   48402899349, 34573499535, 25353899659, 16134299783, 11524499845, 6914699907, 2304899969, 2081438205,
   1889396355, 693812735, 629798785, 416287641, 377879271, 297348315, 269913765, 189221655,
   171763305, 138762547, 125959757, 99116105, 89971255, 63073885, 59469663, 57254435,
   53982753, 37844331, 34352661, 27031665, 24537615, 19823221, 17994251, 12614777,
   11450887, 9010555, 8179205, 5406333, 4907523, 1802111, 1635841, 1627395,
   1477245, 542465, 492415, 325479, 295449, 232485, 211035, 147945,
   134295, 108493, 98483, 77495, 70345, 49315, 46497, 44765,
   42207, 29589, 26859, 21135, 19185, 15499, 14069, 9863,
   8953, 7045, 6395, 4227, 3837, 1409, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1409 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   977582143615, 586549286169, 418963775835, 266613311895, 195516428723, 139654591945, 88871103965, 83792755167,
   53322662379, 38087615985, 27930918389, 17774220793, 12695871995, 7617523197, 2539174399, 2292999555,
   2081438205, 764333185, 693812735, 458599911, 416287641, 327571365, 297348315, 208454505,
   189221655, 152866637, 138762547, 109190455, 99116105, 69484835, 65514273, 63073885,
   59469663, 41690901, 37844331, 29779215, 27031665, 21838091, 19823221, 13896967,
   12614777, 9926405, 9010555, 5955843, 5406333, 1985281, 1802111, 1627395,
   1477245, 542465, 492415, 325479, 295449, 232485, 211035, 147945,
   134295, 108493, 98483, 77495, 70345, 49315, 46497, 44765,
   42207, 29589, 26859, 21135, 19185, 15499, 14069, 9863,
   8953, 7045, 6395, 4227, 3837, 1409, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1409 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a) &&
  decide (3840 ≤ d1) &&
  decide (2076820995 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3840) && decide (S - 3840 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2031) && decide (2423 ≤ iv.2)) &&
  (List.range 320).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3834) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1409,1,false)] 1411 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1409, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1409 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1804 := p2_lt_1804_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2503 := p3_lt_2503_u2 hp2_1411 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1411 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1409 ≤ 1409 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1409) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1409 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1409 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1409 ^ 3 ≤ 1409 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1409 ^ 3 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1409 ^ 3 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1409 ^ 2 * 1411 * 1413 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1409 ^ 2))
        (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1409 ^ 2 * 1411 * 1413 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1409 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1409 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3840 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2076820995 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3840 ≤ t → t ≤ (∑ d ∈ A0, d) - 3840 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3840 := of_decide_eq_true hcond.1
    have hhi : S0 - 3840 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3840 (lifted interval) vs Δ < 3840 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3840 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3840 + p2 * 3840 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1411; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2076820995 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3840 + p3 * 3840 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3840 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3840 with Δ % 12 = 6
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
        have hlo : iv.1 ≤ 2031 := of_decide_eq_true hcond.1
        have hhi : 2423 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2031 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2423 := by clear * - hp2_1411 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1409,1,false)] 1411 2 (10^21) := boxC_u2.down

end Box1279x1409

namespace Box1279x1423

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1422 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1423 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1423 a1 * 1422 < 1423 ^ a1 * 1423 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1423) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1422 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1423 a1 * 1422)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1423 ^ a1 * 1423)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1423 * b2 * b3) := by ring

private lemma p2_lt_1793_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1793 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1793) (b3 := 1795) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1423 * 1793 * 1795 ≤
      2 * (1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155) <
      (2 * n) * ((1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155) := by
    calc s * ((1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155)
        = s * (1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1423 * 1793 * 1795) := hlt
      _ ≤ n * (2 * (1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1422 * (1793 - 1) * (1795 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2419_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1425 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2419 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1425) (b3 := 2419) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1423 * 1425 * 2419 ≤
      2 * (1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155) <
      (2 * n) * ((1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155) := by
    calc s * ((1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155)
        = s * (1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1423 * 1425 * 2419) := hlt
      _ ≤ n * (2 * (1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1422 * (1425 - 1) * (2419 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1423, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   700706545, 420423927, 300302805, 191101785, 140141309, 100100935, 63700595, 60060561,
   38220357, 27300255, 20020187, 12740119, 9100085, 5460051, 1820017, 1643565,
   1477245, 547855, 492415, 328713, 295449, 234795, 211035, 149415,
   134295, 109571, 98483, 78265, 70345, 49805, 46959, 44765,
   42207, 29883, 26859, 21345, 19185, 15653, 14069, 9961,
   8953, 7115, 6395, 4269, 3837, 1423, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1423, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   896203671055, 537722202633, 384087287595, 244419183015, 179240734211, 128029095865, 81473061005, 76817457519,
   48883836603, 34917026145, 25605819173, 16294612201, 11639008715, 6983405229, 2327801743, 2102119635,
   1889396355, 700706545, 629798785, 420423927, 377879271, 300302805, 269913765, 191101785,
   171763305, 140141309, 125959757, 100100935, 89971255, 63700595, 60060561, 57254435,
   53982753, 38220357, 34352661, 27300255, 24537615, 20020187, 17994251, 12740119,
   11450887, 9100085, 8179205, 5460051, 4907523, 1820017, 1643565, 1635841,
   1477245, 547855, 492415, 328713, 295449, 234795, 211035, 149415,
   134295, 109571, 98483, 78265, 70345, 49805, 46959, 44765,
   42207, 29883, 26859, 21345, 19185, 15653, 14069, 9961,
   8953, 7115, 6395, 4269, 3837, 1423, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1423 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   997105413535, 598263248121, 427330891515, 271937840055, 199421082707, 142443630505, 90645946685, 85466178303,
   54387568011, 38848262865, 28488726101, 18129189337, 12949420955, 7769652573, 2589884191, 2338792995,
   2102119635, 779597665, 700706545, 467758599, 420423927, 334113285, 300302805, 212617545,
   191101785, 155919533, 140141309, 111371095, 100100935, 70872515, 66822657, 63700595,
   60060561, 42523509, 38220357, 30373935, 27300255, 22274219, 20020187, 14174503,
   12740119, 10124645, 9100085, 6074787, 5460051, 2024929, 1820017, 1643565,
   1477245, 547855, 492415, 328713, 295449, 234795, 211035, 149415,
   134295, 109571, 98483, 78265, 70345, 49805, 46959, 44765,
   42207, 29883, 26859, 21345, 19185, 15653, 14069, 9961,
   8953, 7115, 6395, 4269, 3837, 1423, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1423 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a) &&
  decide (1807 ≤ d1) &&
  decide (2097427245 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1807) && decide (S - 1807 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 14) && decide (381 ≤ iv.2)) &&
  (List.range 151).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1806) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1423,1,false)] 1425 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1423, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1423 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1793 := p2_lt_1793_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2419 := p3_lt_2419_u2 hp2_1425 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1425 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1423 ≤ 1423 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1423) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1423 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1423 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1423 ^ 3 ≤ 1423 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1423 ^ 3 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1423 ^ 3 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1423 ^ 2 * 1425 * 1427 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1423 ^ 2))
        (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1423 ^ 2 * 1425 * 1427 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1423 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1423 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1807 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2097427245 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1807 ≤ t → t ≤ (∑ d ∈ A0, d) - 1807 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1807 := of_decide_eq_true hcond.1
    have hhi : S0 - 1807 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1807 (lifted interval) vs Δ < 1807 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1807 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1807 + p2 * 1807 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1425; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2097427245 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1807 + p3 * 1807 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1807 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1807 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 151 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1806: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1806 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 14 := of_decide_eq_true hcond.1
        have hhi : 381 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 14 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 381 := by clear * - hp2_1425 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1423,1,false)] 1425 2 (10^21) := boxC_u2.down

end Box1279x1423

namespace Box1279x1427

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1426 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1427 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1427 a1 * 1426 < 1427 ^ a1 * 1427 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1427) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1426 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1427 a1 * 1426)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1427 ^ a1 * 1427)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1427 * b2 * b3) := by ring

private lemma p2_lt_1790_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1790 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1790) (b3 := 1792) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1427 * 1790 * 1792 ≤
      2 * (1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155) <
      (2 * n) * ((1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155) := by
    calc s * ((1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155)
        = s * (1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1427 * 1790 * 1792) := hlt
      _ ≤ n * (2 * (1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1426 * (1790 - 1) * (1792 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2396_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1429 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2396 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1429) (b3 := 2396) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1427 * 1429 * 2396 ≤
      2 * (1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155) <
      (2 * n) * ((1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155) := by
    calc s * ((1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155)
        = s * (1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1427 * 1429 * 2396) := hlt
      _ ≤ n * (2 * (1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1426 * (1429 - 1) * (2396 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1427, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   702676205, 421605723, 301146945, 191638965, 140535241, 100382315, 63879655, 60229389,
   38327793, 27376995, 20076463, 12775931, 9125665, 5475399, 1825133, 1648185,
   1477245, 549395, 492415, 329637, 295449, 235455, 211035, 149835,
   134295, 109879, 98483, 78485, 70345, 49945, 47091, 44765,
   42207, 29967, 26859, 21405, 19185, 15697, 14069, 9989,
   8953, 7135, 6395, 4281, 3837, 1427, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1427, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   898722866195, 539233719717, 385166942655, 245106236235, 179744573239, 128388980885, 81702078745, 77033388531,
   49021247247, 35015176605, 25677796177, 16340415749, 11671725535, 7003035321, 2334345107, 2108028615,
   1889396355, 702676205, 629798785, 421605723, 377879271, 301146945, 269913765, 191638965,
   171763305, 140535241, 125959757, 100382315, 89971255, 63879655, 60229389, 57254435,
   53982753, 38327793, 34352661, 27376995, 24537615, 20076463, 17994251, 12775931,
   11450887, 9125665, 8179205, 5475399, 4907523, 1825133, 1648185, 1635841,
   1477245, 549395, 492415, 329637, 295449, 235455, 211035, 149835,
   134295, 109879, 98483, 78485, 70345, 49945, 47091, 44765,
   42207, 29967, 26859, 21405, 19185, 15697, 14069, 9989,
   8953, 7135, 6395, 4281, 3837, 1427, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1427 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1002718944535, 601631366721, 429736690515, 273468803055, 200543788907, 143245563505, 91156267685, 85947338103,
   54693760611, 39066971865, 28649112701, 18231253537, 13022323955, 7813394373, 2604464791, 2351959995,
   2108028615, 783986665, 702676205, 470391999, 421605723, 335994285, 301146945, 213814545,
   191638965, 156797333, 140535241, 111998095, 100382315, 71271515, 67198857, 63879655,
   60229389, 42762909, 38327793, 30544935, 27376995, 22399619, 20076463, 14254303,
   12775931, 10181645, 9125665, 6108987, 5475399, 2036329, 1825133, 1648185,
   1477245, 549395, 492415, 329637, 295449, 235455, 211035, 149835,
   134295, 109879, 98483, 78485, 70345, 49945, 47091, 44765,
   42207, 29967, 26859, 21405, 19185, 15697, 14069, 9989,
   8953, 7135, 6395, 4281, 3837, 1427, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1427 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a) &&
  decide (1795 ≤ d1) &&
  decide (2103314745 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1795) && decide (S - 1795 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 5) && decide (365 ≤ iv.2)) &&
  (List.range 150).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1794) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1427,1,false)] 1429 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1427, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1427 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1790 := p2_lt_1790_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2396 := p3_lt_2396_u2 hp2_1429 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1429 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1427 ≤ 1427 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1427) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1427 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1427 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1427 ^ 3 ≤ 1427 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1427 ^ 3 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1427 ^ 3 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1427 ^ 2 * 1429 * 1431 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1427 ^ 2))
        (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1427 ^ 2 * 1429 * 1431 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1427 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1427 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1795 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2103314745 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1795 ≤ t → t ≤ (∑ d ∈ A0, d) - 1795 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1795 := of_decide_eq_true hcond.1
    have hhi : S0 - 1795 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1795 (lifted interval) vs Δ < 1795 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1795 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1795 + p2 * 1795 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1429; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2103314745 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1795 + p3 * 1795 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1795 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1795 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 150 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1794: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1794 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 5 := of_decide_eq_true hcond.1
        have hhi : 365 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 5 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 365 := by clear * - hp2_1429 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1427,1,false)] 1429 2 (10^21) := boxC_u2.down

end Box1279x1427

namespace Box1279x1429

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1428 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1429 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1429 a1 * 1428 < 1429 ^ a1 * 1429 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1429) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1428 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1429 a1 * 1428)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1429 ^ a1 * 1429)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1429 * b2 * b3) := by ring

private lemma p2_lt_1788_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1788 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1788) (b3 := 1790) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1429 * 1788 * 1790 ≤
      2 * (1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155) <
      (2 * n) * ((1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155) := by
    calc s * ((1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155)
        = s * (1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1429 * 1788 * 1790) := hlt
      _ ≤ n * (2 * (1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1428 * (1788 - 1) * (1790 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2385_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1431 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2385 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1431) (b3 := 2385) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1429 * 1431 * 2385 ≤
      2 * (1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155) <
      (2 * n) * ((1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155) := by
    calc s * ((1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155)
        = s * (1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1429 * 1431 * 2385) := hlt
      _ ≤ n * (2 * (1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1428 * (1431 - 1) * (2385 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1429, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   703661035, 422196621, 301569015, 191907555, 140732207, 100523005, 63969185, 60313803,
   38381511, 27415365, 20104601, 12793837, 9138455, 5483073, 1827691, 1650495,
   1477245, 550165, 492415, 330099, 295449, 235785, 211035, 150045,
   134295, 110033, 98483, 78595, 70345, 50015, 47157, 44765,
   42207, 30009, 26859, 21435, 19185, 15719, 14069, 10003,
   8953, 7145, 6395, 4287, 3837, 1429, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1429, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   899982463765, 539989478259, 385706770185, 245449762845, 179996492753, 128568923395, 81816587615, 77141354037,
   49089952569, 35064251835, 25713784679, 16363317523, 11688083945, 7012850367, 2337616789, 2110983105,
   1889396355, 703661035, 629798785, 422196621, 377879271, 301569015, 269913765, 191907555,
   171763305, 140732207, 125959757, 100523005, 89971255, 63969185, 60313803, 57254435,
   53982753, 38381511, 34352661, 27415365, 24537615, 20104601, 17994251, 12793837,
   11450887, 9138455, 8179205, 5483073, 4907523, 1827691, 1650495, 1635841,
   1477245, 550165, 492415, 330099, 295449, 235785, 211035, 150045,
   134295, 110033, 98483, 78595, 70345, 50015, 47157, 44765,
   42207, 30009, 26859, 21435, 19185, 15719, 14069, 10003,
   8953, 7145, 6395, 4287, 3837, 1429, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1429 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1005531619015, 603318971409, 430942122435, 274235896095, 201106323803, 143647374145, 91411965365, 86188424487,
   54847179219, 39176556585, 28729474829, 18282393073, 13058852195, 7835311317, 2611770439, 2358557355,
   2110983105, 786185785, 703661035, 471711471, 422196621, 336936765, 301569015, 214414305,
   191907555, 157237157, 140732207, 112312255, 100523005, 71471435, 67387353, 63969185,
   60313803, 42882861, 38381511, 30630615, 27415365, 22462451, 20104601, 14294287,
   12793837, 10210205, 9138455, 6126123, 5483073, 2042041, 1827691, 1650495,
   1477245, 550165, 492415, 330099, 295449, 235785, 211035, 150045,
   134295, 110033, 98483, 78595, 70345, 50015, 47157, 44765,
   42207, 30009, 26859, 21435, 19185, 15719, 14069, 10003,
   8953, 7145, 6395, 4287, 3837, 1429, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1429 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a) &&
  decide (1795 ≤ d1) &&
  decide (2106258495 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1795) && decide (S - 1795 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 7) && decide (363 ≤ iv.2)) &&
  (List.range 150).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1794) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1429,1,false)] 1431 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1429, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1429 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1788 := p2_lt_1788_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2385 := p3_lt_2385_u2 hp2_1431 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1431 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1429 ≤ 1429 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1429) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1429 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1429 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1429 ^ 3 ≤ 1429 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1429 ^ 3 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1429 ^ 3 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1429 ^ 2 * 1431 * 1433 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1429 ^ 2))
        (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1429 ^ 2 * 1431 * 1433 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1429 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1429 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1795 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2106258495 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1795 ≤ t → t ≤ (∑ d ∈ A0, d) - 1795 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1795 := of_decide_eq_true hcond.1
    have hhi : S0 - 1795 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1795 (lifted interval) vs Δ < 1795 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1795 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1795 + p2 * 1795 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1431; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2106258495 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1795 + p3 * 1795 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1795 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1795 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 150 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1794: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1794 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 7 := of_decide_eq_true hcond.1
        have hhi : 363 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 7 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 363 := by clear * - hp2_1431 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1429,1,false)] 1431 2 (10^21) := boxC_u2.down

end Box1279x1429

namespace Box1279x1433

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1432 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1433 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1433 a1 * 1432 < 1433 ^ a1 * 1433 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1433) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1432 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1433 a1 * 1432)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1433 ^ a1 * 1433)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1433 * b2 * b3) := by ring

private lemma p2_lt_1785_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1785 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1785) (b3 := 1787) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1433 * 1785 * 1787 ≤
      2 * (1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155) <
      (2 * n) * ((1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155) := by
    calc s * ((1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155)
        = s * (1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1433 * 1785 * 1787) := hlt
      _ ≤ n * (2 * (1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1432 * (1785 - 1) * (1787 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2363_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1435 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2363 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1435) (b3 := 2363) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1433 * 1435 * 2363 ≤
      2 * (1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155) <
      (2 * n) * ((1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155) := by
    calc s * ((1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155)
        = s * (1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1433 * 1435 * 2363) := hlt
      _ ≤ n * (2 * (1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1432 * (1435 - 1) * (2363 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1433, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   705630695, 423378417, 302413155, 192444735, 141126139, 100804385, 64148245, 60482631,
   38488947, 27492105, 20160877, 12829649, 9164035, 5498421, 1832807, 1655115,
   1477245, 551705, 492415, 331023, 295449, 236445, 211035, 150465,
   134295, 110341, 98483, 78815, 70345, 50155, 47289, 44765,
   42207, 30093, 26859, 21495, 19185, 15763, 14069, 10031,
   8953, 7165, 6395, 4299, 3837, 1433, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1433, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   902501658905, 541500995343, 386786425245, 246136816065, 180500331781, 128928808415, 82045605355, 77357285049,
   49227363213, 35162402295, 25785761683, 16409121071, 11720800765, 7032480459, 2344160153, 2116892085,
   1889396355, 705630695, 629798785, 423378417, 377879271, 302413155, 269913765, 192444735,
   171763305, 141126139, 125959757, 100804385, 89971255, 64148245, 60482631, 57254435,
   53982753, 38488947, 34352661, 27492105, 24537615, 20160877, 17994251, 12829649,
   11450887, 9164035, 8179205, 5498421, 4907523, 1832807, 1655115, 1635841,
   1477245, 551705, 492415, 331023, 295449, 236445, 211035, 150465,
   134295, 110341, 98483, 78815, 70345, 50155, 47289, 44765,
   42207, 30093, 26859, 21495, 19185, 15763, 14069, 10031,
   8953, 7165, 6395, 4299, 3837, 1433, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1433 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1011168785935, 606701271561, 433358051115, 275773305255, 202233757187, 144452683705, 91924435085, 86671610223,
   55154661051, 39396186465, 28890536741, 18384887017, 13132062155, 7879237293, 2626412431, 2371779795,
   2116892085, 790593265, 705630695, 474355959, 423378417, 338825685, 302413155, 215616345,
   192444735, 158118653, 141126139, 112941895, 100804385, 71872115, 67765137, 64148245,
   60482631, 43123269, 38488947, 30802335, 27492105, 22588379, 20160877, 14374423,
   12829649, 10267445, 9164035, 6160467, 5498421, 2053489, 1832807, 1655115,
   1477245, 551705, 492415, 331023, 295449, 236445, 211035, 150465,
   134295, 110341, 98483, 78815, 70345, 50155, 47289, 44765,
   42207, 30093, 26859, 21495, 19185, 15763, 14069, 10031,
   8953, 7165, 6395, 4299, 3837, 1433, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1433 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a) &&
  decide (1795 ≤ d1) &&
  decide (2112145995 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1795) && decide (S - 1795 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 10) && decide (359 ≤ iv.2)) &&
  (List.range 150).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1794) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1433,1,false)] 1435 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1433, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1433 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1785 := p2_lt_1785_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2363 := p3_lt_2363_u2 hp2_1435 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1435 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1433 ≤ 1433 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1433) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1433 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1433 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1433 ^ 3 ≤ 1433 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1433 ^ 3 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1433 ^ 3 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1433 ^ 2 * 1435 * 1437 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1433 ^ 2))
        (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1433 ^ 2 * 1435 * 1437 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1433 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1433 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1795 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2112145995 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1795 ≤ t → t ≤ (∑ d ∈ A0, d) - 1795 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1795 := of_decide_eq_true hcond.1
    have hhi : S0 - 1795 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1795 (lifted interval) vs Δ < 1795 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1795 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1795 + p2 * 1795 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1435; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2112145995 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1795 + p3 * 1795 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1795 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1795 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 150 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1794: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1794 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 10 := of_decide_eq_true hcond.1
        have hhi : 359 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 10 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 359 := by clear * - hp2_1435 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1433,1,false)] 1435 2 (10^21) := boxC_u2.down

end Box1279x1433

namespace Box1279x1439

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1438 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1439 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1439 a1 * 1438 < 1439 ^ a1 * 1439 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1439) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1438 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1439 a1 * 1438)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1439 ^ a1 * 1439)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1439 * b2 * b3) := by ring

private lemma p2_lt_1780_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1780 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1780) (b3 := 1782) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1439 * 1780 * 1782 ≤
      2 * (1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155) <
      (2 * n) * ((1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155) := by
    calc s * ((1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155)
        = s * (1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1439 * 1780 * 1782) := hlt
      _ ≤ n * (2 * (1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1438 * (1780 - 1) * (1782 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2331_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1441 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2331 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1441) (b3 := 2331) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1439 * 1441 * 2331 ≤
      2 * (1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155) <
      (2 * n) * ((1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155) := by
    calc s * ((1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155)
        = s * (1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1439 * 1441 * 2331) := hlt
      _ ≤ n * (2 * (1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1438 * (1441 - 1) * (2331 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1439, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   708585185, 425151111, 303679365, 193250505, 141717037, 101226455, 64416835, 60735873,
   38650101, 27607215, 20245291, 12883367, 9202405, 5521443, 1840481, 1662045,
   1477245, 554015, 492415, 332409, 295449, 237435, 211035, 151095,
   134295, 110803, 98483, 79145, 70345, 50365, 47487, 44765,
   42207, 30219, 26859, 21585, 19185, 15829, 14069, 10073,
   8953, 7195, 6395, 4317, 3837, 1439, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1439, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   906280451615, 543768270969, 388405907835, 247167395895, 181256090323, 129468635945, 82389131965, 77681181567,
   49433479179, 35309627985, 25893727189, 16477826393, 11769875995, 7061925597, 2353975199, 2125755555,
   1889396355, 708585185, 629798785, 425151111, 377879271, 303679365, 269913765, 193250505,
   171763305, 141717037, 125959757, 101226455, 89971255, 64416835, 60735873, 57254435,
   53982753, 38650101, 34352661, 27607215, 24537615, 20245291, 17994251, 12883367,
   11450887, 9202405, 8179205, 5521443, 4907523, 1840481, 1662045, 1635841,
   1477245, 554015, 492415, 332409, 295449, 237435, 211035, 151095,
   134295, 110803, 98483, 79145, 70345, 50365, 47487, 44765,
   42207, 30219, 26859, 21585, 19185, 15829, 14069, 10073,
   8953, 7195, 6395, 4317, 3837, 1439, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1439 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1019654081215, 611792448729, 436994606235, 278087476695, 203930816243, 145664868745, 92695825565, 87398921247,
   55617495339, 39726782385, 29132973749, 18539165113, 13242260795, 7945356477, 2648452159, 2391682755,
   2125755555, 797227585, 708585185, 478336551, 425151111, 341668965, 303679365, 217425705,
   193250505, 159445517, 141717037, 113889655, 101226455, 72475235, 68333793, 64416835,
   60735873, 43485141, 38650101, 31060815, 27607215, 22777931, 20245291, 14495047,
   12883367, 10353605, 9202405, 6212163, 5521443, 2070721, 1840481, 1662045,
   1477245, 554015, 492415, 332409, 295449, 237435, 211035, 151095,
   134295, 110803, 98483, 79145, 70345, 50365, 47487, 44765,
   42207, 30219, 26859, 21585, 19185, 15829, 14069, 10073,
   8953, 7195, 6395, 4317, 3837, 1439, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1439 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a) &&
  decide (1783 ≤ d1) &&
  decide (2120977245 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1783) && decide (S - 1783 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (341 ≤ iv.2)) &&
  (List.range 149).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1782) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1439,1,false)] 1441 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1439, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1439 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1780 := p2_lt_1780_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2331 := p3_lt_2331_u2 hp2_1441 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1441 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1439 ≤ 1439 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1439) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1439 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1439 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1439 ^ 3 ≤ 1439 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1439 ^ 3 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1439 ^ 3 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1439 ^ 2 * 1441 * 1443 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1439 ^ 2))
        (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1439 ^ 2 * 1441 * 1443 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1439 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1439 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1783 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2120977245 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1783 ≤ t → t ≤ (∑ d ∈ A0, d) - 1783 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1783 := of_decide_eq_true hcond.1
    have hhi : S0 - 1783 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1783 (lifted interval) vs Δ < 1783 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1783 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1783 + p2 * 1783 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1441; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2120977245 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1783 + p3 * 1783 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1783 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1783 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 149 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1782: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1782 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
        have hhi : 341 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 3 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 341 := by clear * - hp2_1441 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1439,1,false)] 1441 2 (10^21) := boxC_u2.down

end Box1279x1439

namespace Box1279x1447

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1446 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1447 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1447 a1 * 1446 < 1447 ^ a1 * 1447 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1447) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1446 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1447 a1 * 1446)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1447 ^ a1 * 1447)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1447 * b2 * b3) := by ring

private lemma p2_lt_1774_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1774 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1774) (b3 := 1776) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1447 * 1774 * 1776 ≤
      2 * (1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155) <
      (2 * n) * ((1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155) := by
    calc s * ((1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155)
        = s * (1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1447 * 1774 * 1776) := hlt
      _ ≤ n * (2 * (1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1446 * (1774 - 1) * (1776 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2290_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1449 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2290 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1449) (b3 := 2290) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1447 * 1449 * 2290 ≤
      2 * (1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155) <
      (2 * n) * ((1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155) := by
    calc s * ((1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155)
        = s * (1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1447 * 1449 * 2290) := hlt
      _ ≤ n * (2 * (1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1446 * (1449 - 1) * (2290 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1279 * 1447, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   712524505, 427514703, 305367645, 194324865, 142504901, 101789215, 64774955, 61073529,
   38864973, 27760695, 20357843, 12954991, 9253565, 5552139, 1850713, 1671285,
   1477245, 557095, 492415, 334257, 295449, 238755, 211035, 151935,
   134295, 111419, 98483, 79585, 70345, 50645, 47751, 44765,
   42207, 30387, 26859, 21705, 19185, 15917, 14069, 10129,
   8953, 7235, 6395, 4341, 3837, 1447, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1447, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   911318841895, 546791305137, 390565217955, 248541502335, 182263768379, 130188405985, 82847167445, 78113043591,
   49708300467, 35505928905, 26037681197, 16569433489, 11835309635, 7101185781, 2367061927, 2137573515,
   1889396355, 712524505, 629798785, 427514703, 377879271, 305367645, 269913765, 194324865,
   171763305, 142504901, 125959757, 101789215, 89971255, 64774955, 61073529, 57254435,
   53982753, 38864973, 34352661, 27760695, 24537615, 20357843, 17994251, 12954991,
   11450887, 9253565, 8179205, 5552139, 4907523, 1850713, 1671285, 1635841,
   1477245, 557095, 492415, 334257, 295449, 238755, 211035, 151935,
   134295, 111419, 98483, 79585, 70345, 50645, 47751, 44765,
   42207, 30387, 26859, 21705, 19185, 15917, 14069, 10129,
   8953, 7235, 6395, 4341, 3837, 1447, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1447 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1031022958735, 618613775241, 441866982315, 281188079655, 206204591747, 147288994105, 93729359885, 88373396463,
   56237615931, 40169725665, 29457798821, 18745871977, 13389908555, 8033945133, 2677981711, 2418349395,
   2137573515, 806116465, 712524505, 483669879, 427514703, 345478485, 305367645, 219849945,
   194324865, 161223293, 142504901, 115159495, 101789215, 73283315, 69095697, 64774955,
   61073529, 43969989, 38864973, 31407135, 27760695, 23031899, 20357843, 14656663,
   12954991, 10469045, 9253565, 6281427, 5552139, 2093809, 1850713, 1671285,
   1477245, 557095, 492415, 334257, 295449, 238755, 211035, 151935,
   134295, 111419, 98483, 79585, 70345, 50645, 47751, 44765,
   42207, 30387, 26859, 21705, 19185, 15917, 14069, 10129,
   8953, 7235, 6395, 4341, 3837, 1447, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1447 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a) &&
  decide (1783 ≤ d1) &&
  decide (2132752245 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1783) && decide (S - 1783 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 9) && decide (333 ≤ iv.2)) &&
  (List.range 149).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1782) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1447,1,false)] 1449 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1447, a1)]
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
  have hn_eq : n = 1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1447 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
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
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1774 := p2_lt_1774_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2290 := p3_lt_2290_u2 hp2_1449 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1449 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1447 ≤ 1447 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1447) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1447 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1447 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1447 ^ 3 ≤ 1447 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1447 ^ 3 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1447 ^ 3 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1447 ^ 2 * 1449 * 1451 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1447 ^ 2))
        (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1447 ^ 2 * 1449 * 1451 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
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
  set d1 := 1155 * 1279 ^ e * 1447 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1447 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1783 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2132752245 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1783 ≤ t → t ≤ (∑ d ∈ A0, d) - 1783 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1783 := of_decide_eq_true hcond.1
    have hhi : S0 - 1783 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1783 (lifted interval) vs Δ < 1783 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1783 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1783 + p2 * 1783 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1449; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2132752245 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1783 + p3 * 1783 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1783 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1783 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 149 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1782: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1782 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 9 := of_decide_eq_true hcond.1
        have hhi : 333 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 9 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 333 := by clear * - hp2_1449 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1447,1,false)] 1449 2 (10^21) := boxC_u2.down

end Box1279x1447

namespace Box1279x1451

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1450 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1451 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1451 a1 * 1450 < 1451 ^ a1 * 1451 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1451) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1450 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1451 a1 * 1450)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1451 ^ a1 * 1451)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1451 * b2 * b3) := by ring

private lemma p2_lt_1771_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1771 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1771) (b3 := 1773) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1451 * 1771 * 1773 ≤
      2 * (1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155) <
      (2 * n) * ((1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155) := by
    calc s * ((1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155)
        = s * (1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1451 * 1771 * 1773) := hlt
      _ ≤ n * (2 * (1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1450 * (1771 - 1) * (1773 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2270_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1453 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2270 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1453) (b3 := 2270) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1451 * 1453 * 2270 ≤
      2 * (1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155) <
      (2 * n) * ((1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155) := by
    calc s * ((1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155)
        = s * (1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1451 * 1453 * 2270) := hlt
      _ ≤ n * (2 * (1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1450 * (1453 - 1) * (2270 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1453 ≤ p2) (hp3 : 1453 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1452 < p2 ^ a2 * 1453 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1453) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1452 < p3 ^ a3 * 1453 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1453) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1452 * 1452) <
      (p2 ^ a2 * p3 ^ a3) * (1453 * 1453) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1452 * 1452)
        = (sigmaPE_u2 p2 a2 * 1452) * (sigmaPE_u2 p3 a3 * 1452) := by ring
      _ < (p2 ^ a2 * 1453) * (p3 ^ a3 * 1453) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1453 * 1453) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1453 * 1453) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1452 * 1452) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1453 * 1453)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1452 * 1452)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1452 * 1452) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1279 * 1451, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   714494165, 428696499, 306211785, 194862045, 142898833, 102070595, 64954015, 61242357,
   38972409, 27837435, 20414119, 12990803, 9279145, 5567487, 1855829, 1675905,
   1477245, 558635, 492415, 335181, 295449, 239415, 211035, 152355,
   134295, 111727, 98483, 79805, 70345, 50785, 47883, 44765,
   42207, 30471, 26859, 21765, 19185, 15961, 14069, 10157,
   8953, 7255, 6395, 4353, 3837, 1451, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1451, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   913838037035, 548302822221, 391644873015, 249228555555, 182767607407, 130548291005, 83076185185, 78328974603,
   49845711111, 35604079365, 26109658201, 16615237037, 11868026455, 7120815873, 2373605291, 2143482495,
   1889396355, 714494165, 629798785, 428696499, 377879271, 306211785, 269913765, 194862045,
   171763305, 142898833, 125959757, 102070595, 89971255, 64954015, 61242357, 57254435,
   53982753, 38972409, 34352661, 27837435, 24537615, 20414119, 17994251, 12990803,
   11450887, 9279145, 8179205, 5567487, 4907523, 1855829, 1675905, 1635841,
   1477245, 558635, 492415, 335181, 295449, 239415, 211035, 152355,
   134295, 111727, 98483, 79805, 70345, 50785, 47883, 44765,
   42207, 30471, 26859, 21765, 19185, 15961, 14069, 10157,
   8953, 7255, 6395, 4353, 3837, 1451, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1451 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1036731033415, 622038620049, 444313300035, 282744827295, 207346206683, 148104433345, 94248275765, 88862660007,
   56548965459, 40392118185, 29620886669, 18849655153, 13464039395, 8078423637, 2692807879, 2431738155,
   2143482495, 810579385, 714494165, 486347631, 428696499, 347391165, 306211785, 221067105,
   194862045, 162115877, 142898833, 115797055, 102070595, 73689035, 69478233, 64954015,
   61242357, 44213421, 38972409, 31581015, 27837435, 23159411, 20414119, 14737807,
   12990803, 10527005, 9279145, 6316203, 5567487, 2105401, 1855829, 1675905,
   1477245, 558635, 492415, 335181, 295449, 239415, 211035, 152355,
   134295, 111727, 98483, 79805, 70345, 50785, 47883, 44765,
   42207, 30471, 26859, 21765, 19185, 15961, 14069, 10157,
   8953, 7255, 6395, 4353, 3837, 1451, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1451 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a) &&
  decide (1783 ≤ d1) &&
  decide (2138639745 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1783) && decide (S - 1783 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (329 ≤ iv.2)) &&
  (List.range 149).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1782) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1451,1,false)] 1453 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1451, a1)]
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
  rcases hys with ⟨hp2_1453, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1451 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
    have h2 := pow_pos (by decide : 0 < 1451) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1455 : 1455 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1771 := p2_lt_1771_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2270 := p3_lt_2270_u2 hp2_1453 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1453 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1451 ≤ 1451 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1451) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1451 * 1453 * 1455 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1451 * 1453 * 1455 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1451 ^ 3 ≤ 1451 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1451 ^ 3 * 1453 * 1455 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1451 ^ 3 * 1453 * 1455 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1451 ^ 2 * 1453 * 1455 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1451 ^ 2))
        (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1451 ^ 2 * 1453 * 1455 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
        (Odd.pow (by decide : Odd 1451))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1279 ^ e * 1451 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1451 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1783 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2138639745 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1783 ≤ t → t ≤ (∑ d ∈ A0, d) - 1783 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1783 := of_decide_eq_true hcond.1
    have hhi : S0 - 1783 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1453 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1453
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1783 (lifted interval) vs Δ < 1783 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1783 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1783 + p2 * 1783 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1453; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2138639745 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1783 + p3 * 1783 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1455; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1783 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1783 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 149 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1782: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1782 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
        have hhi : 329 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 12 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 329 := by clear * - hp2_1453 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1451,1,false)] 1453 2 (10^21) := boxC_u2.down

end Box1279x1451

namespace Box1279x1453

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1278 * 1452 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1279 * 1453 * b2 * b3) := by
  have hA : sigmaPE_u2 1279 e * 1278 < 1279 ^ e * 1279 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1279) (by decide) le_rfl e
  have hB : sigmaPE_u2 1453 a1 * 1452 < 1453 ^ a1 * 1453 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1453) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1278 * 1452 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1279 e * 1278) * (sigmaPE_u2 1453 a1 * 1452)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1279 ^ e * 1279) * (1453 ^ a1 * 1453)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1279 * 1453 * b2 * b3) := by ring

private lemma p2_lt_1770_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1770 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1770) (b3 := 1772) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1279 * 1453 * 1770 * 1772 ≤
      2 * (1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155) <
      (2 * n) * ((1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155) := by
    calc s * ((1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155)
        = s * (1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1453 * 1770 * 1772) := hlt
      _ ≤ n * (2 * (1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1452 * (1770 - 1) * (1772 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2260_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1455 ≤ p2)
    (hAb : 2 * (1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2260 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1455) (b3 := 2260) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1279 * 1453 * 1455 * 2260 ≤
      2 * (1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155 := by norm_num
  set n := 1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155) <
      (2 * n) * ((1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155) := by
    calc s * ((1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155)
        = s * (1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155 := by ring
      _ < n * (2304 * 1279 * 1453 * 1455 * 2260) := hlt
      _ ≤ n * (2 * (1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1278 * 1452 * (1455 - 1) * (2260 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two_u2 {p2 a2 p3 a3 : ℕ} (hp2 : 1455 ≤ p2) (hp3 : 1455 ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * 1454 < p2 ^ a2 * 1455 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1455) (by decide) hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * 1454 < p3 ^ a3 * 1455 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1455) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1454 * 1454) <
      (p2 ^ a2 * p3 ^ a3) * (1455 * 1455) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * (1454 * 1454)
        = (sigmaPE_u2 p2 a2 * 1454) * (sigmaPE_u2 p3 a3 * 1454) := by ring
      _ < (p2 ^ a2 * 1455) * (p3 ^ a3 * 1455) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1455 * 1455) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1455 * 1455) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1454 * 1454) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1455 * 1455)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1454 * 1454)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1454 * 1454) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/-- Proper divisors of 1155 * 1279 * 1453, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   715478995, 429287397, 306633855, 195130635, 143095799, 102211285, 65043545, 61326771,
   39026127, 27875805, 20442257, 13008709, 9291935, 5575161, 1858387, 1678215,
   1477245, 559405, 492415, 335643, 295449, 239745, 211035, 152565,
   134295, 111881, 98483, 79915, 70345, 50855, 47949, 44765,
   42207, 30513, 26859, 21795, 19185, 15983, 14069, 10171,
   8953, 7265, 6395, 4359, 3837, 1453, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 ^ 2 * 1453, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   915097634605, 549058580763, 392184700545, 249572082165, 183019526921, 130728233515, 83190694055, 78436940109,
   49914416433, 35653154595, 26145646703, 16638138811, 11884384865, 7130630919, 2376876973, 2146436985,
   1889396355, 715478995, 629798785, 429287397, 377879271, 306633855, 269913765, 195130635,
   171763305, 143095799, 125959757, 102211285, 89971255, 65043545, 61326771, 57254435,
   53982753, 39026127, 34352661, 27875805, 24537615, 20442257, 17994251, 13008709,
   11450887, 9291935, 8179205, 5575161, 4907523, 1858387, 1678215, 1635841,
   1477245, 559405, 492415, 335643, 295449, 239745, 211035, 152565,
   134295, 111881, 98483, 79915, 70345, 50855, 47949, 44765,
   42207, 30513, 26859, 21795, 19185, 15983, 14069, 10171,
   8953, 7265, 6395, 4359, 3837, 1453, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1279 * 1453 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1039590979735, 623754587841, 445538991315, 283524812655, 207918195947, 148512997105, 94508270885, 89107798263,
   56704962531, 40503544665, 29702599421, 18901654177, 13501181555, 8100708933, 2700236311, 2438446395,
   2146436985, 812815465, 715478995, 487689279, 429287397, 348349485, 306633855, 221676945,
   195130635, 162563093, 143095799, 116116495, 102211285, 73892315, 69669897, 65043545,
   61326771, 44335389, 39026127, 31668135, 27875805, 23223299, 20442257, 14778463,
   13008709, 10556045, 9291935, 6333627, 5575161, 2111209, 1858387, 1678215,
   1477245, 559405, 492415, 335643, 295449, 239745, 211035, 152565,
   134295, 111881, 98483, 79915, 70345, 50855, 47949, 44765,
   42207, 30513, 26859, 21795, 19185, 15983, 14069, 10171,
   8953, 7265, 6395, 4359, 3837, 1453, 1279, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1279 ^ e * 1453 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a) &&
  decide (1783 ≤ d1) &&
  decide (2141583495 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1783) && decide (S - 1783 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 13) && decide (327 ≤ iv.2)) &&
  (List.range 149).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1782) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1453,1,false)] 1455 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1279, e), (1453, a1)]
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
  rcases hys with ⟨hp2_1455, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1279 e * (sigmaPE_u2 1453 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1279) e
    have h2 := pow_pos (by decide : 0 < 1453) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1457 : 1457 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1279 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1770 := p2_lt_1770_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2260 := p3_lt_2260_u2 hp2_1455 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1455 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1279 ≤ 1279 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) he_lo
  have hB_le_pow : 1453 ≤ 1453 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1453) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1279 ^ 3 ≤ 1279 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 ^ 3 * 1453 * 1455 * 1457 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 3 * 1453 * 1455 * 1457 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1453 ^ 3 ≤ 1453 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1279 * 1453 ^ 3 * 1455 * 1457 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 * 1453 ^ 3 * 1455 * 1457 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1279 ^ 2 * 1453 ^ 2 * 1455 * 1457 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1279 ^ 2 * 1453 ^ 2))
        (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1279 ^ 2 * 1453 ^ 2 * 1455 * 1457 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1279))).mul
        (Odd.pow (by decide : Odd 1453))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  set d1 := 1155 * 1279 ^ e * 1453 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1279 e * sigmaPE_u2 1453 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1783 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2141583495 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1783 ≤ t → t ≤ (∑ d ∈ A0, d) - 1783 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1783 := of_decide_eq_true hcond.1
    have hhi : S0 - 1783 ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → 1455 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_1455
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 1783 (lifted interval) vs Δ < 1783 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1783 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1783 + p2 * 1783 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1455; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2141583495 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1783 + p3 * 1783 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp3_1457; omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1783 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1783 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 149 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1782: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1782 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 13 := of_decide_eq_true hcond.1
        have hhi : 327 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 13 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 327 := by clear * - hp2_1455 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1453,1,false)] 1455 2 (10^21) := boxC_u2.down

end Box1279x1453

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma link_u2
    (h1399 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1399,1,false)] 1401 2 (10^21))
    (h1409 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1409,1,false)] 1411 2 (10^21))
    (h1423 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1423,1,false)] 1425 2 (10^21))
    (h1427 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1427,1,false)] 1429 2 (10^21))
    (h1429 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1429,1,false)] 1431 2 (10^21))
    (h1433 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1433,1,false)] 1435 2 (10^21))
    (h1439 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1439,1,false)] 1441 2 (10^21))
    (h1447 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1447,1,false)] 1449 2 (10^21))
    (h1451 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1451,1,false)] 1453 2 (10^21))
    (h1453 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1453,1,false)] 1455 2 (10^21))
    (hrest3 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1455 3 (10^21)) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1383 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1455 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433 ∨ q = 1439 ∨ q = 1447 ∨ q = 1451 ∨ q = 1453 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 691 ≤ k := by omega
    have hk2 : k ≤ 726 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have key := h1451 (xs ++ [(1451, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1451 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1453 (xs ++ [(1453, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1453 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Link1279

private theorem h_1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1.H1 := by
  intro hrest
  exact Erdos470Link1279.link_u2 Erdos470Link1279.Box1279x1399.box_u2 Erdos470Link1279.Box1279x1409.box_u2 Erdos470Link1279.Box1279x1423.box_u2 Erdos470Link1279.Box1279x1427.box_u2 Erdos470Link1279.Box1279x1429.box_u2 Erdos470Link1279.Box1279x1433.box_u2 Erdos470Link1279.Box1279x1439.box_u2 Erdos470Link1279.Box1279x1447.box_u2 Erdos470Link1279.Box1279x1451.box_u2 Erdos470Link1279.Box1279x1453.box_u2 hrest

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R2.H3.R1.H4.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R2.H3.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the single slot after the prefix 3, 5, 7, 11, 1279, with the next tail prime at least 1455.
-- Thanks: the pure-ℕ sigmaPE_u4 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs of sibling steps (pull requests 235310 and 235023); the box method
-- (certificate search) is also bdolan02's.

/-!
n = 1155 · 1279^e · q1^b1 · q2^b2 · q3^b3 with 1455 ≤ q1 < q2 < q3.
If q1 ≥ 1649, the abundancy bound fails, so n is not abundant.
Otherwise q1 is a prime in [1455, 1649) and the two-prime box (1279, q1) closes it: abundance caps the last
two primes, n < 10^21 bounds the exponents, and interval lists of proper divisors cover σ(n) - 2n,
so n is pseudoperfect, not weird. All box data is checked by one kernel computation; the divisor lists
are generated and validated inside it.
-/

namespace Erdos470Single1279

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

private def ok1459C_u4 : PLift (certOK_u4 1279 [1459, 1765, 2232, 1771, 1770, 6, 309, 148, 2150414745] = true) := ⟨by decide +kernel⟩
private lemma ok1459_u4 : certOK_u4 1279 [1459, 1765, 2232, 1771, 1770, 6, 309, 148, 2150414745] = true := ok1459C_u4.down

private def ok1471C_u4 : PLift (certOK_u4 1279 [1471, 1757, 2177, 1771, 1770, 14, 297, 148, 2168077245] = true) := ⟨by decide +kernel⟩
private lemma ok1471_u4 : certOK_u4 1279 [1471, 1757, 2177, 1771, 1770, 14, 297, 148, 2168077245] = true := ok1471C_u4.down

private def ok1481C_u4 : PLift (certOK_u4 1279 [1481, 1750, 2135, 1759, 1758, 9, 275, 147, 2182795995] = true) := ⟨by decide +kernel⟩
private lemma ok1481_u4 : certOK_u4 1279 [1481, 1750, 2135, 1759, 1758, 9, 275, 147, 2182795995] = true := ok1481C_u4.down

private def ok1483C_u4 : PLift (certOK_u4 1279 [1483, 1748, 2127, 1759, 1758, 11, 273, 147, 2185739745] = true) := ⟨by decide +kernel⟩
private lemma ok1483_u4 : certOK_u4 1279 [1483, 1748, 2127, 1759, 1758, 11, 273, 147, 2185739745] = true := ok1483C_u4.down

private def ok1487C_u4 : PLift (certOK_u4 1279 [1487, 1745, 2110, 1759, 1758, 14, 269, 147, 2191627245] = true) := ⟨by decide +kernel⟩
private lemma ok1487_u4 : certOK_u4 1279 [1487, 1745, 2110, 1759, 1758, 14, 269, 147, 2191627245] = true := ok1487C_u4.down

private def ok1489C_u4 : PLift (certOK_u4 1279 [1489, 1744, 2102, 1747, 1746, 3, 255, 146, 2194570995] = true) := ⟨by decide +kernel⟩
private lemma ok1489_u4 : certOK_u4 1279 [1489, 1744, 2102, 1747, 1746, 3, 255, 146, 2194570995] = true := ok1489C_u4.down

private def ok1493C_u4 : PLift (certOK_u4 1279 [1493, 1741, 2087, 1747, 1746, 6, 251, 146, 2200458495] = true) := ⟨by decide +kernel⟩
private lemma ok1493_u4 : certOK_u4 1279 [1493, 1741, 2087, 1747, 1746, 6, 251, 146, 2200458495] = true := ok1493C_u4.down

private def ok1499C_u4 : PLift (certOK_u4 1279 [1499, 1737, 2064, 1747, 1746, 10, 245, 146, 2209289745] = true) := ⟨by decide +kernel⟩
private lemma ok1499_u4 : certOK_u4 1279 [1499, 1737, 2064, 1747, 1746, 10, 245, 146, 2209289745] = true := ok1499C_u4.down

private def ok1511C_u4 : PLift (certOK_u4 1279 [1511, 1729, 2019, 1735, 1734, 6, 221, 145, 2226952245] = true) := ⟨by decide +kernel⟩
private lemma ok1511_u4 : certOK_u4 1279 [1511, 1729, 2019, 1735, 1734, 6, 221, 145, 2226952245] = true := ok1511C_u4.down

private def ok1523C_u4 : PLift (certOK_u4 1279 [1523, 1721, 1978, 1735, 1734, 14, 209, 145, 2244614745] = true) := ⟨by decide +kernel⟩
private lemma ok1523_u4 : certOK_u4 1279 [1523, 1721, 1978, 1735, 1734, 14, 209, 145, 2244614745] = true := ok1523C_u4.down

private def ok1531C_u4 : PLift (certOK_u4 1279 [1531, 1716, 1951, 1723, 1722, 7, 189, 144, 2256389745] = true) := ⟨by decide +kernel⟩
private lemma ok1531_u4 : certOK_u4 1279 [1531, 1716, 1951, 1723, 1722, 7, 189, 144, 2256389745] = true := ok1531C_u4.down

private def ok1543C_u4 : PLift (certOK_u4 1279 [1543, 1709, 1914, 1723, 1722, 14, 177, 144, 2274052245] = true) := ⟨by decide +kernel⟩
private lemma ok1543_u4 : certOK_u4 1279 [1543, 1709, 1914, 1723, 1722, 14, 177, 144, 2274052245] = true := ok1543C_u4.down

private def ok1549C_u4 : PLift (certOK_u4 1279 [1549, 1705, 1895, 1711, 1710, 6, 159, 143, 2282883495] = true) := ⟨by decide +kernel⟩
private lemma ok1549_u4 : certOK_u4 1279 [1549, 1705, 1895, 1711, 1710, 6, 159, 143, 2282883495] = true := ok1549C_u4.down

private def ok1553C_u4 : PLift (certOK_u4 1279 [1553, 1703, 1884, 1711, 1710, 8, 155, 143, 2288770995] = true) := ⟨by decide +kernel⟩
private lemma ok1553_u4 : certOK_u4 1279 [1553, 1703, 1884, 1711, 1710, 8, 155, 143, 2288770995] = true := ok1553C_u4.down

private def ok1559C_u4 : PLift (certOK_u4 1279 [1559, 1699, 1866, 1711, 1710, 12, 149, 143, 2297602245] = true) := ⟨by decide +kernel⟩
private lemma ok1559_u4 : certOK_u4 1279 [1559, 1699, 1866, 1711, 1710, 12, 149, 143, 2297602245] = true := ok1559C_u4.down

private def ok1567C_u4 : PLift (certOK_u4 1279 [1567, 1695, 1844, 1699, 1698, 4, 129, 142, 2309377245] = true) := ⟨by decide +kernel⟩
private lemma ok1567_u4 : certOK_u4 1279 [1567, 1695, 1844, 1699, 1698, 4, 129, 142, 2309377245] = true := ok1567C_u4.down

private def ok1571C_u4 : PLift (certOK_u4 1279 [1571, 1692, 1833, 1699, 1698, 7, 125, 142, 2315264745] = true) := ⟨by decide +kernel⟩
private lemma ok1571_u4 : certOK_u4 1279 [1571, 1692, 1833, 1699, 1698, 7, 125, 142, 2315264745] = true := ok1571C_u4.down

private def ok1579C_u4 : PLift (certOK_u4 1279 [1579, 1688, 1811, 1699, 1698, 11, 117, 142, 2327039745] = true) := ⟨by decide +kernel⟩
private lemma ok1579_u4 : certOK_u4 1279 [1579, 1688, 1811, 1699, 1698, 11, 117, 142, 2327039745] = true := ok1579C_u4.down

private def ok1583C_u4 : PLift (certOK_u4 1279 [1583, 1685, 1801, 1699, 1698, 14, 113, 142, 2332927245] = true) := ⟨by decide +kernel⟩
private lemma ok1583_u4 : certOK_u4 1279 [1583, 1685, 1801, 1699, 1698, 14, 113, 142, 2332927245] = true := ok1583C_u4.down

private def ok1597C_u4 : PLift (certOK_u4 1279 [1597, 1678, 1766, 1687, 1686, 9, 87, 141, 2353533495] = true) := ⟨by decide +kernel⟩
private lemma ok1597_u4 : certOK_u4 1279 [1597, 1678, 1766, 1687, 1686, 9, 87, 141, 2353533495] = true := ok1597C_u4.down

private def ok1601C_u4 : PLift (certOK_u4 1279 [1601, 1675, 1756, 1687, 1686, 12, 83, 141, 2359420995] = true) := ⟨by decide +kernel⟩
private lemma ok1601_u4 : certOK_u4 1279 [1601, 1675, 1756, 1687, 1686, 12, 83, 141, 2359420995] = true := ok1601C_u4.down

private def ok1607C_u4 : PLift (certOK_u4 1279 [1607, 1672, 1742, 1675, 1674, 3, 65, 140, 2368252245] = true) := ⟨by decide +kernel⟩
private lemma ok1607_u4 : certOK_u4 1279 [1607, 1672, 1742, 1675, 1674, 3, 65, 140, 2368252245] = true := ok1607C_u4.down

private def ok1609C_u4 : PLift (certOK_u4 1279 [1609, 1671, 1737, 1675, 1674, 4, 63, 140, 2371195995] = true) := ⟨by decide +kernel⟩
private lemma ok1609_u4 : certOK_u4 1279 [1609, 1671, 1737, 1675, 1674, 4, 63, 140, 2371195995] = true := ok1609C_u4.down

private def ok1613C_u4 : PLift (certOK_u4 1279 [1613, 1669, 1728, 1675, 1674, 6, 59, 140, 2377083495] = true) := ⟨by decide +kernel⟩
private lemma ok1613_u4 : certOK_u4 1279 [1613, 1669, 1728, 1675, 1674, 6, 59, 140, 2377083495] = true := ok1613C_u4.down

private def ok1619C_u4 : PLift (certOK_u4 1279 [1619, 1666, 1714, 1675, 1674, 9, 53, 140, 2385914745] = true) := ⟨by decide +kernel⟩
private lemma ok1619_u4 : certOK_u4 1279 [1619, 1666, 1714, 1675, 1674, 9, 53, 140, 2385914745] = true := ok1619C_u4.down

private def ok1621C_u4 : PLift (certOK_u4 1279 [1621, 1665, 1710, 1675, 1674, 10, 51, 140, 2388858495] = true) := ⟨by decide +kernel⟩
private lemma ok1621_u4 : certOK_u4 1279 [1621, 1665, 1710, 1675, 1674, 10, 51, 140, 2388858495] = true := ok1621C_u4.down

private def ok1627C_u4 : PLift (certOK_u4 1279 [1627, 1661, 1697, 1675, 1674, 14, 45, 140, 2397689745] = true) := ⟨by decide +kernel⟩
private lemma ok1627_u4 : certOK_u4 1279 [1627, 1661, 1697, 1675, 1674, 14, 45, 140, 2397689745] = true := ok1627C_u4.down

private def ok1637C_u4 : PLift (certOK_u4 1279 [1637, 1656, 1675, 1663, 1662, 7, 23, 139, 2412408495] = true) := ⟨by decide +kernel⟩
private lemma ok1637_u4 : certOK_u4 1279 [1637, 1656, 1675, 1663, 1662, 7, 23, 139, 2412408495] = true := ok1637C_u4.down

private lemma window_ok_u4 : windowOK_u4 1279 1455 1649 [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637] = true := by decide +kernel

private lemma boxes_u4 : ∀ q ∈ [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637], Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(q,1,false)]
    (q + 2) 2 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG_u4 ok1459_u4, boxG_u4 ok1471_u4, boxG_u4 ok1481_u4, boxG_u4 ok1483_u4, boxG_u4 ok1487_u4, boxG_u4 ok1489_u4, boxG_u4 ok1493_u4, boxG_u4 ok1499_u4, boxG_u4 ok1511_u4, boxG_u4 ok1523_u4, boxG_u4 ok1531_u4, boxG_u4 ok1543_u4, boxG_u4 ok1549_u4, boxG_u4 ok1553_u4, boxG_u4 ok1559_u4, boxG_u4 ok1567_u4, boxG_u4 ok1571_u4, boxG_u4 ok1579_u4, boxG_u4 ok1583_u4, boxG_u4 ok1597_u4, boxG_u4 ok1601_u4, boxG_u4 ok1607_u4, boxG_u4 ok1609_u4, boxG_u4 ok1613_u4, boxG_u4 ok1619_u4, boxG_u4 ok1621_u4, boxG_u4 ok1627_u4, boxG_u4 ok1637_u4]

end Erdos470Single1279

private theorem h_3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1.H2 := Erdos470Single1279.linkG_u4 Erdos470Single1279.window_ok_u4 Erdos470Single1279.boxes_u4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1.H4 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1.main h_1 h_3
