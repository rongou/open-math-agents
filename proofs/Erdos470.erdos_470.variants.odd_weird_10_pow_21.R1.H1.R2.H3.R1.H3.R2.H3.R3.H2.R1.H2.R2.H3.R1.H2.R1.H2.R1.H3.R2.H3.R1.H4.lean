import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1
import Mathlib


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1_H4_R1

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
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1455 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1375 3 (10^21)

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
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1455 3 (10^21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1.H4 := fun connective covered => connective covered

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3.R2.H3.R1.H4.R1.H1:
-- the linking hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3.R2.H3.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21).
-- Thanks: the pure-ℕ sigmaPE_u2 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box_u2-closure proofs of sibling steps (pull requests 235310 and 235023).

/-!
Linking step for the prefix 3, 5, 7, 11, 1289 with three more primes, the first at least 1375.
Split on that first tail prime q (odd, prime):
* q ≥ 1455: the last assumption.
* q ∈ {1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453}: the box_u2 (1289, q) is proved here (namespace Box1289xq), by the same
  certificate method as the sibling boxes: abundance caps p2 and p3, n < 10^21 leaves
  (e, a1) ∈ {(1,1), (2,1), (1,2)}, and exact interval lists cover Δ = σ(n) - 2n by proper
  divisors (one exceptional Δ handled by adding the divisor p2).
* Every other odd q in [1375, 1454] is composite.
-/

namespace Erdos470Link1289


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


namespace Box1289x1381

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1380 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1381 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1381 a1 * 1380 < 1381 ^ a1 * 1381 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1381) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1380 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1381 a1 * 1380)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1381 ^ a1 * 1381)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1381 * b2 * b3) := by ring

private lemma p2_lt_1818_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1818 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1818) (b3 := 1820) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1381 * 1818 * 1820 ≤
      2 * (1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155) <
      (2 * n) * ((1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155) := by
    calc s * ((1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155)
        = s * (1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1381 * 1818 * 1820) := hlt
      _ ≤ n * (2 * (1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1380 * (1818 - 1) * (1820 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2654_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1383 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2654 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1383) (b3 := 2654) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1381 * 1383 * 2654 ≤
      2 * (1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155) <
      (2 * n) * ((1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155) := by
    calc s * ((1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155)
        = s * (1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1381 * 1383 * 2654) := hlt
      _ ≤ n * (2 * (1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1380 * (1383 - 1) * (2654 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1381, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   685341965, 411205179, 293717985, 186911445, 137068393, 97905995, 62303815, 58743597,
   37382289, 26701635, 19581199, 12460763, 8900545, 5340327, 1780109, 1595055,
   1488795, 531685, 496265, 319011, 297759, 227865, 212685, 145005,
   135345, 106337, 99253, 75955, 70895, 48335, 45573, 45115,
   42537, 29001, 27069, 20715, 19335, 15191, 14179, 9667,
   9023, 6905, 6445, 4143, 3867, 1381, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1381, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   883405792885, 530043475731, 378602482665, 240928852605, 176681158577, 126200827555, 80309617535, 75720496533,
   48185770521, 34418407515, 25240165511, 16061923507, 11472802505, 6883681503, 2294560501, 2056025895,
   1919056755, 685341965, 639685585, 411205179, 383811351, 293717985, 274150965, 186911445,
   174459705, 137068393, 127937117, 97905995, 91383655, 62303815, 58743597, 58153235,
   54830193, 37382289, 34891941, 26701635, 24922815, 19581199, 18276731, 12460763,
   11630647, 8900545, 8307605, 5340327, 4984563, 1780109, 1661521, 1595055,
   1488795, 531685, 496265, 319011, 297759, 227865, 212685, 145005,
   135345, 106337, 99253, 75955, 70895, 48335, 45573, 45115,
   42537, 29001, 27069, 20715, 19335, 15191, 14179, 9667,
   9023, 6905, 6445, 4143, 3867, 1381, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1381 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   946457253665, 567874352199, 405624537285, 258124705545, 189291450733, 135208179095, 86041568515, 81124907457,
   51624941109, 36874957935, 27041635819, 17208313703, 12291652645, 7374991587, 2458330529, 2202770955,
   2056025895, 734256985, 685341965, 440554191, 411205179, 314681565, 293717985, 200251905,
   186911445, 146851397, 137068393, 104893855, 97905995, 66750635, 62936313, 62303815,
   58743597, 40050381, 37382289, 28607415, 26701635, 20978771, 19581199, 13350127,
   12460763, 9535805, 8900545, 5721483, 5340327, 1907161, 1780109, 1595055,
   1488795, 531685, 496265, 319011, 297759, 227865, 212685, 145005,
   135345, 106337, 99253, 75955, 70895, 48335, 45573, 45115,
   42537, 29001, 27069, 20715, 19335, 15191, 14179, 9667,
   9023, 6905, 6445, 4143, 3867, 1381, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1381 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a) &&
  decide (3828 ≤ d1) &&
  decide (2051499225 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3828) && decide (S - 3828 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2005) && decide (2439 ≤ iv.2)) &&
  (List.range 319).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3822) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1381,1,false)] 1383 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1381, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1381 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1381 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1818 := p2_lt_1818_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2654 := p3_lt_2654_u2 hp2_1383 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1383 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1381 ≤ 1381 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1381) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1381 * 1383 * 1385 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1381 * 1383 * 1385 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1381 ^ 3 ≤ 1381 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1381 ^ 3 * 1383 * 1385 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1381 ^ 3 * 1383 * 1385 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1381 ^ 2 * 1383 * 1385 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1381 ^ 2))
        (le_trans hp2_1383 hp2_le_pow)) (le_trans hp3_1385 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1381 ^ 2 * 1383 * 1385 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1381 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1381 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3828 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2051499225 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3828 ≤ t → t ≤ (∑ d ∈ A0, d) - 3828 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3828 := of_decide_eq_true hcond.1
    have hhi : S0 - 3828 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3828 (lifted interval) vs Δ < 3828 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3828 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3828 + p2 * 3828 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1383; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2051499225 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3828 + p3 * 3828 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3828 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3828 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 319 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3822: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3822 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2005 := of_decide_eq_true hcond.1
        have hhi : 2439 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2005 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2439 := by clear * - hp2_1383 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1381,1,false)] 1383 2 (10^21) := boxC_u2.down

end Box1289x1381

namespace Box1289x1399

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1398 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1399 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1399 a1 * 1398 < 1399 ^ a1 * 1399 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1399) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1398 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1399 a1 * 1398)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1399 ^ a1 * 1399)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1399 * b2 * b3) := by ring

private lemma p2_lt_1802_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1802 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1802) (b3 := 1804) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1399 * 1802 * 1804 ≤
      2 * (1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155) <
      (2 * n) * ((1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155) := by
    calc s * ((1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155)
        = s * (1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1399 * 1802 * 1804) := hlt
      _ ≤ n * (2 * (1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1398 * (1802 - 1) * (1804 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2529_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1401 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2529 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1401) (b3 := 2529) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1399 * 1401 * 2529 ≤
      2 * (1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155) <
      (2 * n) * ((1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155) := by
    calc s * ((1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155)
        = s * (1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1399 * 1401 * 2529) := hlt
      _ ≤ n * (2 * (1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1398 * (1401 - 1) * (2529 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1399, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   694274735, 416564841, 297546315, 189347655, 138854947, 99182105, 63115885, 59509263,
   37869531, 27049665, 19836421, 12623177, 9016555, 5409933, 1803311, 1615845,
   1488795, 538615, 496265, 323169, 297759, 230835, 212685, 146895,
   135345, 107723, 99253, 76945, 70895, 48965, 46167, 45115,
   42537, 29379, 27069, 20985, 19335, 15389, 14179, 9793,
   9023, 6995, 6445, 4197, 3867, 1399, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1399, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   894920133415, 536952080049, 383537200035, 244069127295, 178984026683, 127845733345, 81356375765, 76707440007,
   48813825459, 34867018185, 25569146669, 16271275153, 11622339395, 6973403637, 2324467879, 2082824205,
   1919056755, 694274735, 639685585, 416564841, 383811351, 297546315, 274150965, 189347655,
   174459705, 138854947, 127937117, 99182105, 91383655, 63115885, 59509263, 58153235,
   54830193, 37869531, 34891941, 27049665, 24922815, 19836421, 18276731, 12623177,
   11630647, 9016555, 8307605, 5409933, 4984563, 1803311, 1661521, 1615845,
   1488795, 538615, 496265, 323169, 297759, 230835, 212685, 146895,
   135345, 107723, 99253, 76945, 70895, 48965, 46167, 45115,
   42537, 29379, 27069, 20985, 19335, 15389, 14179, 9793,
   9023, 6995, 6445, 4197, 3867, 1399, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1399 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   971290354265, 582774212559, 416267294685, 264897369345, 194258070853, 138755764895, 88299123115, 83253458937,
   52979473869, 37842481335, 27751152979, 17659824623, 12614160445, 7568496267, 2522832089, 2260567155,
   2082824205, 753522385, 694274735, 452113431, 416564841, 322938165, 297546315, 205506105,
   189347655, 150704477, 138854947, 107646055, 99182105, 68502035, 64587633, 63115885,
   59509263, 41101221, 37869531, 29358015, 27049665, 21529211, 19836421, 13700407,
   12623177, 9786005, 9016555, 5871603, 5409933, 1957201, 1803311, 1615845,
   1488795, 538615, 496265, 323169, 297759, 230835, 212685, 146895,
   135345, 107723, 99253, 76945, 70895, 48965, 46167, 45115,
   42537, 29379, 27069, 20985, 19335, 15389, 14179, 9793,
   9023, 6995, 6445, 4197, 3867, 1399, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1399 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a) &&
  decide (3846 ≤ d1) &&
  decide (2078199795 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3846) && decide (S - 3846 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2033) && decide (2433 ≤ iv.2)) &&
  (List.range 320).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3834) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1399,1,false)] 1401 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1399, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1399 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1399 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1802 := p2_lt_1802_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2529 := p3_lt_2529_u2 hp2_1401 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1401 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1399 ≤ 1399 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1399) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1399 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1399 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1399 ^ 3 ≤ 1399 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1399 ^ 3 * 1401 * 1403 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1399 ^ 3 * 1401 * 1403 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1399 ^ 2 * 1401 * 1403 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1399 ^ 2))
        (le_trans hp2_1401 hp2_le_pow)) (le_trans hp3_1403 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1399 ^ 2 * 1401 * 1403 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1399 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1399 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3846 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2078199795 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3846 ≤ t → t ≤ (∑ d ∈ A0, d) - 3846 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3846 := of_decide_eq_true hcond.1
    have hhi : S0 - 3846 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3846 (lifted interval) vs Δ < 3846 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3846 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3846 + p2 * 3846 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1401; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2078199795 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3846 + p3 * 3846 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3846 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3846 with Δ % 12 = 6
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
        have hlo : iv.1 ≤ 2033 := of_decide_eq_true hcond.1
        have hhi : 2433 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2033 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1399,1,false)] 1401 2 (10^21) := boxC_u2.down

end Box1289x1399

namespace Box1289x1409

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1408 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1409 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1409 a1 * 1408 < 1409 ^ a1 * 1409 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1409) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1408 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1409 a1 * 1408)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1409 ^ a1 * 1409)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1409 * b2 * b3) := by ring

private lemma p2_lt_1794_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1794 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1794) (b3 := 1796) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1409 * 1794 * 1796 ≤
      2 * (1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155) <
      (2 * n) * ((1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155) := by
    calc s * ((1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155)
        = s * (1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1409 * 1794 * 1796) := hlt
      _ ≤ n * (2 * (1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1408 * (1794 - 1) * (1796 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2466_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1411 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2466 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1411) (b3 := 2466) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1409 * 1411 * 2466 ≤
      2 * (1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155) <
      (2 * n) * ((1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155) := by
    calc s * ((1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155)
        = s * (1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1409 * 1411 * 2466) := hlt
      _ ≤ n * (2 * (1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1408 * (1411 - 1) * (2466 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1409, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   699237385, 419542431, 299673165, 190701105, 139847477, 99891055, 63567035, 59934633,
   38140221, 27243015, 19978211, 12713407, 9081005, 5448603, 1816201, 1627395,
   1488795, 542465, 496265, 325479, 297759, 232485, 212685, 147945,
   135345, 108493, 99253, 77495, 70895, 49315, 46497, 45115,
   42537, 29589, 27069, 21135, 19335, 15499, 14179, 9863,
   9023, 7045, 6445, 4227, 3867, 1409, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1409, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   901316989265, 540790193559, 386278709685, 245813724345, 180263397853, 128759569895, 81937908115, 77255741937,
   49162744869, 35116246335, 25751913979, 16387581623, 11705415445, 7023249267, 2341083089, 2097712155,
   1919056755, 699237385, 639685585, 419542431, 383811351, 299673165, 274150965, 190701105,
   174459705, 139847477, 127937117, 99891055, 91383655, 63567035, 59934633, 58153235,
   54830193, 38140221, 34891941, 27243015, 24922815, 19978211, 18276731, 12713407,
   11630647, 9081005, 8307605, 5448603, 4984563, 1816201, 1661521, 1627395,
   1488795, 542465, 496265, 325479, 297759, 232485, 212685, 147945,
   135345, 108493, 99253, 77495, 70895, 49315, 46497, 45115,
   42537, 29589, 27069, 21135, 19335, 15499, 14179, 9863,
   9023, 7045, 6445, 4227, 3867, 1409, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1409 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   985225475465, 591135285279, 422239489485, 268697856945, 197045095093, 140746496495, 89565952315, 84447897897,
   53739571389, 38385408135, 28149299299, 17913190463, 12795136045, 7677081627, 2559027209, 2292999555,
   2097712155, 764333185, 699237385, 458599911, 419542431, 327571365, 299673165, 208454505,
   190701105, 152866637, 139847477, 109190455, 99891055, 69484835, 65514273, 63567035,
   59934633, 41690901, 38140221, 29779215, 27243015, 21838091, 19978211, 13896967,
   12713407, 9926405, 9081005, 5955843, 5448603, 1985281, 1816201, 1627395,
   1488795, 542465, 496265, 325479, 297759, 232485, 212685, 147945,
   135345, 108493, 99253, 77495, 70895, 49315, 46497, 45115,
   42537, 29589, 27069, 21135, 19335, 15499, 14179, 9863,
   9023, 7045, 6445, 4227, 3867, 1409, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1409 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a) &&
  decide (3856 ≤ d1) &&
  decide (2093033445 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3856) && decide (S - 3856 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2053) && decide (2435 ≤ iv.2)) &&
  (List.range 321).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3846) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1409,1,false)] 1411 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1409, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1409 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1409 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1794 := p2_lt_1794_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2466 := p3_lt_2466_u2 hp2_1411 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1411 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1409 ≤ 1409 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1409) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1409 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1409 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1409 ^ 3 ≤ 1409 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1409 ^ 3 * 1411 * 1413 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1409 ^ 3 * 1411 * 1413 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1409 ^ 2 * 1411 * 1413 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1409 ^ 2))
        (le_trans hp2_1411 hp2_le_pow)) (le_trans hp3_1413 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1409 ^ 2 * 1411 * 1413 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1409 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1409 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3856 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2093033445 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3856 ≤ t → t ≤ (∑ d ∈ A0, d) - 3856 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3856 := of_decide_eq_true hcond.1
    have hhi : S0 - 3856 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3856 (lifted interval) vs Δ < 3856 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3856 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3856 + p2 * 3856 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1411; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2093033445 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3856 + p3 * 3856 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3856 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3856 with Δ % 12 = 6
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
        have hlo : iv.1 ≤ 2053 := of_decide_eq_true hcond.1
        have hhi : 2435 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2053 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2435 := by clear * - hp2_1411 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1409,1,false)] 1411 2 (10^21) := boxC_u2.down

end Box1289x1409

namespace Box1289x1423

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1422 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1423 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1423 a1 * 1422 < 1423 ^ a1 * 1423 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1423) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1422 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1423 a1 * 1422)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1423 ^ a1 * 1423)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1423 * b2 * b3) := by ring

private lemma p2_lt_1783_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1783 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1783) (b3 := 1785) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1423 * 1783 * 1785 ≤
      2 * (1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155) <
      (2 * n) * ((1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155) := by
    calc s * ((1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155)
        = s * (1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1423 * 1783 * 1785) := hlt
      _ ≤ n * (2 * (1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1422 * (1783 - 1) * (1785 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2384_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1425 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2384 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1425) (b3 := 2384) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1423 * 1425 * 2384 ≤
      2 * (1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155) <
      (2 * n) * ((1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155) := by
    calc s * ((1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155)
        = s * (1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1423 * 1425 * 2384) := hlt
      _ ≤ n * (2 * (1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1422 * (1425 - 1) * (2384 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1423, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   706185095, 423711057, 302650755, 192595935, 141237019, 100883585, 64198645, 60530151,
   38519187, 27513705, 20176717, 12839729, 9171235, 5502741, 1834247, 1643565,
   1488795, 547855, 496265, 328713, 297759, 234795, 212685, 149415,
   135345, 109571, 99253, 78265, 70895, 49805, 46959, 45115,
   42537, 29883, 27069, 21345, 19335, 15653, 14179, 9961,
   9023, 7115, 6445, 4269, 3867, 1423, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1423, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   910272587455, 546163552473, 390116823195, 248256160215, 182054517491, 130038941065, 82752053405, 78023364639,
   49651232043, 35465165745, 26007788213, 16550410681, 11821721915, 7093033149, 2364344383, 2118555285,
   1919056755, 706185095, 639685585, 423711057, 383811351, 302650755, 274150965, 192595935,
   174459705, 141237019, 127937117, 100883585, 91383655, 64198645, 60530151, 58153235,
   54830193, 38519187, 34891941, 27513705, 24922815, 20176717, 18276731, 12839729,
   11630647, 9171235, 8307605, 5502741, 4984563, 1834247, 1661521, 1643565,
   1488795, 547855, 496265, 328713, 297759, 234795, 212685, 149415,
   135345, 109571, 99253, 78265, 70895, 49805, 46959, 45115,
   42537, 29883, 27069, 21345, 19335, 15653, 14179, 9961,
   9023, 7115, 6445, 4269, 3867, 1423, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1423 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1004901390185, 602940834111, 430672024365, 274064015505, 200980278037, 143557341455, 91354671835, 86134404873,
   54812803101, 39152002215, 28711468291, 18270934367, 13050667405, 7830400443, 2610133481, 2338792995,
   2118555285, 779597665, 706185095, 467758599, 423711057, 334113285, 302650755, 212617545,
   192595935, 155919533, 141237019, 111371095, 100883585, 70872515, 66822657, 64198645,
   60530151, 42523509, 38519187, 30373935, 27513705, 22274219, 20176717, 14174503,
   12839729, 10124645, 9171235, 6074787, 5502741, 2024929, 1834247, 1643565,
   1488795, 547855, 496265, 328713, 297759, 234795, 212685, 149415,
   135345, 109571, 99253, 78265, 70895, 49805, 46959, 45115,
   42537, 29883, 27069, 21345, 19335, 15653, 14179, 9961,
   9023, 7115, 6445, 4269, 3867, 1423, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1423 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a) &&
  decide (3870 ≤ d1) &&
  decide (2113800555 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3870) && decide (S - 3870 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2076) && decide (2433 ≤ iv.2)) &&
  (List.range 322).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3858) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1423,1,false)] 1425 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1423, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1423 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1423 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1783 := p2_lt_1783_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2384 := p3_lt_2384_u2 hp2_1425 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1425 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1423 ≤ 1423 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1423) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1423 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1423 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1423 ^ 3 ≤ 1423 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1423 ^ 3 * 1425 * 1427 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1423 ^ 3 * 1425 * 1427 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1423 ^ 2 * 1425 * 1427 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1423 ^ 2))
        (le_trans hp2_1425 hp2_le_pow)) (le_trans hp3_1427 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1423 ^ 2 * 1425 * 1427 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1423 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1423 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3870 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2113800555 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3870 ≤ t → t ≤ (∑ d ∈ A0, d) - 3870 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3870 := of_decide_eq_true hcond.1
    have hhi : S0 - 3870 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3870 (lifted interval) vs Δ < 3870 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3870 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3870 + p2 * 3870 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1425; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2113800555 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3870 + p3 * 3870 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3870 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3870 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 322 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3858: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3858 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2076 := of_decide_eq_true hcond.1
        have hhi : 2433 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2076 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2433 := by clear * - hp2_1425 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1423,1,false)] 1425 2 (10^21) := boxC_u2.down

end Box1289x1423

namespace Box1289x1427

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1426 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1427 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1427 a1 * 1426 < 1427 ^ a1 * 1427 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1427) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1426 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1427 a1 * 1426)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1427 ^ a1 * 1427)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1427 * b2 * b3) := by ring

private lemma p2_lt_1780_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1780 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1780) (b3 := 1782) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1427 * 1780 * 1782 ≤
      2 * (1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155) <
      (2 * n) * ((1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155) := by
    calc s * ((1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155)
        = s * (1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1427 * 1780 * 1782) := hlt
      _ ≤ n * (2 * (1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1426 * (1780 - 1) * (1782 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2362_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1429 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2362 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1429) (b3 := 2362) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1427 * 1429 * 2362 ≤
      2 * (1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155) <
      (2 * n) * ((1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155) := by
    calc s * ((1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155)
        = s * (1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1427 * 1429 * 2362) := hlt
      _ ≤ n * (2 * (1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1426 * (1429 - 1) * (2362 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1427, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   708170155, 424902093, 303501495, 193137315, 141634031, 101167165, 64379105, 60700299,
   38627463, 27591045, 20233433, 12875821, 9197015, 5518209, 1839403, 1648185,
   1488795, 549395, 496265, 329637, 297759, 235455, 212685, 149835,
   135345, 109879, 99253, 78485, 70895, 49945, 47091, 45115,
   42537, 29967, 27069, 21405, 19335, 15697, 14179, 9989,
   9023, 7135, 6445, 4281, 3867, 1427, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1427, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   912831329795, 547698797877, 391213427055, 248953999035, 182566265959, 130404475685, 82984666345, 78242685411,
   49790799807, 35564857005, 26080895137, 16596933269, 11854952335, 7112971401, 2370990467, 2124510465,
   1919056755, 708170155, 639685585, 424902093, 383811351, 303501495, 274150965, 193137315,
   174459705, 141634031, 127937117, 101167165, 91383655, 64379105, 60700299, 58153235,
   54830193, 38627463, 34891941, 27591045, 24922815, 20233433, 18276731, 12875821,
   11630647, 9197015, 8307605, 5518209, 4984563, 1839403, 1661521, 1648185,
   1488795, 549395, 496265, 329637, 297759, 235455, 212685, 149835,
   135345, 109879, 99253, 78485, 70895, 49945, 47091, 45115,
   42537, 29967, 27069, 21405, 19335, 15697, 14179, 9989,
   9023, 7135, 6445, 4281, 3867, 1427, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1427 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1010558811185, 606335286711, 433096633365, 275606948505, 202111762237, 144365544455, 91868982835, 86619326673,
   55121389701, 39372421215, 28873108891, 18373796567, 13124140405, 7874484243, 2624828081, 2351959995,
   2124510465, 783986665, 708170155, 470391999, 424902093, 335994285, 303501495, 213814545,
   193137315, 156797333, 141634031, 111998095, 101167165, 71271515, 67198857, 64379105,
   60700299, 42762909, 38627463, 30544935, 27591045, 22399619, 20233433, 14254303,
   12875821, 10181645, 9197015, 6108987, 5518209, 2036329, 1839403, 1648185,
   1488795, 549395, 496265, 329637, 297759, 235455, 212685, 149835,
   135345, 109879, 99253, 78485, 70895, 49945, 47091, 45115,
   42537, 29967, 27069, 21405, 19335, 15697, 14179, 9989,
   9023, 7135, 6445, 4281, 3867, 1427, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1427 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a) &&
  decide (3870 ≤ d1) &&
  decide (2119734015 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3870) && decide (S - 3870 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2079) && decide (2429 ≤ iv.2)) &&
  (List.range 322).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3858) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1427,1,false)] 1429 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1427, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1427 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1427 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1780 := p2_lt_1780_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2362 := p3_lt_2362_u2 hp2_1429 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1429 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1427 ≤ 1427 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1427) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1427 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1427 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1427 ^ 3 ≤ 1427 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1427 ^ 3 * 1429 * 1431 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1427 ^ 3 * 1429 * 1431 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1427 ^ 2 * 1429 * 1431 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1427 ^ 2))
        (le_trans hp2_1429 hp2_le_pow)) (le_trans hp3_1431 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1427 ^ 2 * 1429 * 1431 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1427 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1427 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3870 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2119734015 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3870 ≤ t → t ≤ (∑ d ∈ A0, d) - 3870 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3870 := of_decide_eq_true hcond.1
    have hhi : S0 - 3870 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3870 (lifted interval) vs Δ < 3870 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3870 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3870 + p2 * 3870 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1429; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2119734015 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3870 + p3 * 3870 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3870 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3870 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 322 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3858: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3858 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2079 := of_decide_eq_true hcond.1
        have hhi : 2429 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2079 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2429 := by clear * - hp2_1429 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1427,1,false)] 1429 2 (10^21) := boxC_u2.down

end Box1289x1427

namespace Box1289x1429

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1428 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1429 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1429 a1 * 1428 < 1429 ^ a1 * 1429 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1429) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1428 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1429 a1 * 1428)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1429 ^ a1 * 1429)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1429 * b2 * b3) := by ring

private lemma p2_lt_1778_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1778 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1778) (b3 := 1780) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1429 * 1778 * 1780 ≤
      2 * (1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155) <
      (2 * n) * ((1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155) := by
    calc s * ((1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155)
        = s * (1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1429 * 1778 * 1780) := hlt
      _ ≤ n * (2 * (1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1428 * (1778 - 1) * (1780 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2351_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1431 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2351 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1431) (b3 := 2351) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1429 * 1431 * 2351 ≤
      2 * (1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155) <
      (2 * n) * ((1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155) := by
    calc s * ((1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155)
        = s * (1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1429 * 1431 * 2351) := hlt
      _ ≤ n * (2 * (1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1428 * (1431 - 1) * (2351 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1429, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   709162685, 425497611, 303926865, 193408005, 141832537, 101308955, 64469335, 60785373,
   38681601, 27629715, 20261791, 12893867, 9209905, 5525943, 1841981, 1650495,
   1488795, 550165, 496265, 330099, 297759, 235785, 212685, 150045,
   135345, 110033, 99253, 78595, 70895, 50015, 47157, 45115,
   42537, 30009, 27069, 21435, 19335, 15719, 14179, 10003,
   9023, 7145, 6445, 4287, 3867, 1429, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1429, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   914110700965, 548466420579, 391761728985, 249302918445, 182822140193, 130587242995, 83100972815, 78352345797,
   49860583689, 35614702635, 26117448599, 16620194563, 11871567545, 7122940527, 2374313509, 2127488055,
   1919056755, 709162685, 639685585, 425497611, 383811351, 303926865, 274150965, 193408005,
   174459705, 141832537, 127937117, 101308955, 91383655, 64469335, 60785373, 58153235,
   54830193, 38681601, 34891941, 27629715, 24922815, 20261791, 18276731, 12893867,
   11630647, 9209905, 8307605, 5525943, 4984563, 1841981, 1661521, 1650495,
   1488795, 550165, 496265, 330099, 297759, 235785, 212685, 150045,
   135345, 110033, 99253, 78595, 70895, 50015, 47157, 45115,
   42537, 30009, 27069, 21435, 19335, 15719, 14179, 10003,
   9023, 7145, 6445, 4287, 3867, 1429, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1429 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1013393476865, 608036086119, 434311490085, 276380039145, 202678695373, 144770496695, 92126679715, 86862298017,
   55276007829, 39482862735, 28954099339, 18425335943, 13160954245, 7896572547, 2632190849, 2358557355,
   2127488055, 786185785, 709162685, 471711471, 425497611, 336936765, 303926865, 214414305,
   193408005, 157237157, 141832537, 112312255, 101308955, 71471435, 67387353, 64469335,
   60785373, 42882861, 38681601, 30630615, 27629715, 22462451, 20261791, 14294287,
   12893867, 10210205, 9209905, 6126123, 5525943, 2042041, 1841981, 1650495,
   1488795, 550165, 496265, 330099, 297759, 235785, 212685, 150045,
   135345, 110033, 99253, 78595, 70895, 50015, 47157, 45115,
   42537, 30009, 27069, 21435, 19335, 15719, 14179, 10003,
   9023, 7145, 6445, 4287, 3867, 1429, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1429 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a) &&
  decide (3870 ≤ d1) &&
  decide (2122700745 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3870) && decide (S - 3870 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2081) && decide (2427 ≤ iv.2)) &&
  (List.range 322).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3858) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1429,1,false)] 1431 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1429, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1429 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1429 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1778 := p2_lt_1778_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2351 := p3_lt_2351_u2 hp2_1431 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1431 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1429 ≤ 1429 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1429) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1429 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1429 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1429 ^ 3 ≤ 1429 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1429 ^ 3 * 1431 * 1433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1429 ^ 3 * 1431 * 1433 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1429 ^ 2 * 1431 * 1433 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1429 ^ 2))
        (le_trans hp2_1431 hp2_le_pow)) (le_trans hp3_1433 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1429 ^ 2 * 1431 * 1433 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1429 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1429 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3870 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2122700745 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3870 ≤ t → t ≤ (∑ d ∈ A0, d) - 3870 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3870 := of_decide_eq_true hcond.1
    have hhi : S0 - 3870 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3870 (lifted interval) vs Δ < 3870 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3870 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3870 + p2 * 3870 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1431; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2122700745 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3870 + p3 * 3870 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3870 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3870 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 322 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3858: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3858 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2081 := of_decide_eq_true hcond.1
        have hhi : 2427 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2081 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2427 := by clear * - hp2_1431 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1429,1,false)] 1431 2 (10^21) := boxC_u2.down

end Box1289x1429

namespace Box1289x1433

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1432 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1433 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1433 a1 * 1432 < 1433 ^ a1 * 1433 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1433) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1432 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1433 a1 * 1432)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1433 ^ a1 * 1433)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1433 * b2 * b3) := by ring

private lemma p2_lt_1775_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1775 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1775) (b3 := 1777) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1433 * 1775 * 1777 ≤
      2 * (1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155) <
      (2 * n) * ((1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155) := by
    calc s * ((1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155)
        = s * (1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1433 * 1775 * 1777) := hlt
      _ ≤ n * (2 * (1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1432 * (1775 - 1) * (1777 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2329_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1435 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2329 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1435) (b3 := 2329) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1433 * 1435 * 2329 ≤
      2 * (1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155) <
      (2 * n) * ((1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155) := by
    calc s * ((1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155)
        = s * (1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1433 * 1435 * 2329) := hlt
      _ ≤ n * (2 * (1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1432 * (1435 - 1) * (2329 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1433, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   711147745, 426688647, 304777605, 193949385, 142229549, 101592535, 64649795, 60955521,
   38789877, 27707055, 20318507, 12929959, 9235685, 5541411, 1847137, 1655115,
   1488795, 551705, 496265, 331023, 297759, 236445, 212685, 150465,
   135345, 110341, 99253, 78815, 70895, 50155, 47289, 45115,
   42537, 30093, 27069, 21495, 19335, 15763, 14179, 10031,
   9023, 7165, 6445, 4299, 3867, 1433, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1433, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   916669443305, 550001665983, 392858332845, 250000757265, 183333888661, 130952777615, 83333585755, 78571666569,
   50000151453, 35714393895, 26190555523, 16666717151, 11904797965, 7142878779, 2380959593, 2133443235,
   1919056755, 711147745, 639685585, 426688647, 383811351, 304777605, 274150965, 193949385,
   174459705, 142229549, 127937117, 101592535, 91383655, 64649795, 60955521, 58153235,
   54830193, 38789877, 34891941, 27707055, 24922815, 20318507, 18276731, 12929959,
   11630647, 9235685, 8307605, 5541411, 4984563, 1847137, 1661521, 1655115,
   1488795, 551705, 496265, 331023, 297759, 236445, 212685, 150465,
   135345, 110341, 99253, 78815, 70895, 50155, 47289, 45115,
   42537, 30093, 27069, 21495, 19335, 15763, 14179, 10031,
   9023, 7165, 6445, 4299, 3867, 1433, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1433 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1019074718585, 611444831151, 436746307965, 277929468705, 203814943717, 145582102655, 92643156235, 87349261593,
   55585893741, 39704209815, 29116420531, 18528631247, 13234736605, 7940841963, 2646947321, 2371779795,
   2133443235, 790593265, 711147745, 474355959, 426688647, 338825685, 304777605, 215616345,
   193949385, 158118653, 142229549, 112941895, 101592535, 71872115, 67765137, 64649795,
   60955521, 43123269, 38789877, 30802335, 27707055, 22588379, 20318507, 14374423,
   12929959, 10267445, 9235685, 6160467, 5541411, 2053489, 1847137, 1655115,
   1488795, 551705, 496265, 331023, 297759, 236445, 212685, 150465,
   135345, 110341, 99253, 78815, 70895, 50155, 47289, 45115,
   42537, 30093, 27069, 21495, 19335, 15763, 14179, 10031,
   9023, 7165, 6445, 4299, 3867, 1433, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1433 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a) &&
  decide (3870 ≤ d1) &&
  decide (2128634205 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3870) && decide (S - 3870 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 2084) && decide (2423 ≤ iv.2)) &&
  (List.range 322).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 3858) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1433,1,false)] 1435 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1433, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1433 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1433 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1775 := p2_lt_1775_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2329 := p3_lt_2329_u2 hp2_1435 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1435 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1433 ≤ 1433 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1433) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1433 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1433 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1433 ^ 3 ≤ 1433 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1433 ^ 3 * 1435 * 1437 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1433 ^ 3 * 1435 * 1437 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1433 ^ 2 * 1435 * 1437 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1433 ^ 2))
        (le_trans hp2_1435 hp2_le_pow)) (le_trans hp3_1437 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1433 ^ 2 * 1435 * 1437 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1433 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1433 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3870 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2128634205 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3870 ≤ t → t ≤ (∑ d ∈ A0, d) - 3870 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3870 := of_decide_eq_true hcond.1
    have hhi : S0 - 3870 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 3870 (lifted interval) vs Δ < 3870 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3870 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3870 + p2 * 3870 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1435; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2128634205 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 3870 + p3 * 3870 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 3870 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3870 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 322 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 3858: cover Δ - p2 by A0 and add p2
        have hD : Δ = 3858 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 2084 := of_decide_eq_true hcond.1
        have hhi : 2423 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 2084 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2423 := by clear * - hp2_1435 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1433,1,false)] 1435 2 (10^21) := boxC_u2.down

end Box1289x1433

namespace Box1289x1439

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1438 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1439 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1439 a1 * 1438 < 1439 ^ a1 * 1439 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1439) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1438 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1439 a1 * 1438)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1439 ^ a1 * 1439)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1439 * b2 * b3) := by ring

private lemma p2_lt_1771_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1771 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1771) (b3 := 1773) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1439 * 1771 * 1773 ≤
      2 * (1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155) <
      (2 * n) * ((1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155) := by
    calc s * ((1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155)
        = s * (1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1439 * 1771 * 1773) := hlt
      _ ≤ n * (2 * (1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1438 * (1771 - 1) * (1773 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2298_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1441 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2298 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1441) (b3 := 2298) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1439 * 1441 * 2298 ≤
      2 * (1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155) <
      (2 * n) * ((1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155) := by
    calc s * ((1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155)
        = s * (1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1439 * 1441 * 2298) := hlt
      _ ≤ n * (2 * (1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1438 * (1441 - 1) * (2298 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1439, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   714125335, 428475201, 306053715, 194761455, 142825067, 102017905, 64920485, 61210743,
   38952291, 27823065, 20403581, 12984097, 9274355, 5564613, 1854871, 1662045,
   1488795, 554015, 496265, 332409, 297759, 237435, 212685, 151095,
   135345, 110803, 99253, 79145, 70895, 50365, 47487, 45115,
   42537, 30219, 27069, 21585, 19335, 15829, 14179, 10073,
   9023, 7195, 6445, 4317, 3867, 1439, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1439, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   920507556815, 552304534089, 394503238635, 251047515495, 184101511363, 131501079545, 83682505165, 78900647727,
   50209503099, 35863930785, 26300215909, 16736501033, 11954643595, 7172786157, 2390928719, 2142376005,
   1919056755, 714125335, 639685585, 428475201, 383811351, 306053715, 274150965, 194761455,
   174459705, 142825067, 127937117, 102017905, 91383655, 64920485, 61210743, 58153235,
   54830193, 38952291, 34891941, 27823065, 24922815, 20403581, 18276731, 12984097,
   11630647, 9274355, 8307605, 5564613, 4984563, 1854871, 1662045, 1661521,
   1488795, 554015, 496265, 332409, 297759, 237435, 212685, 151095,
   135345, 110803, 99253, 79145, 70895, 50365, 47487, 45115,
   42537, 30219, 27069, 21585, 19335, 15829, 14179, 10073,
   9023, 7195, 6445, 4317, 3867, 1439, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1439 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1027626357065, 616575814239, 440411295885, 280261733745, 205525271413, 146803765295, 93420577915, 88082259177,
   56052346749, 40037390535, 29360753059, 18684115583, 13345796845, 8007478107, 2669159369, 2391682755,
   2142376005, 797227585, 714125335, 478336551, 428475201, 341668965, 306053715, 217425705,
   194761455, 159445517, 142825067, 113889655, 102017905, 72475235, 68333793, 64920485,
   61210743, 43485141, 38952291, 31060815, 27823065, 22777931, 20403581, 14495047,
   12984097, 10353605, 9274355, 6212163, 5564613, 2070721, 1854871, 1662045,
   1488795, 554015, 496265, 332409, 297759, 237435, 212685, 151095,
   135345, 110803, 99253, 79145, 70895, 50365, 47487, 45115,
   42537, 30219, 27069, 21585, 19335, 15829, 14179, 10073,
   9023, 7195, 6445, 4317, 3867, 1439, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1439 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a) &&
  decide (1783 ≤ d1) &&
  decide (2137534395 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1783) && decide (S - 1783 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (341 ≤ iv.2)) &&
  (List.range 149).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1782) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1439,1,false)] 1441 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1439, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1439 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1439 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1771 := p2_lt_1771_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2298 := p3_lt_2298_u2 hp2_1441 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1441 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1439 ≤ 1439 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1439) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1439 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1439 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1439 ^ 3 ≤ 1439 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1439 ^ 3 * 1441 * 1443 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1439 ^ 3 * 1441 * 1443 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1439 ^ 2 * 1441 * 1443 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1439 ^ 2))
        (le_trans hp2_1441 hp2_le_pow)) (le_trans hp3_1443 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1439 ^ 2 * 1441 * 1443 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1439 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1439 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1783 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2137534395 ≤ S0 := of_decide_eq_true hS0_b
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
      have hS1_ge : 2137534395 ≤ ∑ d ∈ A1, d := by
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
        have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
        have hhi : 341 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 12 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1439,1,false)] 1441 2 (10^21) := boxC_u2.down

end Box1289x1439

namespace Box1289x1447

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1446 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1447 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1447 a1 * 1446 < 1447 ^ a1 * 1447 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1447) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1446 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1447 a1 * 1446)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1447 ^ a1 * 1447)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1447 * b2 * b3) := by ring

private lemma p2_lt_1765_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1765 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1765) (b3 := 1767) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1447 * 1765 * 1767 ≤
      2 * (1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155) <
      (2 * n) * ((1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155) := by
    calc s * ((1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155)
        = s * (1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1447 * 1765 * 1767) := hlt
      _ ≤ n * (2 * (1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1446 * (1765 - 1) * (1767 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2258_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1449 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2258 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1449) (b3 := 2258) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1447 * 1449 * 2258 ≤
      2 * (1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155) <
      (2 * n) * ((1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155) := by
    calc s * ((1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155)
        = s * (1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1447 * 1449 * 2258) := hlt
      _ ≤ n * (2 * (1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1446 * (1449 - 1) * (2258 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1447, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   718095455, 430857273, 307755195, 195844215, 143619091, 102585065, 65281405, 61551039,
   39168843, 27977745, 20517013, 13056281, 9325915, 5595549, 1865183, 1671285,
   1488795, 557095, 496265, 334257, 297759, 238755, 212685, 151935,
   135345, 111419, 99253, 79585, 70895, 50645, 47751, 45115,
   42537, 30387, 27069, 21705, 19335, 15917, 14179, 10129,
   9023, 7235, 6445, 4341, 3867, 1447, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1447, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   925625041495, 555375024897, 396696446355, 252443193135, 185125008299, 132232148785, 84147731045, 79339289271,
   50488638627, 36063313305, 26446429757, 16829546209, 12021104435, 7212662661, 2404220887, 2154286365,
   1919056755, 718095455, 639685585, 430857273, 383811351, 307755195, 274150965, 195844215,
   174459705, 143619091, 127937117, 102585065, 91383655, 65281405, 61551039, 58153235,
   54830193, 39168843, 34891941, 27977745, 24922815, 20517013, 18276731, 13056281,
   11630647, 9325915, 8307605, 5595549, 4984563, 1865183, 1671285, 1661521,
   1488795, 557095, 496265, 334257, 297759, 238755, 212685, 151935,
   135345, 111419, 99253, 79585, 70895, 50645, 47751, 45115,
   42537, 30387, 27069, 21705, 19335, 15917, 14179, 10129,
   9023, 7235, 6445, 4341, 3867, 1447, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1447 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1039084123385, 623450474031, 445321767165, 283386579105, 207816824677, 148440589055, 94462193035, 89064353433,
   56677315821, 40483797015, 29688117811, 18892438607, 13494599005, 8096759403, 2698919801, 2418349395,
   2154286365, 806116465, 718095455, 483669879, 430857273, 345478485, 307755195, 219849945,
   195844215, 161223293, 143619091, 115159495, 102585065, 73283315, 69095697, 65281405,
   61551039, 43969989, 39168843, 31407135, 27977745, 23031899, 20517013, 14656663,
   13056281, 10469045, 9325915, 6281427, 5595549, 2093809, 1865183, 1671285,
   1488795, 557095, 496265, 334257, 297759, 238755, 212685, 151935,
   135345, 111419, 99253, 79585, 70895, 50645, 47751, 45115,
   42537, 30387, 27069, 21705, 19335, 15917, 14179, 10129,
   9023, 7235, 6445, 4341, 3867, 1447, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1447 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a) &&
  decide (1771 ≤ d1) &&
  decide (2149401315 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1771) && decide (S - 1771 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 6) && decide (321 ≤ iv.2)) &&
  (List.range 148).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1770) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1447,1,false)] 1449 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1447, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1447 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1447 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1765 := p2_lt_1765_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2258 := p3_lt_2258_u2 hp2_1449 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1449 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1447 ≤ 1447 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1447) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1447 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1447 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1447 ^ 3 ≤ 1447 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1447 ^ 3 * 1449 * 1451 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1447 ^ 3 * 1449 * 1451 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1447 ^ 2 * 1449 * 1451 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1447 ^ 2))
        (le_trans hp2_1449 hp2_le_pow)) (le_trans hp3_1451 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1447 ^ 2 * 1449 * 1451 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1447 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1447 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1771 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2149401315 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1771 ≤ t → t ≤ (∑ d ∈ A0, d) - 1771 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1771 := of_decide_eq_true hcond.1
    have hhi : S0 - 1771 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1771 (lifted interval) vs Δ < 1771 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1771 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1771 + p2 * 1771 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1449; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2149401315 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1771 + p3 * 1771 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1771 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1771 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 148 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1770: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1770 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 6 := of_decide_eq_true hcond.1
        have hhi : 321 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 6 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 321 := by clear * - hp2_1449 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1447,1,false)] 1449 2 (10^21) := boxC_u2.down

end Box1289x1447

namespace Box1289x1451

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1450 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1451 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1451 a1 * 1450 < 1451 ^ a1 * 1451 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1451) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1450 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1451 a1 * 1450)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1451 ^ a1 * 1451)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1451 * b2 * b3) := by ring

private lemma p2_lt_1762_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1762 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1762) (b3 := 1764) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1451 * 1762 * 1764 ≤
      2 * (1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155) <
      (2 * n) * ((1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155) := by
    calc s * ((1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155)
        = s * (1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1451 * 1762 * 1764) := hlt
      _ ≤ n * (2 * (1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1450 * (1762 - 1) * (1764 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2239_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1453 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2239 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1453) (b3 := 2239) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1451 * 1453 * 2239 ≤
      2 * (1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155) <
      (2 * n) * ((1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155) := by
    calc s * ((1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155)
        = s * (1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1451 * 1453 * 2239) := hlt
      _ ≤ n * (2 * (1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1450 * (1453 - 1) * (2239 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1451, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   720080515, 432048309, 308605935, 196385595, 144016103, 102868645, 65461865, 61721187,
   39277119, 28055085, 20573729, 13092373, 9351695, 5611017, 1870339, 1675905,
   1488795, 558635, 496265, 335181, 297759, 239415, 212685, 152355,
   135345, 111727, 99253, 79805, 70895, 50785, 47883, 45115,
   42537, 30471, 27069, 21765, 19335, 15961, 14179, 10157,
   9023, 7255, 6445, 4353, 3867, 1451, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1451, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   928183783835, 556910270301, 397793050215, 253141031955, 185636756767, 132597683405, 84380343985, 79558610043,
   50628206391, 36163004565, 26519536681, 16876068797, 12054334855, 7232600913, 2410866971, 2160241545,
   1919056755, 720080515, 639685585, 432048309, 383811351, 308605935, 274150965, 196385595,
   174459705, 144016103, 127937117, 102868645, 91383655, 65461865, 61721187, 58153235,
   54830193, 39277119, 34891941, 28055085, 24922815, 20573729, 18276731, 13092373,
   11630647, 9351695, 8307605, 5611017, 4984563, 1870339, 1675905, 1661521,
   1488795, 558635, 496265, 335181, 297759, 239415, 212685, 152355,
   135345, 111727, 99253, 79805, 70895, 50785, 47883, 45115,
   42537, 30471, 27069, 21765, 19335, 15961, 14179, 10157,
   9023, 7255, 6445, 4353, 3867, 1451, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1451 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1044836827265, 626902096359, 447787211685, 284955498345, 208967365453, 149262403895, 94985166115, 89557442337,
   56991099669, 40707928335, 29852480779, 18997033223, 13569309445, 8141585667, 2713861889, 2431738155,
   2160241545, 810579385, 720080515, 486347631, 432048309, 347391165, 308605935, 221067105,
   196385595, 162115877, 144016103, 115797055, 102868645, 73689035, 69478233, 65461865,
   61721187, 44213421, 39277119, 31581015, 28055085, 23159411, 20573729, 14737807,
   13092373, 10527005, 9351695, 6316203, 5611017, 2105401, 1870339, 1675905,
   1488795, 558635, 496265, 335181, 297759, 239415, 212685, 152355,
   135345, 111727, 99253, 79805, 70895, 50785, 47883, 45115,
   42537, 30471, 27069, 21765, 19335, 15961, 14179, 10157,
   9023, 7255, 6445, 4353, 3867, 1451, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1451 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a) &&
  decide (1771 ≤ d1) &&
  decide (2155334775 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1771) && decide (S - 1771 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 9) && decide (317 ≤ iv.2)) &&
  (List.range 148).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1770) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1451,1,false)] 1453 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1451, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1451 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1451 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1762 := p2_lt_1762_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2239 := p3_lt_2239_u2 hp2_1453 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1453 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1451 ≤ 1451 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1451) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1451 * 1453 * 1455 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1451 * 1453 * 1455 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1451 ^ 3 ≤ 1451 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1451 ^ 3 * 1453 * 1455 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1451 ^ 3 * 1453 * 1455 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1451 ^ 2 * 1453 * 1455 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1451 ^ 2))
        (le_trans hp2_1453 hp2_le_pow)) (le_trans hp3_1455 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1451 ^ 2 * 1453 * 1455 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1451 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1451 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1771 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2155334775 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1771 ≤ t → t ≤ (∑ d ∈ A0, d) - 1771 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1771 := of_decide_eq_true hcond.1
    have hhi : S0 - 1771 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1771 (lifted interval) vs Δ < 1771 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1771 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1771 + p2 * 1771 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1453; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2155334775 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1771 + p3 * 1771 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1771 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1771 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 148 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1770: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1770 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 9 := of_decide_eq_true hcond.1
        have hhi : 317 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 9 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 317 := by clear * - hp2_1453 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1451,1,false)] 1453 2 (10^21) := boxC_u2.down

end Box1289x1451

namespace Box1289x1453

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound_u2 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
      (1288 * 1452 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1289 * 1453 * b2 * b3) := by
  have hA : sigmaPE_u2 1289 e * 1288 < 1289 ^ e * 1289 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1289) (by decide) le_rfl e
  have hB : sigmaPE_u2 1453 a1 * 1452 < 1453 ^ a1 * 1453 :=
    sigmaPE_mul_sub_lt_of_le_u2 (b := 1453) (by decide) le_rfl a1
  have h2 : sigmaPE_u2 p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 a2
  have h3 : sigmaPE_u2 p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) *
        (1288 * 1452 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE_u2 1289 e * 1288) * (sigmaPE_u2 1453 a1 * 1452)) *
          (sigmaPE_u2 p2 a2 * (b2 - 1))) * (sigmaPE_u2 p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1289 ^ e * 1289) * (1453 ^ a1 * 1453)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1289 * 1453 * b2 * b3) := by ring

private lemma p2_lt_1760_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p2 < 1760 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1760) (b3 := 1762) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1289 * 1453 * 1760 * 1762 ≤
      2 * (1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155) <
      (2 * n) * ((1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155) := by
    calc s * ((1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155)
        = s * (1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1453 * 1760 * 1762) := hlt
      _ ≤ n * (2 * (1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1452 * (1760 - 1) * (1762 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2230_u2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1455 ≤ p2)
    (hAb : 2 * (1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) :
    p3 < 2230 := by
  by_contra hge
  have hlt := tail_ratio_bound_u2 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1455) (b3 := 2230) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1289 * 1453 * 1455 * 2230 ≤
      2 * (1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155 := by norm_num
  set n := 1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3
  have hfin : s * ((1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155) <
      (2 * n) * ((1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155) := by
    calc s * ((1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155)
        = s * (1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155 := by ring
      _ < n * (2304 * 1289 * 1453 * 1455 * 2230) := hlt
      _ ≤ n * (2 * (1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1288 * 1452 * (1455 - 1) * (2230 - 1)) * 1155) := by ring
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

/-- Proper divisors of 1155 * 1289 * 1453, in decreasing order. -/
private def base11_u2 : List ℕ :=
  [
   721073045, 432643827, 309031305, 196656285, 144214609, 103010435, 65552095, 61806261,
   39331257, 28093755, 20602087, 13110419, 9364585, 5618751, 1872917, 1678215,
   1488795, 559405, 496265, 335643, 297759, 239745, 212685, 152565,
   135345, 111881, 99253, 79915, 70895, 50855, 47949, 45115,
   42537, 30513, 27069, 21795, 19335, 15983, 14179, 10171,
   9023, 7265, 6445, 4359, 3867, 1453, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 ^ 2 * 1453, in decreasing order. -/
private def base21_u2 : List ℕ :=
  [
   929463155005, 557677893003, 398341352145, 253489951365, 185892631001, 132780450715, 84496650455, 79668270429,
   50697990273, 36212850195, 26556090143, 16899330091, 12070950065, 7242570039, 2414190013, 2163219135,
   1919056755, 721073045, 639685585, 432643827, 383811351, 309031305, 274150965, 196656285,
   174459705, 144214609, 127937117, 103010435, 91383655, 65552095, 61806261, 58153235,
   54830193, 39331257, 34891941, 28093755, 24922815, 20602087, 18276731, 13110419,
   11630647, 9364585, 8307605, 5618751, 4984563, 1872917, 1678215, 1661521,
   1488795, 559405, 496265, 335643, 297759, 239745, 212685, 152565,
   135345, 111881, 99253, 79915, 70895, 50855, 47949, 45115,
   42537, 30513, 27069, 21795, 19335, 15983, 14179, 10171,
   9023, 7265, 6445, 4359, 3867, 1453, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of 1155 * 1289 * 1453 ^ 2, in decreasing order. -/
private def base12_u2 : List ℕ :=
  [
   1047719134385, 628631480631, 449022486165, 285741582105, 209543826877, 149674162055, 95247194035, 89804497233,
   57148316421, 40820226015, 29934832411, 19049438807, 13606742005, 8164045203, 2721348401, 2438446395,
   2163219135, 812815465, 721073045, 487689279, 432643827, 348349485, 309031305, 221676945,
   196656285, 162563093, 144214609, 116116495, 103010435, 73892315, 69669897, 65552095,
   61806261, 44335389, 39331257, 31668135, 28093755, 23223299, 20602087, 14778463,
   13110419, 10556045, 9364585, 6333627, 5618751, 2111209, 1872917, 1678215,
   1488795, 559405, 496265, 335643, 297759, 239745, 212685, 152565,
   135345, 111881, 99253, 79915, 70895, 50855, 47949, 45115,
   42537, 30513, 27069, 21795, 19335, 15983, 14179, 10171,
   9023, 7265, 6445, 4359, 3867, 1453, 1289, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def baseOf_u2 : ℕ → ℕ → List ℕ
  | 2, _ => base21_u2
  | _, 2 => base12_u2
  | _, _ => base11_u2

private def checkPair_u2 (e a : ℕ) : Bool :=
  let L := baseOf_u2 e a
  let S := L.sum
  let d1 := 1155 * 1289 ^ e * 1453 ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a) &&
  decide (1771 ≤ d1) &&
  decide (2158301505 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1771) && decide (S - 1771 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 11) && decide (315 ≤ iv.2)) &&
  (List.range 148).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 1770) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def all_okC_u2 : PLift ([(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true) := ⟨by
  decide +kernel⟩
private lemma all_ok_u2 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair_u2 q.1 q.2) = true := all_okC_u2.down

/- ### Part 5: Main theorem -/

private def boxC_u2 : PLift (Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1453,1,false)] 1455 2 (10^21)) := ⟨by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1289, e), (1453, a1)]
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
  have hn_eq : n = 1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 1289 e * (sigmaPE_u2 1453 a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1289) e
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
  have hAb_raw : 2 * (1155 * 1289 ^ e * 1453 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1760 := p2_lt_1760_u2 hp23 hAb_raw
  have hp3_lt : p3 < 2230 := p3_lt_2230_u2 hp2_1455 hAb_raw
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two_u2 hp2_1455 (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1289 ≤ 1289 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1289) he_lo
  have hB_le_pow : 1453 ≤ 1453 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1453) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1289 ^ 3 ≤ 1289 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 ^ 3 * 1453 * 1455 * 1457 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 3 * 1453 * 1455 * 1457 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1453 ^ 3 ≤ 1453 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1289 * 1453 ^ 3 * 1455 * 1457 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 * 1453 ^ 3 * 1455 * 1457 := by norm_num [LIMIT_u2]
    have : n < LIMIT_u2 := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1289 ^ 2 * 1453 ^ 2 * 1455 * 1457 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1289 ^ 2 * 1453 ^ 2))
        (le_trans hp2_1455 hp2_le_pow)) (le_trans hp3_1457 hp3_le_pow)
    have h2 : LIMIT_u2 ≤ 1155 * 1289 ^ 2 * 1453 ^ 2 * 1455 * 1457 := by norm_num [LIMIT_u2]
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
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1289))).mul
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
  set d1 := 1155 * 1289 ^ e * 1453 ^ a1 with hd1_def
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 1289 e * sigmaPE_u2 1453 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1771 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 2158301505 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1771 ≤ t → t ≤ (∑ d ∈ A0, d) - 1771 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1771 := of_decide_eq_true hcond.1
    have hhi : S0 - 1771 ≤ iv.2 := of_decide_eq_true hcond.2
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
  -- Main case split: Δ ≥ 1771 (lifted interval) vs Δ < 1771 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1771 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1771 + p2 * 1771 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym_u2 (by decide) (by clear * - hp2_1455; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2158301505 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos_u2 p2 a2))
      have hstep3 : 2 * 1771 + p3 * 1771 ≤ (∑ d ∈ A1, d) + 1 := by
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - 1771 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1771 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 148 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Δ = 1770: cover Δ - p2 by A0 and add p2
        have hD : Δ = 1770 := of_decide_eq_true hexcept
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 11 := of_decide_eq_true hcond.1
        have hhi : 315 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 11 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 315 := by clear * - hp2_1455 hD; omega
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

lemma box_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1453,1,false)] 1455 2 (10^21) := boxC_u2.down

end Box1289x1453

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma link_u2
    (h1381 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1381,1,false)] 1383 2 (10^21))
    (h1399 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1399,1,false)] 1401 2 (10^21))
    (h1409 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1409,1,false)] 1411 2 (10^21))
    (h1423 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1423,1,false)] 1425 2 (10^21))
    (h1427 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1427,1,false)] 1429 2 (10^21))
    (h1429 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1429,1,false)] 1431 2 (10^21))
    (h1433 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1433,1,false)] 1435 2 (10^21))
    (h1439 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1439,1,false)] 1441 2 (10^21))
    (h1447 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1447,1,false)] 1449 2 (10^21))
    (h1451 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1451,1,false)] 1453 2 (10^21))
    (h1453 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1453,1,false)] 1455 2 (10^21))
    (hrest3 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1455 3 (10^21)) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1375 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1455 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433 ∨ q = 1439 ∨ q = 1447 ∨ q = 1451 ∨ q = 1453 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 687 ≤ k := by omega
    have hk2 : k ≤ 726 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have key := h1451 (xs ++ [(1451, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1451 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1453 (xs ++ [(1453, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1453 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Link1289

private theorem h_1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1_H4_R1.H1 := by
  intro hrest
  exact Erdos470Link1289.link_u2 Erdos470Link1289.Box1289x1381.box_u2 Erdos470Link1289.Box1289x1399.box_u2 Erdos470Link1289.Box1289x1409.box_u2 Erdos470Link1289.Box1289x1423.box_u2 Erdos470Link1289.Box1289x1427.box_u2 Erdos470Link1289.Box1289x1429.box_u2 Erdos470Link1289.Box1289x1433.box_u2 Erdos470Link1289.Box1289x1439.box_u2 Erdos470Link1289.Box1289x1447.box_u2 Erdos470Link1289.Box1289x1451.box_u2 Erdos470Link1289.Box1289x1453.box_u2 hrest

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3.R2.H3.R1.H4.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3.R2.H3.R1.H4.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the single slot after the prefix 3, 5, 7, 11, 1289, with the next tail prime at least 1455.
-- Thanks: the pure-ℕ sigmaPE_u4 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs of sibling steps (pull requests 235310 and 235023); the box method
-- (certificate search) is also bdolan02's.

/-!
n = 1155 · 1289^e · q1^b1 · q2^b2 · q3^b3 with 1455 ≤ q1 < q2 < q3.
If q1 ≥ 1643, the abundancy bound fails, so n is not abundant.
Otherwise q1 is a prime in [1455, 1643) and the two-prime box (1289, q1) closes it: abundance caps the last
two primes, n < 10^21 bounds the exponents, and interval lists of proper divisors cover σ(n) - 2n,
so n is pseudoperfect, not weird. All box data is checked by one kernel computation; the divisor lists
are generated and validated inside it.
-/

namespace Erdos470Single1289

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

private def ok1459C_u4 : PLift (certOK_u4 1289 [1459, 1756, 2202, 1759, 1758, 3, 297, 147, 2167201695] = true) := ⟨by decide +kernel⟩
private lemma ok1459_u4 : certOK_u4 1289 [1459, 1756, 2202, 1759, 1758, 3, 297, 147, 2167201695] = true := ok1459C_u4.down

private def ok1471C_u4 : PLift (certOK_u4 1289 [1471, 1747, 2149, 1759, 1758, 12, 285, 147, 2185002075] = true) := ⟨by decide +kernel⟩
private lemma ok1471_u4 : certOK_u4 1289 [1471, 1747, 2149, 1759, 1758, 12, 285, 147, 2185002075] = true := ok1471C_u4.down

private def ok1481C_u4 : PLift (certOK_u4 1289 [1481, 1740, 2108, 1747, 1746, 7, 263, 146, 2199835725] = true) := ⟨by decide +kernel⟩
private lemma ok1481_u4 : certOK_u4 1289 [1481, 1740, 2108, 1747, 1746, 7, 263, 146, 2199835725] = true := ok1481C_u4.down

private def ok1483C_u4 : PLift (certOK_u4 1289 [1483, 1739, 2100, 1747, 1746, 8, 261, 146, 2202802455] = true) := ⟨by decide +kernel⟩
private lemma ok1483_u4 : certOK_u4 1289 [1483, 1739, 2100, 1747, 1746, 8, 261, 146, 2202802455] = true := ok1483C_u4.down

private def ok1487C_u4 : PLift (certOK_u4 1289 [1487, 1736, 2084, 1747, 1746, 11, 257, 146, 2208735915] = true) := ⟨by decide +kernel⟩
private lemma ok1487_u4 : certOK_u4 1289 [1487, 1736, 2084, 1747, 1746, 11, 257, 146, 2208735915] = true := ok1487C_u4.down

private def ok1489C_u4 : PLift (certOK_u4 1289 [1489, 1735, 2076, 1747, 1746, 12, 255, 146, 2211702645] = true) := ⟨by decide +kernel⟩
private lemma ok1489_u4 : certOK_u4 1289 [1489, 1735, 2076, 1747, 1746, 12, 255, 146, 2211702645] = true := ok1489C_u4.down

private def ok1493C_u4 : PLift (certOK_u4 1289 [1493, 1732, 2061, 1735, 1734, 3, 239, 145, 2217636105] = true) := ⟨by decide +kernel⟩
private lemma ok1493_u4 : certOK_u4 1289 [1493, 1732, 2061, 1735, 1734, 3, 239, 145, 2217636105] = true := ok1493C_u4.down

private def ok1499C_u4 : PLift (certOK_u4 1289 [1499, 1728, 2038, 1735, 1734, 7, 233, 145, 2226536295] = true) := ⟨by decide +kernel⟩
private lemma ok1499_u4 : certOK_u4 1289 [1499, 1728, 2038, 1735, 1734, 7, 233, 145, 2226536295] = true := ok1499C_u4.down

private def ok1511C_u4 : PLift (certOK_u4 1289 [1511, 1720, 1995, 1723, 1722, 3, 209, 144, 2244336675] = true) := ⟨by decide +kernel⟩
private lemma ok1511_u4 : certOK_u4 1289 [1511, 1720, 1995, 1723, 1722, 3, 209, 144, 2244336675] = true := ok1511C_u4.down

private def ok1523C_u4 : PLift (certOK_u4 1289 [1523, 1713, 1954, 1723, 1722, 10, 197, 144, 2262137055] = true) := ⟨by decide +kernel⟩
private lemma ok1523_u4 : certOK_u4 1289 [1523, 1713, 1954, 1723, 1722, 10, 197, 144, 2262137055] = true := ok1523C_u4.down

private def ok1531C_u4 : PLift (certOK_u4 1289 [1531, 1707, 1929, 1711, 1710, 4, 177, 143, 2274003975] = true) := ⟨by decide +kernel⟩
private lemma ok1531_u4 : certOK_u4 1289 [1531, 1707, 1929, 1711, 1710, 4, 177, 143, 2274003975] = true := ok1531C_u4.down

private def ok1543C_u4 : PLift (certOK_u4 1289 [1543, 1700, 1892, 1711, 1710, 11, 165, 143, 2291804355] = true) := ⟨by decide +kernel⟩
private lemma ok1543_u4 : certOK_u4 1289 [1543, 1700, 1892, 1711, 1710, 11, 165, 143, 2291804355] = true := ok1543C_u4.down

private def ok1549C_u4 : PLift (certOK_u4 1289 [1549, 1696, 1874, 1699, 1698, 3, 147, 142, 2300704545] = true) := ⟨by decide +kernel⟩
private lemma ok1549_u4 : certOK_u4 1289 [1549, 1696, 1874, 1699, 1698, 3, 147, 142, 2300704545] = true := ok1549C_u4.down

private def ok1553C_u4 : PLift (certOK_u4 1289 [1553, 1694, 1862, 1699, 1698, 5, 143, 142, 2306638005] = true) := ⟨by decide +kernel⟩
private lemma ok1553_u4 : certOK_u4 1289 [1553, 1694, 1862, 1699, 1698, 5, 143, 142, 2306638005] = true := ok1553C_u4.down

private def ok1559C_u4 : PLift (certOK_u4 1289 [1559, 1691, 1845, 1699, 1698, 8, 137, 142, 2315538195] = true) := ⟨by decide +kernel⟩
private lemma ok1559_u4 : certOK_u4 1289 [1559, 1691, 1845, 1699, 1698, 8, 137, 142, 2315538195] = true := ok1559C_u4.down

private def ok1567C_u4 : PLift (certOK_u4 1289 [1567, 1686, 1823, 1699, 1698, 13, 129, 142, 2327405115] = true) := ⟨by decide +kernel⟩
private lemma ok1567_u4 : certOK_u4 1289 [1567, 1686, 1823, 1699, 1698, 13, 129, 142, 2327405115] = true := ok1567C_u4.down

private def ok1571C_u4 : PLift (certOK_u4 1289 [1571, 1684, 1813, 1687, 1686, 3, 113, 141, 2333338575] = true) := ⟨by decide +kernel⟩
private lemma ok1571_u4 : certOK_u4 1289 [1571, 1684, 1813, 1687, 1686, 3, 113, 141, 2333338575] = true := ok1571C_u4.down

private def ok1579C_u4 : PLift (certOK_u4 1289 [1579, 1679, 1792, 1687, 1686, 8, 105, 141, 2345205495] = true) := ⟨by decide +kernel⟩
private lemma ok1579_u4 : certOK_u4 1289 [1579, 1679, 1792, 1687, 1686, 8, 105, 141, 2345205495] = true := ok1579C_u4.down

private def ok1583C_u4 : PLift (certOK_u4 1289 [1583, 1677, 1781, 1687, 1686, 10, 101, 141, 2351138955] = true) := ⟨by decide +kernel⟩
private lemma ok1583_u4 : certOK_u4 1289 [1583, 1677, 1781, 1687, 1686, 10, 101, 141, 2351138955] = true := ok1583C_u4.down

private def ok1597C_u4 : PLift (certOK_u4 1289 [1597, 1669, 1747, 1675, 1674, 6, 75, 140, 2371906065] = true) := ⟨by decide +kernel⟩
private lemma ok1597_u4 : certOK_u4 1289 [1597, 1669, 1747, 1675, 1674, 6, 75, 140, 2371906065] = true := ok1597C_u4.down

private def ok1601C_u4 : PLift (certOK_u4 1289 [1601, 1667, 1738, 1675, 1674, 8, 71, 140, 2377839525] = true) := ⟨by decide +kernel⟩
private lemma ok1601_u4 : certOK_u4 1289 [1601, 1667, 1738, 1675, 1674, 8, 71, 140, 2377839525] = true := ok1601C_u4.down

private def ok1607C_u4 : PLift (certOK_u4 1289 [1607, 1664, 1724, 1675, 1674, 11, 65, 140, 2386739715] = true) := ⟨by decide +kernel⟩
private lemma ok1607_u4 : certOK_u4 1289 [1607, 1664, 1724, 1675, 1674, 11, 65, 140, 2386739715] = true := ok1607C_u4.down

private def ok1609C_u4 : PLift (certOK_u4 1289 [1609, 1663, 1719, 1675, 1674, 12, 63, 140, 2389706445] = true) := ⟨by decide +kernel⟩
private lemma ok1609_u4 : certOK_u4 1289 [1609, 1663, 1719, 1675, 1674, 12, 63, 140, 2389706445] = true := ok1609C_u4.down

private def ok1613C_u4 : PLift (certOK_u4 1289 [1613, 1660, 1710, 1663, 1662, 3, 47, 139, 2395639905] = true) := ⟨by decide +kernel⟩
private lemma ok1613_u4 : certOK_u4 1289 [1613, 1660, 1710, 1663, 1662, 3, 47, 139, 2395639905] = true := ok1613C_u4.down

private def ok1619C_u4 : PLift (certOK_u4 1289 [1619, 1657, 1697, 1663, 1662, 6, 41, 139, 2404540095] = true) := ⟨by decide +kernel⟩
private lemma ok1619_u4 : certOK_u4 1289 [1619, 1657, 1697, 1663, 1662, 6, 41, 139, 2404540095] = true := ok1619C_u4.down

private def ok1621C_u4 : PLift (certOK_u4 1289 [1621, 1656, 1692, 1663, 1662, 7, 39, 139, 2407506825] = true) := ⟨by decide +kernel⟩
private lemma ok1621_u4 : certOK_u4 1289 [1621, 1656, 1692, 1663, 1662, 7, 39, 139, 2407506825] = true := ok1621C_u4.down

private def ok1627C_u4 : PLift (certOK_u4 1289 [1627, 1653, 1679, 1663, 1662, 10, 33, 139, 2416407015] = true) := ⟨by decide +kernel⟩
private lemma ok1627_u4 : certOK_u4 1289 [1627, 1653, 1679, 1663, 1662, 10, 33, 139, 2416407015] = true := ok1627C_u4.down

private def ok1637C_u4 : PLift (certOK_u4 1289 [1637, 1648, 1659, 1651, 1650, 3, 11, 138, 2431240665] = true) := ⟨by decide +kernel⟩
private lemma ok1637_u4 : certOK_u4 1289 [1637, 1648, 1659, 1651, 1650, 3, 11, 138, 2431240665] = true := ok1637C_u4.down

private lemma window_ok_u4 : windowOK_u4 1289 1455 1643 [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637] = true := by decide +kernel

private lemma boxes_u4 : ∀ q ∈ [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637], Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(q,1,false)]
    (q + 2) 2 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG_u4 ok1459_u4, boxG_u4 ok1471_u4, boxG_u4 ok1481_u4, boxG_u4 ok1483_u4, boxG_u4 ok1487_u4, boxG_u4 ok1489_u4, boxG_u4 ok1493_u4, boxG_u4 ok1499_u4, boxG_u4 ok1511_u4, boxG_u4 ok1523_u4, boxG_u4 ok1531_u4, boxG_u4 ok1543_u4, boxG_u4 ok1549_u4, boxG_u4 ok1553_u4, boxG_u4 ok1559_u4, boxG_u4 ok1567_u4, boxG_u4 ok1571_u4, boxG_u4 ok1579_u4, boxG_u4 ok1583_u4, boxG_u4 ok1597_u4, boxG_u4 ok1601_u4, boxG_u4 ok1607_u4, boxG_u4 ok1609_u4, boxG_u4 ok1613_u4, boxG_u4 ok1619_u4, boxG_u4 ok1621_u4, boxG_u4 ok1627_u4, boxG_u4 ok1637_u4]

end Erdos470Single1289

private theorem h_3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1_H4_R1.H2 := Erdos470Single1289.linkG_u4 Erdos470Single1289.window_ok_u4 Erdos470Single1289.boxes_u4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1.H4 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1_H4_R1.main h_1 h_3
