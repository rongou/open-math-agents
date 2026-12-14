import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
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
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1223 1229 5 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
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
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1229 1231 5 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro hband1 hband2 xs ys hu hm hp n hlt hw hproper
  cases ys with
  | nil => have hlen := hm.2.2; simp at hlen
  | cons y ys =>
    rcases hm with ⟨hs, ht, hlen⟩
    by_cases h1 : y.1 < 1229
    · exact hband1 xs (y :: ys) (Or.inr (by simpa using h1))
        ⟨hs, ht, hlen⟩ hp hlt hw hproper
    ·
      exact hband2 xs (y :: ys) hu ⟨hs, ⟨Nat.le_of_not_gt h1, ht.2⟩, hlen⟩ hp hlt hw hproper

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1:
-- hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1223, 1229).
-- Thanks: the pure-ℕ sigmaPE_u2 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes and a congruence filter.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1223 ≤ A < 1229 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n that are 0 mod 9, or not divisible by a prime
q in {5, 7, 11} dividing σ(A)σ(B), cannot occur (q divides both σ(n) and n). Other small values
not covered directly are listed as exceptions and each is covered by adding the prime p2 (or p3)
to a subset. All box data is checked by kernel computation; the divisor lists are generated and
validated inside it.
-/

namespace Erdos470Band1223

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



/- ### Part 5: The box for symbolic primes (A, B), checked by one Boolean certificate -/

private lemma ratio4_u2 {p1 p2 p3 p4 e1 e2 e3 e4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 2304 * b1 * b2 * b3 * b4 ≤ 2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 1155) :
    2304 * sigmaPE_u2 p1 e1 * sigmaPE_u2 p2 e2 * sigmaPE_u2 p3 e3 * sigmaPE_u2 p4 e4 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
  have h1 := sigmaPE_mul_sub_lt_of_le_u2 hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le_u2 hb4 hp4 e4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
  set s := sigmaPE_u2 p1 e1 * sigmaPE_u2 p2 e2 * sigmaPE_u2 p3 e3 * sigmaPE_u2 p4 e4 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4) := by
    calc s * M = sigmaPE_u2 p1 e1 * (b1 - 1) * (sigmaPE_u2 p2 e2 * (b2 - 1)) * (sigmaPE_u2 p3 e3 * (b3 - 1)) *
          (sigmaPE_u2 p4 e4 * (b4 - 1)) := by rw [hs, hM]; ring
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
  calc 2304 * sigmaPE_u2 p1 e1 * sigmaPE_u2 p2 e2 * sigmaPE_u2 p3 e3 * sigmaPE_u2 p4 e4 = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by rw [hN]; ring

private lemma sigma_tail_lt_twoG_u2 {C p2 a2 p3 a3 : ℕ} (hC : 2 ≤ C) (hCC : C * C ≤ 2 * ((C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE_u2 p2 a2 * (C - 1) < p2 ^ a2 * C := sigmaPE_mul_sub_lt_of_le_u2 hC hp2 a2
  have hq3 : sigmaPE_u2 p3 a3 * (C - 1) < p3 ^ a3 * C := sigmaPE_mul_sub_lt_of_le_u2 hC hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * ((C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3) * (C * C) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) * ((C - 1) * (C - 1))
        = (sigmaPE_u2 p2 a2 * (C - 1)) * (sigmaPE_u2 p3 a3 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (C * C) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * ((C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3) * (C * C)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * ((C - 1) * (C - 1))) := Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * ((C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def covd_u2 (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec_u2 {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs_u2 S ivs)
    (h : covd_u2 ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private def smallF_u2 (m : ℕ) : Bool :=
  (List.range 64).any (fun d => decide (2 ≤ d) && decide (d < m) && decide (m % d = 0))

private lemma smallF_spec_u2 {m : ℕ} (hp : m.Prime) (h : smallF_u2 m = true) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hd2, hdq⟩, hdm⟩ := hd
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h | h <;> omega

private def exOK_u2 (ivs : List (ℕ × ℕ)) (C cap2 cap3 t : ℕ) : Bool :=
  (List.range (cap2 - C)).all (fun i =>
    smallF_u2 (C + i) || (decide (C + i ≤ t) && covd_u2 ivs (t - (C + i))) ||
    (decide (cap3 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 ≤ t + 1 - cap3) && decide (t - (C + i) - 1 ≤ iv.2))))

private def checkPairG_u2 (A B LL K Smin cap2 cap3 : ℕ) (exs : List ℕ) (L : List ℕ) (e a : ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A ^ e * B ^ a
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 A e * sigmaPE_u2 B a) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOK_u2 ivs (B + 2) cap2 cap3 t) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    exs.any (fun x => decide (t = x)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum_u2 (A B cap2 cap3 LL K Smin : ℕ) : Prop :=
  1155 < A ∧ A < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ 2 ≤ cap2 ∧ 2 ≤ cap3 ∧
  2304 * A * B * cap2 * (cap2 + 2) ≤ 2 * ((A - 1) * (B - 1) * (cap2 - 1) * (cap2 + 2 - 1)) * 1155 ∧
  2304 * A * B * (B + 2) * cap3 ≤ 2 * ((A - 1) * (B - 1) * (B + 2 - 1) * (cap3 - 1)) * 1155 ∧
  1000000000000000000000 ≤ 1155 * A ^ 3 * B * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A * B ^ 3 * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A ^ 2 * B ^ 2 * (B + 2) * (B + 4) ∧
  (B + 2) * (B + 2) ≤ 2 * ((B + 2 - 1) * (B + 2 - 1)) ∧
  2 ≤ LL ∧ LL ≤ 12 * K + 6 ∧
  2 * LL + cap2 * LL ≤ Smin + 1 ∧ 2 * LL + cap3 * LL ≤ Smin * (B + 2) + 1

private def boxNumD_u2 (A B cap2 cap3 LL K Smin : ℕ) :
    Decidable (boxNum_u2 A B cap2 cap3 LL K Smin) := by
  delta boxNum_u2; infer_instance

private def boxOK_u2 (A B cap2 cap3 LL K Smin : ℕ) (exs b11 b21 b12 : List ℕ) : Bool :=
  @decide (boxNum_u2 A B cap2 cap3 LL K Smin) (boxNumD_u2 A B cap2 cap3 LL K Smin) &&
  checkPairG_u2 A B LL K Smin cap2 cap3 exs b11 1 1 &&
  checkPairG_u2 A B LL K Smin cap2 cap3 exs b21 2 1 &&
  checkPairG_u2 A B LL K Smin cap2 cap3 exs b12 1 2

private lemma boxG_u2 {A B cap2 cap3 LL K Smin : ℕ} {exs b11 b21 b12 : List ℕ}
    (hok : boxOK_u2 A B cap2 cap3 LL K Smin exs b11 b21 b12 = true) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 2 (10^21) := by
  simp only [boxOK_u2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnumb, hc11⟩, hc21⟩, hc12⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap3_2, hcap2, hcap3, hlimA, hlimB, hlimAB, hCC,
    hLL2, hLLK, hstep2c, hstep3c⟩ :=
    @of_decide_eq_true _ (boxNumD_u2 A B cap2 cap3 LL K Smin) hnumb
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 A e * (sigmaPE_u2 B a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by ring
      _ = 2304 * sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by rw [hc]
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < cap2 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio4_u2 (b1 := A) (b2 := B) (b3 := cap2) (b4 := cap2 + 2)
      (by omega) (by omega) hcap2_2 (by omega) le_rfl le_rfl (by omega) (by omega) hcap2))
  have hp3_lt : p3 < cap3 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio4_u2 (b1 := A) (b2 := B) (b3 := B + 2) (b4 := cap3)
      (by omega) (by omega) (by omega) hcap3_2 le_rfl le_rfl hp2_C (by omega) hcap3))
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_twoG_u2 (C := B + 2) (by omega) hCC hp2_C (by omega)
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
  obtain ⟨L0, hck⟩ : ∃ L, checkPairG_u2 A B LL K Smin cap2 cap3 exs L e a1 = true := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨b11, hc11⟩, ⟨b21, hc21⟩, ⟨b12, hc12⟩]
  dsimp only [checkPairG_u2] at hck
  set S0 := L0.sum
  set d1 := 1155 * A ^ e * B ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hexs_all⟩, hsmall_all⟩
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 A e * sigmaPE_u2 B a1 := of_decide_eq_true hsig_b
  have hd1_ge : LL ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : Smin ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3) := by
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
        cover_mul_prime_pow_sym_u2 hLLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : Smin * (B + 2) ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact Nat.mul_le_mul hS0_ge (le_trans hp2_C (le_trans hp2_le_pow (sigmaPE_ge_pow_u2 p2 a2)))
      have hstep3 : 2 * LL + p3 * LL ≤ (∑ d ∈ A1, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp3_lt.le
        omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 hLLpos (by omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE_u2 p3 a3 - LL := by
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
        have hex : exOK_u2 ivs0 (B + 2) cap2 cap3 t0 = true := List.all_eq_true.mp hexs_all t0 ht0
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
        · exact (smallF_spec_u2 hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec_u2 hvalid0 (by rw [hD]; exact hcv))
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
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)


/- ### Part 6: Divisor lists generated in the kernel, the tail bound and the window -/

private def divs1155_u2 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def insDesc_u2 (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y < x then x :: y :: ys else y :: insDesc_u2 x ys

private def sortDesc_u2 : List ℕ → List ℕ
  | [] => []
  | x :: xs => insDesc_u2 x (sortDesc_u2 xs)

private def genBase_u2 (A B e a : ℕ) : List ℕ :=
  sortDesc_u2 (((List.range (e + 1)).flatMap fun i => (List.range (a + 1)).flatMap fun j =>
    divs1155_u2.map fun d => d * A ^ i * B ^ j).filter (fun d => decide (d ≠ 1155 * A ^ e * B ^ a)))

private def certOK_u2 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK_u2 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.drop 6)
    (genBase_u2 A (c.getD 0 0) 1 1) (genBase_u2 A (c.getD 0 0) 2 1) (genBase_u2 A (c.getD 0 0) 1 2)

private def tailNum_u2 (A Q : ℕ) : Prop :=
  1155 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
  2304 * A * Q * (Q + 2) * (Q + 4) ≤ 2 * ((A - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155

private def tailNumD_u2 (A Q : ℕ) : Decidable (tailNum_u2 A Q) := by
  delta tailNum_u2; infer_instance

private def tailOK_u2 (A Q : ℕ) : Bool := @decide (tailNum_u2 A Q) (tailNumD_u2 A Q)

private lemma tailG_u2 {A Q : ℕ} (hok : tailOK_u2 A Q = true) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] Q 3 (10^21) := by
  obtain ⟨hA1155, _, hQ2, hc⟩ := @of_decide_eq_true _ (tailNumD_u2 A Q) hok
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 A e * (sigmaPE_u2 q1 b1 * (sigmaPE_u2 q2 b2 * (sigmaPE_u2 q3 b3 * 1)))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 := by ring
      _ = 2304 * sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 := by rw [hc]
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  exact absurd hAb_raw (not_lt.mpr (ratio4_u2 (b1 := A) (b2 := Q) (b3 := Q + 2) (b4 := Q + 4)
    (by omega) hQ2 (by omega) (by omega) le_rfl hq1 (by omega) (by omega) hc))

private def winBody_u2 (Q : ℕ) (Bs : List ℕ) (m : ℕ) : Bool :=
  decide (Q ≤ m) ||
  smallF_u2 m || Bs.contains m

private def windowOK_u2 (A HI Q : ℕ) (Bs : List ℕ) : Bool :=
  tailOK_u2 A Q && decide (HI % 2 = 1) &&
  (List.range ((Q - HI) / 2 + 1)).all (fun k => winBody_u2 Q Bs (HI + 2 * k))

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

private lemma linkG_u2 {A HI Q : ℕ} {Bs : List ℕ} (hok : windowOK_u2 A HI Q Bs = true)
    (hbox : ∀ q ∈ Bs, Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q,1,false)]
      (q + 2) 2 (10^21)) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 3 (10^21) := by
  simp only [windowOK_u2, Bool.and_eq_true] at hok
  obtain ⟨⟨htail, hHIodd⟩, hwin⟩ := hok
  have hHI : HI % 2 = 1 := of_decide_eq_true hHIodd
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : Q ≤ q
  · exact tailG_u2 htail xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  obtain ⟨j, hj⟩ := hqodd
  have hk : (q - HI) / 2 ∈ List.range ((Q - HI) / 2 + 1) := List.mem_range.mpr (by omega)
  have hm : HI + 2 * ((q - HI) / 2) = q := by omega
  have hck := List.all_eq_true.mp hwin _ hk
  rw [hm] at hck
  simp only [winBody_u2, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) hbig
  · exact (smallF_spec_u2 hqp hsmall).elim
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

private lemma ratio5_u2 {p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4) (hb5 : 2 ≤ b5)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) (hp5 : b5 ≤ p5)
    (hconst : 2304 * b1 * b2 * b3 * b4 * b5 ≤
      2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) * 1155) :
    2304 * sigmaPE_u2 p1 e1 * sigmaPE_u2 p2 e2 * sigmaPE_u2 p3 e3 * sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le_u2 hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le_u2 hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le_u2 hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le_u2 hb4 hp4 e4
  have h5 := sigmaPE_mul_sub_lt_of_le_u2 hb5 hp5 e5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h5
  set s := sigmaPE_u2 p1 e1 * sigmaPE_u2 p2 e2 * sigmaPE_u2 p3 e3 * sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4 * b5) := by
    calc s * M = sigmaPE_u2 p1 e1 * (b1 - 1) * (sigmaPE_u2 p2 e2 * (b2 - 1)) * (sigmaPE_u2 p3 e3 * (b3 - 1)) *
          (sigmaPE_u2 p4 e4 * (b4 - 1)) * (sigmaPE_u2 p5 e5 * (b5 - 1)) := by rw [hs, hM]; ring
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
  calc 2304 * sigmaPE_u2 p1 e1 * sigmaPE_u2 p2 e2 * sigmaPE_u2 p3 e3 * sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5
        = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by rw [hN]; ring

private lemma sigma_tail3_u2 {C p2 a2 p3 a3 p4 a4 : ℕ} (hC : 2 ≤ C)
    (hCC : C * C * C ≤ 2 * ((C - 1) * (C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) (hp4 : C ≤ p4) :
    sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hq2 := sigmaPE_mul_sub_lt_of_le_u2 hC hp2 a2
  have hq3 := sigmaPE_mul_sub_lt_of_le_u2 hC hp3 a3
  have hq4 := sigmaPE_mul_sub_lt_of_le_u2 hC hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq2 hq3) hq4
  have h1 : (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) * ((C - 1) * (C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by
    calc (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) * ((C - 1) * (C - 1) * (C - 1))
        = (sigmaPE_u2 p2 a2 * (C - 1)) * (sigmaPE_u2 p3 a3 * (C - 1)) * (sigmaPE_u2 p4 a4 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) * (p4 ^ a4 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) ≤
      (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C)
        ≤ (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * ((C - 1) * (C - 1) * (C - 1))) :=
          Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def filt_u2 (A B t : ℕ) : Bool :=
  (decide (t % 9 = 0) && decide (A % 3 ≠ 0) && decide (B % 3 ≠ 0)) ||
  (decide (sigmaPE_u2 A 1 * sigmaPE_u2 B 1 % 5 = 0) && decide (t % 5 ≠ 0)) ||
  (decide (sigmaPE_u2 A 1 * sigmaPE_u2 B 1 % 7 = 0) && decide (t % 7 ≠ 0)) ||
  (decide (sigmaPE_u2 A 1 * sigmaPE_u2 B 1 % 11 = 0) && decide (t % 11 ≠ 0))

/-- A value D = σ(n) - 2n with filt_u2 A B D = true is impossible: 9 divides σ(n) but not 2n, and a
prime q in {5, 7, 11} dividing σ(A)σ(B) divides both σ(n) and n but not D. -/
private lemma filt_spec_u2 {A B P Y D : ℕ} (hP3 : ¬ 3 ∣ P)
    (hD : D + 2 * (1155 * (A * B * P)) = 2304 * ((sigmaPE_u2 A 1 * sigmaPE_u2 B 1) * Y))
    (hf : filt_u2 A B D = true) : False := by
  simp only [filt_u2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ((⟨⟨h9, hA3⟩, hB3⟩ | ⟨h5, h5'⟩) | ⟨h7, h7'⟩) | ⟨h11, h11'⟩
  · have hX : ¬ 3 ∣ A * B * P := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with hAB | hP
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hAB with hA | hB
        · omega
        · omega
      · exact hP3 hP
    generalize A * B * P = X at hD hX
    generalize sigmaPE_u2 A 1 * sigmaPE_u2 B 1 * Y = Z at hD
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

private def checkPairG3_u2 (A B LL K Smin cap2 cap3 : ℕ) (exs : List ℕ) (L : List ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A * B
  let ivs := subsetSumIvs_u2 L
  nodupBool_u2 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u2 A 1 * sigmaPE_u2 B 1) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOK_u2 ivs (B + 2) cap2 cap3 t) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    exs.any (fun x => decide (t = x)) || filt_u2 A B t ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum3_u2 (A B cap2 cap3 cap4 LL K Smin : ℕ) : Prop :=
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

private def boxNum3D_u2 (A B cap2 cap3 cap4 LL K Smin : ℕ) :
    Decidable (boxNum3_u2 A B cap2 cap3 cap4 LL K Smin) := by
  delta boxNum3_u2; infer_instance

private def boxOK3_u2 (A B cap2 cap3 cap4 LL K Smin : ℕ) (exs L : List ℕ) : Bool :=
  @decide (boxNum3_u2 A B cap2 cap3 cap4 LL K Smin) (boxNum3D_u2 A B cap2 cap3 cap4 LL K Smin) &&
  checkPairG3_u2 A B LL K Smin cap2 cap3 exs L

private lemma boxG3_u2 {A B cap2 cap3 cap4 LL K Smin : ℕ} {exs L0 : List ℕ}
    (hok : boxOK3_u2 A B cap2 cap3 cap4 LL K Smin exs L0 = true) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 3 (10^21) := by
  simp only [boxOK3_u2, Bool.and_eq_true] at hok
  obtain ⟨hnumb, hck⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap2, hcap3, hcap4, hlimA, hlimB, hCCC,
    hLL2, hLLK, hstep2c, hstep3c, hstep4c⟩ :=
    @of_decide_eq_true _ (boxNum3D_u2 A B cap2 cap3 cap4 LL K Smin) hnumb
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 A e * (sigmaPE_u2 B a1 * (sigmaPE_u2 p2 a2 * (sigmaPE_u2 p3 a3 * (sigmaPE_u2 p4 a4 * 1))))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 := by ring
      _ = 2304 * sigmaPE_u2 A e * sigmaPE_u2 B a1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 := by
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
      2304 * sigmaPE_u2 A 1 * sigmaPE_u2 B 1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 := hsig_eq0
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
      2304 * sigmaPE_u2 A 1 * sigmaPE_u2 B 1 * sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 := by
    rw [← hn_eq0, ← hsig_eq0]; exact hAb_div
  have hp2_lt : p2 < cap2 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio5_u2 (b1 := A) (b2 := B) (b3 := cap2) (b4 := cap2 + 2)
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
  have hsq : sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    sigma_tail3_u2 (C := B + 2) (by omega) hCCC hp2_C (by omega) (by omega)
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
  dsimp only [checkPairG3_u2] at hck
  set S0 := L0.sum
  set d1 := 1155 * A * B with hd1_def
  set ivs0 := subsetSumIvs_u2 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hexs_all⟩, hsmall_all⟩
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u2 A 1 * sigmaPE_u2 B 1 := of_decide_eq_true hsig_b
  have hd1_ge : LL ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : Smin ≤ S0 := of_decide_eq_true hS0_b
  set P := p2 ^ a2 * p3 ^ a3 * p4 ^ a4 with hP_def
  have hn_d1 : n = d1 * P := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) := by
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
        cover_mul_prime_pow_sym_u2 hLLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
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
        exact Nat.mul_le_mul hS0_ge (le_trans hp2_C (le_trans hp2_le_pow (sigmaPE_ge_pow_u2 p2 a2)))
      have hstep3 : 2 * LL + p3 * LL ≤ (∑ d ∈ A1, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp3_lt.le
        omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u2 hLLpos (by omega) hndvd_A1_p3 hstep3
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
        exact Nat.mul_le_mul hS1_ge (le_trans hp3_C2 (le_trans hp3_le_pow (sigmaPE_ge_pow_u2 p3 a3)))
      have hstep4 : 2 * LL + p4 * LL ≤ (∑ d ∈ A2, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp4_lt.le
        omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym_u2 hLLpos (by omega) hndvd_A2_p4 hstep4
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
      have hS3_eq : (∑ d ∈ A2, d) * sigmaPE_u2 p4 a4 =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) := by
        rw [hA2_sum, hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) + d1 ≤ 2 * (d1 * P) := by
        have h := Nat.mul_le_mul_left d1
          (show sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 + 1 ≤ 2 * P from hsq)
        calc d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) + d1
            = d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4 + 1) := by ring
          _ ≤ d1 * (2 * P) := h
          _ = 2 * (d1 * P) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) =
          S0 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) +
            d1 * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE_u2 p4 a4 - LL := by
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
              2304 * ((sigmaPE_u2 A 1 * sigmaPE_u2 B 1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4)) := by
            have h2 : n = 1155 * (A * B * P) := by rw [hn_d1, hd1_def]; ring
            have h3 : ∑ d ∈ n.divisors, d =
                2304 * ((sigmaPE_u2 A 1 * sigmaPE_u2 B 1) * (sigmaPE_u2 p2 a2 * sigmaPE_u2 p3 a3 * sigmaPE_u2 p4 a4)) := by
              rw [hsig_eq]; ring
            have h1 := hAb_div
            dsimp only [Δ]
            clear * - h1 h2 h3
            omega
          exact filt_spec_u2 hP3 hD hfilt
        obtain ⟨t0, ht0, hDt⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = t0 := of_decide_eq_true hDt
        have hex : exOK_u2 ivs0 (B + 2) cap2 cap3 t0 = true := List.all_eq_true.mp hexs_all t0 ht0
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
        rcases hexi with (hsm | ⟨hpt, hcv⟩) | ⟨hc3, hcv3⟩
        · exact (smallF_spec_u2 hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec_u2 hvalid0 (by rw [hD]; exact hcv))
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
  exact hweird.2 (pseudoperfect_of_complement_u2 hn_pos hAb_div hT hTsum)

private def certOK3_u2 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK3_u2 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    (c.drop 7) (genBase_u2 A (c.getD 0 0) 1 1)

private def tailNum4_u2 (A Q : ℕ) : Prop :=
  1150 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
  2304 * A * Q * (Q + 2) * (Q + 4) * (Q + 6) ≤
    2 * ((A - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1) * (Q + 6 - 1)) * 1155

private def tailNum4D_u2 (A Q : ℕ) : Decidable (tailNum4_u2 A Q) := by
  delta tailNum4_u2; infer_instance

private def tailOK4_u2 (A Q : ℕ) : Bool := @decide (tailNum4_u2 A Q) (tailNum4D_u2 A Q)

private lemma tailG4_u2 {A Q : ℕ} (hok : tailOK4_u2 A Q = true) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] Q 4 (10^21) := by
  obtain ⟨hA1155, _, hQ2, hc⟩ := @of_decide_eq_true _ (tailNum4D_u2 A Q) hok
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 * sigmaPE_u2 q4 b4 := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1 = 2304 := by decide
    calc sigmaPE_u2 3 1 * (sigmaPE_u2 5 1 * (sigmaPE_u2 7 1 * (sigmaPE_u2 11 1 *
          (sigmaPE_u2 A e * (sigmaPE_u2 q1 b1 * (sigmaPE_u2 q2 b2 * (sigmaPE_u2 q3 b3 * (sigmaPE_u2 q4 b4 * 1))))))))
        = (sigmaPE_u2 3 1 * sigmaPE_u2 5 1 * sigmaPE_u2 7 1 * sigmaPE_u2 11 1) *
          sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 * sigmaPE_u2 q4 b4 := by ring
      _ = 2304 * sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 * sigmaPE_u2 q4 b4 := by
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
      2304 * sigmaPE_u2 A e * sigmaPE_u2 q1 b1 * sigmaPE_u2 q2 b2 * sigmaPE_u2 q3 b3 * sigmaPE_u2 q4 b4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  exact absurd hAb_raw (not_lt.mpr (ratio5_u2 (b1 := A) (b2 := Q) (b3 := Q + 2) (b4 := Q + 4)
    (b5 := Q + 6) (by omega) hQ2 (by omega) (by omega) (by omega) le_rfl hq1 (by omega) (by omega)
    (by omega) hc))

private def windowOK4_u2 (A HI Q : ℕ) (Bs : List ℕ) : Bool :=
  tailOK4_u2 A Q && decide (HI % 2 = 1) &&
  (List.range ((Q - HI) / 2 + 1)).all (fun k => winBody_u2 Q Bs (HI + 2 * k))

private lemma linkG4_u2 {A HI Q : ℕ} {Bs : List ℕ} (hok : windowOK4_u2 A HI Q Bs = true)
    (hbox : ∀ q ∈ Bs, Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q,1,false)]
      (q + 2) 3 (10^21)) :
    Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 4 (10^21) := by
  simp only [windowOK4_u2, Bool.and_eq_true] at hok
  obtain ⟨⟨htail, hHIodd⟩, hwin⟩ := hok
  have hHI : HI % 2 = 1 := of_decide_eq_true hHIodd
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : Q ≤ q
  · exact tailG4_u2 htail xs [(q, a), y2, y3, y4] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  obtain ⟨j, hj⟩ := hqodd
  have hk : (q - HI) / 2 ∈ List.range ((Q - HI) / 2 + 1) := List.mem_range.mpr (by omega)
  have hm : HI + 2 * ((q - HI) / 2) = q := by omega
  have hck := List.all_eq_true.mp hwin _ hk
  rw [hm] at hck
  simp only [winBody_u2, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) hbig
  · exact (smallF_spec_u2 hqp hsmall).elim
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

private def WCloses_u2 (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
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

private def bandOK_u2 (LO HI : ℕ) (As : List ℕ) : Bool :=
  decide (0 < HI) && decide (LO % 2 = 1) &&
  (List.range ((HI - LO) / 2 + 1)).all (fun k => winBody_u2 HI As (LO + 2 * k))

private lemma bandG5_u2 {LO HI : ℕ} {As : List ℕ} (hok : bandOK_u2 LO HI As = true)
    (hA : ∀ q ∈ As, Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
      (q + 2) 4 (10^21)) :
    WCloses_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true)] LO HI 5 (10^21) := by
  simp only [bandOK_u2, Bool.and_eq_true] at hok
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
  simp only [winBody_u2, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) (by omega)
  · exact (smallF_spec_u2 hqp hsmall).elim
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

private def ok1223_1229C_u2 : PLift (certOK3_u2 1223 [1229, 3096, 21632, 379506, 3610, 301, 1732675695] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1229_u2 : certOK3_u2 1223 [1229, 3096, 21632, 379506, 3610, 301, 1732675695] = true := ok1223_1229C_u2.down
private def ok1223_1231C_u2 : PLift (certOK3_u2 1223 [1231, 3091, 21597, 377663, 3612, 301, 1735490757] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1231_u2 : certOK3_u2 1223 [1231, 3091, 21597, 377663, 3612, 301, 1735490757] = true := ok1223_1231C_u2.down
private def ok1223_1237C_u2 : PLift (certOK3_u2 1223 [1237, 3079, 21492, 372203, 3618, 301, 1743935943] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1237_u2 : certOK3_u2 1223 [1237, 3079, 21492, 372203, 3618, 301, 1743935943] = true := ok1223_1237C_u2.down
private def ok1223_1249C_u2 : PLift (certOK3_u2 1223 [1249, 3055, 21286, 361594, 3630, 302, 1760826315] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1249_u2 : certOK3_u2 1223 [1249, 3055, 21286, 361594, 3630, 302, 1760826315] = true := ok1223_1249C_u2.down
private def ok1223_1259C_u2 : PLift (certOK3_u2 1223 [1259, 3035, 21117, 353060, 3640, 303, 1774901625] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1259_u2 : certOK3_u2 1223 [1259, 3035, 21117, 353060, 3640, 303, 1774901625] = true := ok1223_1259C_u2.down
private def ok1223_1277C_u2 : PLift (certOK3_u2 1223 [1277, 3001, 20820, 338362, 3658, 305, 1800237183] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1277_u2 : certOK3_u2 1223 [1277, 3001, 20820, 338362, 3658, 305, 1800237183] = true := ok1223_1277C_u2.down
private def ok1223_1279C_u2 : PLift (certOK3_u2 1223 [1279, 2997, 20787, 336780, 3660, 305, 1803052245] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1279_u2 : certOK3_u2 1223 [1279, 2997, 20787, 336780, 3660, 305, 1803052245] = true := ok1223_1279C_u2.down
private def ok1223_1283C_u2 : PLift (certOK3_u2 1223 [1283, 2990, 20722, 333644, 3664, 305, 1808682369] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1283_u2 : certOK3_u2 1223 [1283, 2990, 20722, 333644, 3664, 305, 1808682369] = true := ok1223_1283C_u2.down
private def ok1223_1289C_u2 : PLift (certOK3_u2 1223 [1289, 2979, 20626, 329014, 3667, 306, 1817127555] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1289_u2 : certOK3_u2 1223 [1289, 2979, 20626, 329014, 3667, 306, 1817127555] = true := ok1223_1289C_u2.down
private def ok1223_1291C_u2 : PLift (certOK3_u2 1223 [1291, 2976, 20594, 327490, 3672, 306, 1819942617, 3666] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1291_u2 : certOK3_u2 1223 [1291, 2976, 20594, 327490, 3672, 306, 1819942617, 3666] = true := ok1223_1291C_u2.down
private def ok1223_1297C_u2 : PLift (certOK3_u2 1223 [1297, 2965, 20499, 322973, 3672, 306, 1828387803] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1297_u2 : certOK3_u2 1223 [1297, 2965, 20499, 322973, 3672, 306, 1828387803] = true := ok1223_1297C_u2.down
private def ok1223_1301C_u2 : PLift (certOK3_u2 1223 [1301, 2958, 20436, 320007, 3672, 306, 1834017927] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1301_u2 : certOK3_u2 1223 [1301, 2958, 20436, 320007, 3672, 306, 1834017927] = true := ok1223_1301C_u2.down
private def ok1223_1303C_u2 : PLift (certOK3_u2 1223 [1303, 2955, 20405, 318538, 1158, 96, 1836832989] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1303_u2 : certOK3_u2 1223 [1303, 2955, 20405, 318538, 1158, 96, 1836832989] = true := ok1223_1303C_u2.down
private def ok1223_1307C_u2 : PLift (certOK3_u2 1223 [1307, 2948, 20342, 315627, 1158, 96, 1842463113] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1307_u2 : certOK3_u2 1223 [1307, 2948, 20342, 315627, 1158, 96, 1842463113] = true := ok1223_1307C_u2.down
private def ok1223_1319C_u2 : PLift (certOK3_u2 1223 [1319, 2928, 20157, 307104, 1158, 96, 1859353485] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1319_u2 : certOK3_u2 1223 [1319, 2928, 20157, 307104, 1158, 96, 1859353485] = true := ok1223_1319C_u2.down
private def ok1223_1321C_u2 : PLift (certOK3_u2 1223 [1321, 2924, 20127, 305713, 1158, 96, 1862168547] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1321_u2 : certOK3_u2 1223 [1321, 2924, 20127, 305713, 1158, 96, 1862168547] = true := ok1223_1321C_u2.down
private def ok1223_1327C_u2 : PLift (certOK3_u2 1223 [1327, 2915, 20036, 301591, 1158, 96, 1870613733] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1327_u2 : certOK3_u2 1223 [1327, 2915, 20036, 301591, 1158, 96, 1870613733] = true := ok1223_1327C_u2.down
private def ok1223_1361C_u2 : PLift (certOK3_u2 1223 [1361, 2862, 19536, 279580, 1158, 96, 1918469787] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1361_u2 : certOK3_u2 1223 [1361, 2862, 19536, 279580, 1158, 96, 1918469787] = true := ok1223_1361C_u2.down
private def ok1223_1367C_u2 : PLift (certOK3_u2 1223 [1367, 2853, 19450, 275920, 1158, 96, 1926914973] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1367_u2 : certOK3_u2 1223 [1367, 2853, 19450, 275920, 1158, 96, 1926914973] = true := ok1223_1367C_u2.down
private def ok1223_1373C_u2 : PLift (certOK3_u2 1223 [1373, 2845, 19365, 272324, 1158, 96, 1935360159] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1373_u2 : certOK3_u2 1223 [1373, 2845, 19365, 272324, 1158, 96, 1935360159] = true := ok1223_1373C_u2.down
private def ok1223_1381C_u2 : PLift (certOK3_u2 1223 [1381, 2833, 19253, 267625, 1158, 96, 1946620407] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1381_u2 : certOK3_u2 1223 [1381, 2833, 19253, 267625, 1158, 96, 1946620407] = true := ok1223_1381C_u2.down
private def ok1223_1399C_u2 : PLift (certOK3_u2 1223 [1399, 2809, 19005, 257442, 1158, 96, 1971955965] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1399_u2 : certOK3_u2 1223 [1399, 2809, 19005, 257442, 1158, 96, 1971955965] = true := ok1223_1399C_u2.down
private def ok1223_1409C_u2 : PLift (certOK3_u2 1223 [1409, 2795, 18871, 252007, 1158, 96, 1986031275] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1409_u2 : certOK3_u2 1223 [1409, 2795, 18871, 252007, 1158, 96, 1986031275] = true := ok1223_1409C_u2.down
private def ok1223_1423C_u2 : PLift (certOK3_u2 1223 [1423, 2777, 18685, 244652, 1158, 96, 2005736709] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1423_u2 : certOK3_u2 1223 [1423, 2777, 18685, 244652, 1158, 96, 2005736709] = true := ok1223_1423C_u2.down
private def ok1223_1427C_u2 : PLift (certOK3_u2 1223 [1427, 2772, 18633, 242603, 1158, 96, 2011366833] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1427_u2 : certOK3_u2 1223 [1427, 2772, 18633, 242603, 1158, 96, 2011366833] = true := ok1223_1427C_u2.down
private def ok1223_1429C_u2 : PLift (certOK3_u2 1223 [1429, 2770, 18607, 241587, 1158, 96, 2014181895] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1429_u2 : certOK3_u2 1223 [1429, 2770, 18607, 241587, 1158, 96, 2014181895] = true := ok1223_1429C_u2.down
private def ok1223_1433C_u2 : PLift (certOK3_u2 1223 [1433, 2765, 18555, 239573, 1158, 96, 2019812019] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1433_u2 : certOK3_u2 1223 [1433, 2765, 18555, 239573, 1158, 96, 2019812019] = true := ok1223_1433C_u2.down
private def ok1223_1439C_u2 : PLift (certOK3_u2 1223 [1439, 2757, 18478, 236593, 1158, 96, 2028257205] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1439_u2 : certOK3_u2 1223 [1439, 2757, 18478, 236593, 1158, 96, 2028257205] = true := ok1223_1439C_u2.down
private def ok1223_1447C_u2 : PLift (certOK3_u2 1223 [1447, 2748, 18375, 232696, 1158, 96, 2039517453] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1447_u2 : certOK3_u2 1223 [1447, 2748, 18375, 232696, 1158, 96, 2039517453] = true := ok1223_1447C_u2.down
private def ok1223_1451C_u2 : PLift (certOK3_u2 1223 [1451, 2743, 18325, 230779, 1158, 96, 2045147577] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1451_u2 : certOK3_u2 1223 [1451, 2743, 18325, 230779, 1158, 96, 2045147577] = true := ok1223_1451C_u2.down
private def ok1223_1453C_u2 : PLift (certOK3_u2 1223 [1453, 2740, 18300, 229829, 1158, 96, 2047962639] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1453_u2 : certOK3_u2 1223 [1453, 2740, 18300, 229829, 1158, 96, 2047962639] = true := ok1223_1453C_u2.down
private def ok1223_1459C_u2 : PLift (certOK3_u2 1223 [1459, 2733, 18224, 227009, 1158, 96, 2056407825] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1459_u2 : certOK3_u2 1223 [1459, 2733, 18224, 227009, 1158, 96, 2056407825] = true := ok1223_1459C_u2.down
private def ok1223_1471C_u2 : PLift (certOK3_u2 1223 [1471, 2719, 18076, 221506, 1158, 96, 2073298197] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1471_u2 : certOK3_u2 1223 [1471, 2719, 18076, 221506, 1158, 96, 2073298197] = true := ok1223_1471C_u2.down
private def ok1223_1481C_u2 : PLift (certOK3_u2 1223 [1481, 2708, 17954, 217055, 1158, 96, 2087373507] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1481_u2 : certOK3_u2 1223 [1481, 2708, 17954, 217055, 1158, 96, 2087373507] = true := ok1223_1481C_u2.down
private def ok1223_1483C_u2 : PLift (certOK3_u2 1223 [1483, 2706, 17930, 216179, 1158, 96, 2090188569] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1483_u2 : certOK3_u2 1223 [1483, 2706, 17930, 216179, 1158, 96, 2090188569] = true := ok1223_1483C_u2.down
private def ok1223_1487C_u2 : PLift (certOK3_u2 1223 [1487, 2702, 17882, 214442, 1158, 96, 2095818693] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1487_u2 : certOK3_u2 1223 [1487, 2702, 17882, 214442, 1158, 96, 2095818693] = true := ok1223_1487C_u2.down
private def ok1223_1489C_u2 : PLift (certOK3_u2 1223 [1489, 2699, 17858, 213580, 1158, 96, 2098633755] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1489_u2 : certOK3_u2 1223 [1489, 2699, 17858, 213580, 1158, 96, 2098633755] = true := ok1223_1489C_u2.down
private def ok1223_1493C_u2 : PLift (certOK3_u2 1223 [1493, 2695, 17810, 211870, 1158, 96, 2104263879] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1493_u2 : certOK3_u2 1223 [1493, 2695, 17810, 211870, 1158, 96, 2104263879] = true := ok1223_1493C_u2.down
private def ok1223_1499C_u2 : PLift (certOK3_u2 1223 [1499, 2688, 17738, 209340, 1158, 96, 2112709065] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1499_u2 : certOK3_u2 1223 [1499, 2688, 17738, 209340, 1158, 96, 2112709065] = true := ok1223_1499C_u2.down
private def ok1223_1511C_u2 : PLift (certOK3_u2 1223 [1511, 2676, 17598, 204398, 1158, 96, 2129599437] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1511_u2 : certOK3_u2 1223 [1511, 2676, 17598, 204398, 1158, 96, 2129599437] = true := ok1223_1511C_u2.down
private def ok1223_1523C_u2 : PLift (certOK3_u2 1223 [1523, 2663, 17459, 199611, 1158, 96, 2146489809] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1523_u2 : certOK3_u2 1223 [1523, 2663, 17459, 199611, 1158, 96, 2146489809] = true := ok1223_1523C_u2.down
private def ok1223_1531C_u2 : PLift (certOK3_u2 1223 [1531, 2655, 17368, 196502, 1158, 96, 2157750057] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1531_u2 : certOK3_u2 1223 [1531, 2655, 17368, 196502, 1158, 96, 2157750057] = true := ok1223_1531C_u2.down
private def ok1223_1543C_u2 : PLift (certOK3_u2 1223 [1543, 2643, 17233, 191959, 1158, 96, 2174640429] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1543_u2 : certOK3_u2 1223 [1543, 2643, 17233, 191959, 1158, 96, 2174640429] = true := ok1223_1543C_u2.down
private def ok1223_1549C_u2 : PLift (certOK3_u2 1223 [1549, 2638, 17166, 189740, 1158, 96, 2183085615] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1549_u2 : certOK3_u2 1223 [1549, 2638, 17166, 189740, 1158, 96, 2183085615] = true := ok1223_1549C_u2.down
private def ok1223_1553C_u2 : PLift (certOK3_u2 1223 [1553, 2634, 17122, 188279, 1158, 96, 2188715739] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1553_u2 : certOK3_u2 1223 [1553, 2634, 17122, 188279, 1158, 96, 2188715739] = true := ok1223_1553C_u2.down
private def ok1223_1559C_u2 : PLift (certOK3_u2 1223 [1559, 2628, 17056, 186116, 1158, 96, 2197160925] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1559_u2 : certOK3_u2 1223 [1559, 2628, 17056, 186116, 1158, 96, 2197160925] = true := ok1223_1559C_u2.down
private def ok1223_1567C_u2 : PLift (certOK3_u2 1223 [1567, 2620, 16969, 183284, 1158, 96, 2208421173] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1567_u2 : certOK3_u2 1223 [1567, 2620, 16969, 183284, 1158, 96, 2208421173] = true := ok1223_1567C_u2.down
private def ok1223_1571C_u2 : PLift (certOK3_u2 1223 [1571, 2617, 16926, 181889, 1158, 96, 2214051297] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1571_u2 : certOK3_u2 1223 [1571, 2617, 16926, 181889, 1158, 96, 2214051297] = true := ok1223_1571C_u2.down
private def ok1223_1579C_u2 : PLift (certOK3_u2 1223 [1579, 2609, 16840, 179142, 1158, 96, 2225311545] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1579_u2 : certOK3_u2 1223 [1579, 2609, 16840, 179142, 1158, 96, 2225311545] = true := ok1223_1579C_u2.down
private def ok1223_1583C_u2 : PLift (certOK3_u2 1223 [1583, 2606, 16798, 177789, 1158, 96, 2230941669] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1583_u2 : certOK3_u2 1223 [1583, 2606, 16798, 177789, 1158, 96, 2230941669] = true := ok1223_1583C_u2.down
private def ok1223_1597C_u2 : PLift (certOK3_u2 1223 [1597, 2593, 16651, 173160, 1158, 96, 2250647103] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1597_u2 : certOK3_u2 1223 [1597, 2593, 16651, 173160, 1158, 96, 2250647103] = true := ok1223_1597C_u2.down
private def ok1223_1601C_u2 : PLift (certOK3_u2 1223 [1601, 2590, 16609, 171867, 1158, 96, 2256277227] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1601_u2 : certOK3_u2 1223 [1601, 2590, 16609, 171867, 1158, 96, 2256277227] = true := ok1223_1601C_u2.down
private def ok1223_1607C_u2 : PLift (certOK3_u2 1223 [1607, 2585, 16547, 169952, 1158, 96, 2264722413] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1607_u2 : certOK3_u2 1223 [1607, 2585, 16547, 169952, 1158, 96, 2264722413] = true := ok1223_1607C_u2.down
private def ok1223_1609C_u2 : PLift (certOK3_u2 1223 [1609, 2583, 16527, 169319, 1158, 96, 2267537475] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1609_u2 : certOK3_u2 1223 [1609, 2583, 16527, 169319, 1158, 96, 2267537475] = true := ok1223_1609C_u2.down
private def ok1223_1613C_u2 : PLift (certOK3_u2 1223 [1613, 2579, 16486, 168064, 1158, 96, 2273167599] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1613_u2 : certOK3_u2 1223 [1613, 2579, 16486, 168064, 1158, 96, 2273167599] = true := ok1223_1613C_u2.down
private def ok1223_1619C_u2 : PLift (certOK3_u2 1223 [1619, 2574, 16425, 166205, 1158, 96, 2281612785] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1619_u2 : certOK3_u2 1223 [1619, 2574, 16425, 166205, 1158, 96, 2281612785] = true := ok1223_1619C_u2.down
private def ok1223_1621C_u2 : PLift (certOK3_u2 1223 [1621, 2573, 16404, 165591, 1158, 96, 2284427847] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1621_u2 : certOK3_u2 1223 [1621, 2573, 16404, 165591, 1158, 96, 2284427847] = true := ok1223_1621C_u2.down
private def ok1223_1627C_u2 : PLift (certOK3_u2 1223 [1627, 2568, 16344, 163768, 1158, 96, 2292873033] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1627_u2 : certOK3_u2 1223 [1627, 2568, 16344, 163768, 1158, 96, 2292873033] = true := ok1223_1627C_u2.down
private def ok1223_1637C_u2 : PLift (certOK3_u2 1223 [1637, 2559, 16244, 160789, 1158, 96, 2306948343] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1637_u2 : certOK3_u2 1223 [1637, 2559, 16244, 160789, 1158, 96, 2306948343] = true := ok1223_1637C_u2.down
private def ok1223_1657C_u2 : PLift (certOK3_u2 1223 [1657, 2543, 16048, 155044, 1158, 96, 2335098963] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1657_u2 : certOK3_u2 1223 [1657, 2543, 16048, 155044, 1158, 96, 2335098963] = true := ok1223_1657C_u2.down
private def ok1223_1663C_u2 : PLift (certOK3_u2 1223 [1663, 2539, 15990, 153374, 1158, 96, 2343544149] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1663_u2 : certOK3_u2 1223 [1663, 2539, 15990, 153374, 1158, 96, 2343544149] = true := ok1223_1663C_u2.down
private def ok1223_1667C_u2 : PLift (certOK3_u2 1223 [1667, 2536, 15952, 152274, 1158, 96, 2349174273] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1667_u2 : certOK3_u2 1223 [1667, 2536, 15952, 152274, 1158, 96, 2349174273] = true := ok1223_1667C_u2.down
private def ok1223_1669C_u2 : PLift (certOK3_u2 1223 [1669, 2534, 15933, 151727, 1158, 96, 2351989335] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1669_u2 : certOK3_u2 1223 [1669, 2534, 15933, 151727, 1158, 96, 2351989335] = true := ok1223_1669C_u2.down
private def ok1223_1693C_u2 : PLift (certOK3_u2 1223 [1693, 2516, 15707, 145373, 1158, 96, 2385770079] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1693_u2 : certOK3_u2 1223 [1693, 2516, 15707, 145373, 1158, 96, 2385770079] = true := ok1223_1693C_u2.down
private def ok1223_1697C_u2 : PLift (certOK3_u2 1223 [1697, 2513, 15670, 144349, 1158, 96, 2391400203] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1697_u2 : certOK3_u2 1223 [1697, 2513, 15670, 144349, 1158, 96, 2391400203] = true := ok1223_1697C_u2.down
private def ok1223_1699C_u2 : PLift (certOK3_u2 1223 [1699, 2511, 15652, 143840, 1158, 96, 2394215265] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1699_u2 : certOK3_u2 1223 [1699, 2511, 15652, 143840, 1158, 96, 2394215265] = true := ok1223_1699C_u2.down
private def ok1223_1709C_u2 : PLift (certOK3_u2 1223 [1709, 2504, 15560, 141333, 1158, 96, 2408290575] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1709_u2 : certOK3_u2 1223 [1709, 2504, 15560, 141333, 1158, 96, 2408290575] = true := ok1223_1709C_u2.down
private def ok1223_1721C_u2 : PLift (certOK3_u2 1223 [1721, 2496, 15452, 138401, 1158, 96, 2425180947] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1721_u2 : certOK3_u2 1223 [1721, 2496, 15452, 138401, 1158, 96, 2425180947] = true := ok1223_1721C_u2.down
private def ok1223_1723C_u2 : PLift (certOK3_u2 1223 [1723, 2494, 15434, 137920, 1158, 96, 2427996009] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1723_u2 : certOK3_u2 1223 [1723, 2494, 15434, 137920, 1158, 96, 2427996009] = true := ok1223_1723C_u2.down
private def ok1223_1733C_u2 : PLift (certOK3_u2 1223 [1733, 2487, 15345, 135549, 1158, 96, 2442071319] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1733_u2 : certOK3_u2 1223 [1733, 2487, 15345, 135549, 1158, 96, 2442071319] = true := ok1223_1733C_u2.down
private def ok1223_1741C_u2 : PLift (certOK3_u2 1223 [1741, 2482, 15274, 133691, 1158, 96, 2453331567] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1741_u2 : certOK3_u2 1223 [1741, 2482, 15274, 133691, 1158, 96, 2453331567] = true := ok1223_1741C_u2.down
private def ok1223_1747C_u2 : PLift (certOK3_u2 1223 [1747, 2478, 15222, 132320, 1158, 96, 2461776753] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1747_u2 : certOK3_u2 1223 [1747, 2478, 15222, 132320, 1158, 96, 2461776753] = true := ok1223_1747C_u2.down
private def ok1223_1753C_u2 : PLift (certOK3_u2 1223 [1753, 2474, 15170, 130967, 1158, 96, 2470221939] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1753_u2 : certOK3_u2 1223 [1753, 2474, 15170, 130967, 1158, 96, 2470221939] = true := ok1223_1753C_u2.down
private def ok1223_1759C_u2 : PLift (certOK3_u2 1223 [1759, 2470, 15118, 129633, 1158, 96, 2478667125] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1759_u2 : certOK3_u2 1223 [1759, 2470, 15118, 129633, 1158, 96, 2478667125] = true := ok1223_1759C_u2.down
private def ok1223_1777C_u2 : PLift (certOK3_u2 1223 [1777, 2458, 14965, 125738, 1158, 96, 2504002683] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1777_u2 : certOK3_u2 1223 [1777, 2458, 14965, 125738, 1158, 96, 2504002683] = true := ok1223_1777C_u2.down
private def ok1223_1783C_u2 : PLift (certOK3_u2 1223 [1783, 2454, 14915, 124474, 1158, 96, 2512447869] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1783_u2 : certOK3_u2 1223 [1783, 2454, 14915, 124474, 1158, 96, 2512447869] = true := ok1223_1783C_u2.down
private def ok1223_1787C_u2 : PLift (certOK3_u2 1223 [1787, 2452, 14881, 123641, 1158, 96, 2518077993] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1787_u2 : certOK3_u2 1223 [1787, 2452, 14881, 123641, 1158, 96, 2518077993] = true := ok1223_1787C_u2.down
private def ok1223_1789C_u2 : PLift (certOK3_u2 1223 [1789, 2451, 14865, 123227, 1158, 96, 2520893055] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1789_u2 : certOK3_u2 1223 [1789, 2451, 14865, 123227, 1158, 96, 2520893055] = true := ok1223_1789C_u2.down
private def ok1223_1801C_u2 : PLift (certOK3_u2 1223 [1801, 2443, 14766, 120783, 1158, 96, 2537783427] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1801_u2 : certOK3_u2 1223 [1801, 2443, 14766, 120783, 1158, 96, 2537783427] = true := ok1223_1801C_u2.down
private def ok1223_1811C_u2 : PLift (certOK3_u2 1223 [1811, 2437, 14684, 118796, 1158, 96, 2551858737] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1811_u2 : certOK3_u2 1223 [1811, 2437, 14684, 118796, 1158, 96, 2551858737] = true := ok1223_1811C_u2.down
private def ok1223_1823C_u2 : PLift (certOK3_u2 1223 [1823, 2430, 14588, 116468, 1158, 96, 2568749109] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1823_u2 : certOK3_u2 1223 [1823, 2430, 14588, 116468, 1158, 96, 2568749109] = true := ok1223_1823C_u2.down
private def ok1223_1831C_u2 : PLift (certOK3_u2 1223 [1831, 2425, 14524, 114949, 1158, 96, 2580009357] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1831_u2 : certOK3_u2 1223 [1831, 2425, 14524, 114949, 1158, 96, 2580009357] = true := ok1223_1831C_u2.down
private def ok1223_1847C_u2 : PLift (certOK3_u2 1223 [1847, 2416, 14398, 111991, 1158, 96, 2602529853] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1847_u2 : certOK3_u2 1223 [1847, 2416, 14398, 111991, 1158, 96, 2602529853] = true := ok1223_1847C_u2.down
private def ok1223_1861C_u2 : PLift (certOK3_u2 1223 [1861, 2408, 14290, 109485, 1158, 96, 2622235287] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1861_u2 : certOK3_u2 1223 [1861, 2408, 14290, 109485, 1158, 96, 2622235287] = true := ok1223_1861C_u2.down
private def ok1223_1867C_u2 : PLift (certOK3_u2 1223 [1867, 2405, 14244, 108434, 1158, 96, 2630680473] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1867_u2 : certOK3_u2 1223 [1867, 2405, 14244, 108434, 1158, 96, 2630680473] = true := ok1223_1867C_u2.down
private def ok1223_1871C_u2 : PLift (certOK3_u2 1223 [1871, 2403, 14214, 107741, 1158, 96, 2636310597] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1871_u2 : certOK3_u2 1223 [1871, 2403, 14214, 107741, 1158, 96, 2636310597] = true := ok1223_1871C_u2.down
private def ok1223_1873C_u2 : PLift (certOK3_u2 1223 [1873, 2401, 14198, 107397, 1158, 96, 2639125659] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1873_u2 : certOK3_u2 1223 [1873, 2401, 14198, 107397, 1158, 96, 2639125659] = true := ok1223_1873C_u2.down
private def ok1223_1877C_u2 : PLift (certOK3_u2 1223 [1877, 2399, 14168, 106712, 1158, 96, 2644755783] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1877_u2 : certOK3_u2 1223 [1877, 2399, 14168, 106712, 1158, 96, 2644755783] = true := ok1223_1877C_u2.down
private def ok1223_1879C_u2 : PLift (certOK3_u2 1223 [1879, 2398, 14153, 106372, 1158, 96, 2647570845] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1879_u2 : certOK3_u2 1223 [1879, 2398, 14153, 106372, 1158, 96, 2647570845] = true := ok1223_1879C_u2.down
private def ok1223_1889C_u2 : PLift (certOK3_u2 1223 [1889, 2393, 14078, 104693, 1158, 96, 2661646155] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1889_u2 : certOK3_u2 1223 [1889, 2393, 14078, 104693, 1158, 96, 2661646155] = true := ok1223_1889C_u2.down
private def ok1223_1901C_u2 : PLift (certOK3_u2 1223 [1901, 2386, 13989, 102725, 1158, 96, 2678536527] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1901_u2 : certOK3_u2 1223 [1901, 2386, 13989, 102725, 1158, 96, 2678536527] = true := ok1223_1901C_u2.down
private def ok1223_1907C_u2 : PLift (certOK3_u2 1223 [1907, 2383, 13945, 101760, 1158, 96, 2686981713] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1907_u2 : certOK3_u2 1223 [1907, 2383, 13945, 101760, 1158, 96, 2686981713] = true := ok1223_1907C_u2.down
private def ok1223_1913C_u2 : PLift (certOK3_u2 1223 [1913, 2380, 13902, 100806, 1158, 96, 2695426899] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1913_u2 : certOK3_u2 1223 [1913, 2380, 13902, 100806, 1158, 96, 2695426899] = true := ok1223_1913C_u2.down
private def ok1223_1931C_u2 : PLift (certOK3_u2 1223 [1931, 2371, 13772, 98016, 1158, 96, 2720762457] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1931_u2 : certOK3_u2 1223 [1931, 2371, 13772, 98016, 1158, 96, 2720762457] = true := ok1223_1931C_u2.down
private def ok1223_1933C_u2 : PLift (certOK3_u2 1223 [1933, 2370, 13758, 97713, 1158, 96, 2723577519] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1933_u2 : certOK3_u2 1223 [1933, 2370, 13758, 97713, 1158, 96, 2723577519] = true := ok1223_1933C_u2.down
private def ok1223_1949C_u2 : PLift (certOK3_u2 1223 [1949, 2362, 13645, 95328, 1158, 96, 2746098015] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1949_u2 : certOK3_u2 1223 [1949, 2362, 13645, 95328, 1158, 96, 2746098015] = true := ok1223_1949C_u2.down
private def ok1223_1951C_u2 : PLift (certOK3_u2 1223 [1951, 2361, 13631, 95036, 1158, 96, 2748913077] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1951_u2 : certOK3_u2 1223 [1951, 2361, 13631, 95036, 1158, 96, 2748913077] = true := ok1223_1951C_u2.down
private def ok1223_1973C_u2 : PLift (certOK3_u2 1223 [1973, 2350, 13479, 91895, 1158, 96, 2779878759] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1973_u2 : certOK3_u2 1223 [1973, 2350, 13479, 91895, 1158, 96, 2779878759] = true := ok1223_1973C_u2.down
private def ok1223_1979C_u2 : PLift (certOK3_u2 1223 [1979, 2348, 13438, 91063, 1158, 96, 2788323945] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1979_u2 : certOK3_u2 1223 [1979, 2348, 13438, 91063, 1158, 96, 2788323945] = true := ok1223_1979C_u2.down
private def ok1223_1987C_u2 : PLift (certOK3_u2 1223 [1987, 2344, 13384, 89968, 1158, 96, 2799584193] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1987_u2 : certOK3_u2 1223 [1987, 2344, 13384, 89968, 1158, 96, 2799584193] = true := ok1223_1987C_u2.down
private def ok1223_1993C_u2 : PLift (certOK3_u2 1223 [1993, 2341, 13344, 89159, 1158, 96, 2808029379] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1993_u2 : certOK3_u2 1223 [1993, 2341, 13344, 89159, 1158, 96, 2808029379] = true := ok1223_1993C_u2.down
private def ok1223_1997C_u2 : PLift (certOK3_u2 1223 [1997, 2339, 13317, 88625, 1158, 96, 2813659503] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1997_u2 : certOK3_u2 1223 [1997, 2339, 13317, 88625, 1158, 96, 2813659503] = true := ok1223_1997C_u2.down
private def ok1223_1999C_u2 : PLift (certOK3_u2 1223 [1999, 2338, 13304, 88359, 1158, 96, 2816474565] = true) := ⟨by decide +kernel⟩
private lemma ok1223_1999_u2 : certOK3_u2 1223 [1999, 2338, 13304, 88359, 1158, 96, 2816474565] = true := ok1223_1999C_u2.down
private def ok1223_2003C_u2 : PLift (certOK3_u2 1223 [2003, 2337, 13277, 87832, 1158, 96, 2822104689] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2003_u2 : certOK3_u2 1223 [2003, 2337, 13277, 87832, 1158, 96, 2822104689] = true := ok1223_2003C_u2.down
private def ok1223_2011C_u2 : PLift (certOK3_u2 1223 [2011, 2333, 13225, 86789, 1158, 96, 2833364937] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2011_u2 : certOK3_u2 1223 [2011, 2333, 13225, 86789, 1158, 96, 2833364937] = true := ok1223_2011C_u2.down
private def ok1223_2017C_u2 : PLift (certOK3_u2 1223 [2017, 2330, 13185, 86017, 1158, 96, 2841810123] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2017_u2 : certOK3_u2 1223 [2017, 2330, 13185, 86017, 1158, 96, 2841810123] = true := ok1223_2017C_u2.down
private def ok1223_2027C_u2 : PLift (certOK3_u2 1223 [2027, 2326, 13120, 84752, 1158, 96, 2855885433] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2027_u2 : certOK3_u2 1223 [2027, 2326, 13120, 84752, 1158, 96, 2855885433] = true := ok1223_2027C_u2.down
private def ok1223_2029C_u2 : PLift (certOK3_u2 1223 [2029, 2325, 13107, 84502, 1158, 96, 2858700495] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2029_u2 : certOK3_u2 1223 [2029, 2325, 13107, 84502, 1158, 96, 2858700495] = true := ok1223_2029C_u2.down
private def ok1223_2039C_u2 : PLift (certOK3_u2 1223 [2039, 2321, 13043, 83266, 1158, 96, 2872775805] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2039_u2 : certOK3_u2 1223 [2039, 2321, 13043, 83266, 1158, 96, 2872775805] = true := ok1223_2039C_u2.down
private def ok1223_2053C_u2 : PLift (certOK3_u2 1223 [2053, 2315, 12954, 81575, 1158, 96, 2892481239] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2053_u2 : certOK3_u2 1223 [2053, 2315, 12954, 81575, 1158, 96, 2892481239] = true := ok1223_2053C_u2.down
private def ok1223_2063C_u2 : PLift (certOK3_u2 1223 [2063, 2310, 12891, 80396, 1158, 96, 2906556549] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2063_u2 : certOK3_u2 1223 [2063, 2310, 12891, 80396, 1158, 96, 2906556549] = true := ok1223_2063C_u2.down
private def ok1223_2069C_u2 : PLift (certOK3_u2 1223 [2069, 2308, 12854, 79699, 1158, 96, 2915001735] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2069_u2 : certOK3_u2 1223 [2069, 2308, 12854, 79699, 1158, 96, 2915001735] = true := ok1223_2069C_u2.down
private def ok1223_2081C_u2 : PLift (certOK3_u2 1223 [2081, 2303, 12780, 78330, 1158, 96, 2931892107] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2081_u2 : certOK3_u2 1223 [2081, 2303, 12780, 78330, 1158, 96, 2931892107] = true := ok1223_2081C_u2.down
private def ok1223_2083C_u2 : PLift (certOK3_u2 1223 [2083, 2302, 12768, 78105, 1158, 96, 2934707169] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2083_u2 : certOK3_u2 1223 [2083, 2302, 12768, 78105, 1158, 96, 2934707169] = true := ok1223_2083C_u2.down
private def ok1223_2087C_u2 : PLift (certOK3_u2 1223 [2087, 2300, 12743, 77657, 1158, 96, 2940337293] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2087_u2 : certOK3_u2 1223 [2087, 2300, 12743, 77657, 1158, 96, 2940337293] = true := ok1223_2087C_u2.down
private def ok1223_2089C_u2 : PLift (certOK3_u2 1223 [2089, 2300, 12731, 77434, 1158, 96, 2943152355] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2089_u2 : certOK3_u2 1223 [2089, 2300, 12731, 77434, 1158, 96, 2943152355] = true := ok1223_2089C_u2.down
private def ok1223_2099C_u2 : PLift (certOK3_u2 1223 [2099, 2296, 12670, 76334, 1158, 96, 2957227665] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2099_u2 : certOK3_u2 1223 [2099, 2296, 12670, 76334, 1158, 96, 2957227665] = true := ok1223_2099C_u2.down
private def ok1223_2111C_u2 : PLift (certOK3_u2 1223 [2111, 2291, 12599, 75041, 1158, 96, 2974118037] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2111_u2 : certOK3_u2 1223 [2111, 2291, 12599, 75041, 1158, 96, 2974118037] = true := ok1223_2111C_u2.down
private def ok1223_2113C_u2 : PLift (certOK3_u2 1223 [2113, 2290, 12587, 74828, 1158, 96, 2976933099] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2113_u2 : certOK3_u2 1223 [2113, 2290, 12587, 74828, 1158, 96, 2976933099] = true := ok1223_2113C_u2.down
private def ok1223_2129C_u2 : PLift (certOK3_u2 1223 [2129, 2284, 12492, 73155, 1158, 96, 2999453595] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2129_u2 : certOK3_u2 1223 [2129, 2284, 12492, 73155, 1158, 96, 2999453595] = true := ok1223_2129C_u2.down
private def ok1223_2131C_u2 : PLift (certOK3_u2 1223 [2131, 2283, 12480, 72950, 1158, 96, 3002268657] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2131_u2 : certOK3_u2 1223 [2131, 2283, 12480, 72950, 1158, 96, 3002268657] = true := ok1223_2131C_u2.down
private def ok1223_2137C_u2 : PLift (certOK3_u2 1223 [2137, 2281, 12445, 72337, 1158, 96, 3010713843] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2137_u2 : certOK3_u2 1223 [2137, 2281, 12445, 72337, 1158, 96, 3010713843] = true := ok1223_2137C_u2.down
private def ok1223_2141C_u2 : PLift (certOK3_u2 1223 [2141, 2279, 12422, 71933, 1158, 96, 3016343967] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2141_u2 : certOK3_u2 1223 [2141, 2279, 12422, 71933, 1158, 96, 3016343967] = true := ok1223_2141C_u2.down
private def ok1223_2143C_u2 : PLift (certOK3_u2 1223 [2143, 2279, 12410, 71732, 1158, 96, 3019159029] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2143_u2 : certOK3_u2 1223 [2143, 2279, 12410, 71732, 1158, 96, 3019159029] = true := ok1223_2143C_u2.down
private def ok1223_2153C_u2 : PLift (certOK3_u2 1223 [2153, 2275, 12353, 70738, 1158, 96, 3033234339] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2153_u2 : certOK3_u2 1223 [2153, 2275, 12353, 70738, 1158, 96, 3033234339] = true := ok1223_2153C_u2.down
private def ok1223_2161C_u2 : PLift (certOK3_u2 1223 [2161, 2272, 12307, 69956, 1158, 96, 3044494587] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2161_u2 : certOK3_u2 1223 [2161, 2272, 12307, 69956, 1158, 96, 3044494587] = true := ok1223_2161C_u2.down
private def ok1223_2179C_u2 : PLift (certOK3_u2 1223 [2179, 2265, 12206, 68238, 1158, 96, 3069830145] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2179_u2 : certOK3_u2 1223 [2179, 2265, 12206, 68238, 1158, 96, 3069830145] = true := ok1223_2179C_u2.down
private def ok1223_2203C_u2 : PLift (certOK3_u2 1223 [2203, 2257, 12073, 66034, 1158, 96, 3103610889] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2203_u2 : certOK3_u2 1223 [2203, 2257, 12073, 66034, 1158, 96, 3103610889] = true := ok1223_2203C_u2.down
private def ok1223_2207C_u2 : PLift (certOK3_u2 1223 [2207, 2255, 12051, 65676, 1158, 96, 3109241013] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2207_u2 : certOK3_u2 1223 [2207, 2255, 12051, 65676, 1158, 96, 3109241013] = true := ok1223_2207C_u2.down
private def ok1223_2213C_u2 : PLift (certOK3_u2 1223 [2213, 2253, 12018, 65144, 1158, 96, 3117686199] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2213_u2 : certOK3_u2 1223 [2213, 2253, 12018, 65144, 1158, 96, 3117686199] = true := ok1223_2213C_u2.down
private def ok1223_2221C_u2 : PLift (certOK3_u2 1223 [2221, 2251, 11975, 64443, 1158, 96, 3128946447] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2221_u2 : certOK3_u2 1223 [2221, 2251, 11975, 64443, 1158, 96, 3128946447] = true := ok1223_2221C_u2.down
private def ok1223_2237C_u2 : PLift (certOK3_u2 1223 [2237, 2245, 11889, 63071, 1158, 96, 3151466943] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2237_u2 : certOK3_u2 1223 [2237, 2245, 11889, 63071, 1158, 96, 3151466943] = true := ok1223_2237C_u2.down
private def ok1223_2239C_u2 : PLift (certOK3_u2 1223 [2239, 2244, 11879, 62903, 1158, 96, 3154282005] = true) := ⟨by decide +kernel⟩
private lemma ok1223_2239_u2 : certOK3_u2 1223 [2239, 2244, 11879, 62903, 1158, 96, 3154282005] = true := ok1223_2239C_u2.down

private def window1223C_u2 : PLift (windowOK4_u2 1223 1225 2242 [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239] = true) := ⟨by decide +kernel⟩

private lemma chain1223_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false)] (1223 + 2) 4 (10^21) := by
  refine linkG4_u2 window1223C_u2.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3_u2 ok1223_1229_u2, boxG3_u2 ok1223_1231_u2, boxG3_u2 ok1223_1237_u2, boxG3_u2 ok1223_1249_u2, boxG3_u2 ok1223_1259_u2, boxG3_u2 ok1223_1277_u2, boxG3_u2 ok1223_1279_u2, boxG3_u2 ok1223_1283_u2, boxG3_u2 ok1223_1289_u2, boxG3_u2 ok1223_1291_u2, boxG3_u2 ok1223_1297_u2, boxG3_u2 ok1223_1301_u2, boxG3_u2 ok1223_1303_u2, boxG3_u2 ok1223_1307_u2, boxG3_u2 ok1223_1319_u2, boxG3_u2 ok1223_1321_u2, boxG3_u2 ok1223_1327_u2, boxG3_u2 ok1223_1361_u2, boxG3_u2 ok1223_1367_u2, boxG3_u2 ok1223_1373_u2, boxG3_u2 ok1223_1381_u2, boxG3_u2 ok1223_1399_u2, boxG3_u2 ok1223_1409_u2, boxG3_u2 ok1223_1423_u2, boxG3_u2 ok1223_1427_u2, boxG3_u2 ok1223_1429_u2, boxG3_u2 ok1223_1433_u2, boxG3_u2 ok1223_1439_u2, boxG3_u2 ok1223_1447_u2, boxG3_u2 ok1223_1451_u2, boxG3_u2 ok1223_1453_u2, boxG3_u2 ok1223_1459_u2, boxG3_u2 ok1223_1471_u2, boxG3_u2 ok1223_1481_u2, boxG3_u2 ok1223_1483_u2, boxG3_u2 ok1223_1487_u2, boxG3_u2 ok1223_1489_u2, boxG3_u2 ok1223_1493_u2, boxG3_u2 ok1223_1499_u2, boxG3_u2 ok1223_1511_u2, boxG3_u2 ok1223_1523_u2, boxG3_u2 ok1223_1531_u2, boxG3_u2 ok1223_1543_u2, boxG3_u2 ok1223_1549_u2, boxG3_u2 ok1223_1553_u2, boxG3_u2 ok1223_1559_u2, boxG3_u2 ok1223_1567_u2, boxG3_u2 ok1223_1571_u2, boxG3_u2 ok1223_1579_u2, boxG3_u2 ok1223_1583_u2, boxG3_u2 ok1223_1597_u2, boxG3_u2 ok1223_1601_u2, boxG3_u2 ok1223_1607_u2, boxG3_u2 ok1223_1609_u2, boxG3_u2 ok1223_1613_u2, boxG3_u2 ok1223_1619_u2, boxG3_u2 ok1223_1621_u2, boxG3_u2 ok1223_1627_u2, boxG3_u2 ok1223_1637_u2, boxG3_u2 ok1223_1657_u2, boxG3_u2 ok1223_1663_u2, boxG3_u2 ok1223_1667_u2, boxG3_u2 ok1223_1669_u2, boxG3_u2 ok1223_1693_u2, boxG3_u2 ok1223_1697_u2, boxG3_u2 ok1223_1699_u2, boxG3_u2 ok1223_1709_u2, boxG3_u2 ok1223_1721_u2, boxG3_u2 ok1223_1723_u2, boxG3_u2 ok1223_1733_u2, boxG3_u2 ok1223_1741_u2, boxG3_u2 ok1223_1747_u2, boxG3_u2 ok1223_1753_u2, boxG3_u2 ok1223_1759_u2, boxG3_u2 ok1223_1777_u2, boxG3_u2 ok1223_1783_u2, boxG3_u2 ok1223_1787_u2, boxG3_u2 ok1223_1789_u2, boxG3_u2 ok1223_1801_u2, boxG3_u2 ok1223_1811_u2, boxG3_u2 ok1223_1823_u2, boxG3_u2 ok1223_1831_u2, boxG3_u2 ok1223_1847_u2, boxG3_u2 ok1223_1861_u2, boxG3_u2 ok1223_1867_u2, boxG3_u2 ok1223_1871_u2, boxG3_u2 ok1223_1873_u2, boxG3_u2 ok1223_1877_u2, boxG3_u2 ok1223_1879_u2, boxG3_u2 ok1223_1889_u2, boxG3_u2 ok1223_1901_u2, boxG3_u2 ok1223_1907_u2, boxG3_u2 ok1223_1913_u2, boxG3_u2 ok1223_1931_u2, boxG3_u2 ok1223_1933_u2, boxG3_u2 ok1223_1949_u2, boxG3_u2 ok1223_1951_u2, boxG3_u2 ok1223_1973_u2, boxG3_u2 ok1223_1979_u2, boxG3_u2 ok1223_1987_u2, boxG3_u2 ok1223_1993_u2, boxG3_u2 ok1223_1997_u2, boxG3_u2 ok1223_1999_u2, boxG3_u2 ok1223_2003_u2, boxG3_u2 ok1223_2011_u2, boxG3_u2 ok1223_2017_u2, boxG3_u2 ok1223_2027_u2, boxG3_u2 ok1223_2029_u2, boxG3_u2 ok1223_2039_u2, boxG3_u2 ok1223_2053_u2, boxG3_u2 ok1223_2063_u2, boxG3_u2 ok1223_2069_u2, boxG3_u2 ok1223_2081_u2, boxG3_u2 ok1223_2083_u2, boxG3_u2 ok1223_2087_u2, boxG3_u2 ok1223_2089_u2, boxG3_u2 ok1223_2099_u2, boxG3_u2 ok1223_2111_u2, boxG3_u2 ok1223_2113_u2, boxG3_u2 ok1223_2129_u2, boxG3_u2 ok1223_2131_u2, boxG3_u2 ok1223_2137_u2, boxG3_u2 ok1223_2141_u2, boxG3_u2 ok1223_2143_u2, boxG3_u2 ok1223_2153_u2, boxG3_u2 ok1223_2161_u2, boxG3_u2 ok1223_2179_u2, boxG3_u2 ok1223_2203_u2, boxG3_u2 ok1223_2207_u2, boxG3_u2 ok1223_2213_u2, boxG3_u2 ok1223_2221_u2, boxG3_u2 ok1223_2237_u2, boxG3_u2 ok1223_2239_u2]


private def band_okC_u2 : PLift (bandOK_u2 1223 1229 [1223] = true) := ⟨by decide +kernel⟩

private lemma chains_u2 : ∀ q ∈ [1223], Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exacts [chain1223_u2]

end Erdos470Band1223

private theorem h_1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := Erdos470Band1223.bandG5_u2 Erdos470Band1223.band_okC_u2.down Erdos470Band1223.chains_u2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1229, 1231).
-- Thanks: the pure-ℕ sigmaPE_u4 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1229 ≤ A < 1231 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1229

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

private def covd_u4 (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec_u4 {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs_u4 S ivs)
    (h : covd_u4 ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private def smallF_u4 (m : ℕ) : Bool :=
  (List.range 64).any (fun d => decide (2 ≤ d) && decide (d < m) && decide (m % d = 0))

private lemma smallF_spec_u4 {m : ℕ} (hp : m.Prime) (h : smallF_u4 m = true) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hd2, hdq⟩, hdm⟩ := hd
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h | h <;> omega

private def exOK_u4 (ivs : List (ℕ × ℕ)) (C cap2 cap3 t : ℕ) : Bool :=
  (List.range (cap2 - C)).all (fun i =>
    smallF_u4 (C + i) || (decide (C + i ≤ t) && covd_u4 ivs (t - (C + i))) ||
    (decide (cap3 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 ≤ t + 1 - cap3) && decide (t - (C + i) - 1 ≤ iv.2))))

private def checkPairG_u4 (A B LL K Smin cap2 cap3 : ℕ) (exs : List ℕ) (L : List ℕ) (e a : ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A ^ e * B ^ a
  let ivs := subsetSumIvs_u4 L
  nodupBool_u4 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u4 A e * sigmaPE_u4 B a) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOK_u4 ivs (B + 2) cap2 cap3 t) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    exs.any (fun x => decide (t = x)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum_u4 (A B cap2 cap3 LL K Smin : ℕ) : Prop :=
  1155 < A ∧ A < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ 2 ≤ cap2 ∧ 2 ≤ cap3 ∧
  2304 * A * B * cap2 * (cap2 + 2) ≤ 2 * ((A - 1) * (B - 1) * (cap2 - 1) * (cap2 + 2 - 1)) * 1155 ∧
  2304 * A * B * (B + 2) * cap3 ≤ 2 * ((A - 1) * (B - 1) * (B + 2 - 1) * (cap3 - 1)) * 1155 ∧
  1000000000000000000000 ≤ 1155 * A ^ 3 * B * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A * B ^ 3 * (B + 2) * (B + 4) ∧
  1000000000000000000000 ≤ 1155 * A ^ 2 * B ^ 2 * (B + 2) * (B + 4) ∧
  (B + 2) * (B + 2) ≤ 2 * ((B + 2 - 1) * (B + 2 - 1)) ∧
  2 ≤ LL ∧ LL ≤ 12 * K + 6 ∧
  2 * LL + cap2 * LL ≤ Smin + 1 ∧ 2 * LL + cap3 * LL ≤ Smin * (B + 2) + 1

private def boxNumD_u4 (A B cap2 cap3 LL K Smin : ℕ) :
    Decidable (boxNum_u4 A B cap2 cap3 LL K Smin) := by
  delta boxNum_u4; infer_instance

private def boxOK_u4 (A B cap2 cap3 LL K Smin : ℕ) (exs b11 b21 b12 : List ℕ) : Bool :=
  @decide (boxNum_u4 A B cap2 cap3 LL K Smin) (boxNumD_u4 A B cap2 cap3 LL K Smin) &&
  checkPairG_u4 A B LL K Smin cap2 cap3 exs b11 1 1 &&
  checkPairG_u4 A B LL K Smin cap2 cap3 exs b21 2 1 &&
  checkPairG_u4 A B LL K Smin cap2 cap3 exs b12 1 2

private lemma boxG_u4 {A B cap2 cap3 LL K Smin : ℕ} {exs b11 b21 b12 : List ℕ}
    (hok : boxOK_u4 A B cap2 cap3 LL K Smin exs b11 b21 b12 = true) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 2 (10^21) := by
  simp only [boxOK_u4, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnumb, hc11⟩, hc21⟩, hc12⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap3_2, hcap2, hcap3, hlimA, hlimB, hlimAB, hCC,
    hLL2, hLLK, hstep2c, hstep3c⟩ :=
    @of_decide_eq_true _ (boxNumD_u4 A B cap2 cap3 LL K Smin) hnumb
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
  obtain ⟨L0, hck⟩ : ∃ L, checkPairG_u4 A B LL K Smin cap2 cap3 exs L e a1 = true := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨b11, hc11⟩, ⟨b21, hc21⟩, ⟨b12, hc12⟩]
  dsimp only [checkPairG_u4] at hck
  set S0 := L0.sum
  set d1 := 1155 * A ^ e * B ^ a1 with hd1_def
  set ivs0 := subsetSumIvs_u4 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hexs_all⟩, hsmall_all⟩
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
      · obtain ⟨t0, ht0, hDt⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = t0 := of_decide_eq_true hDt
        have hex : exOK_u4 ivs0 (B + 2) cap2 cap3 t0 = true := List.all_eq_true.mp hexs_all t0 ht0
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
        · exact (smallF_spec_u4 hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec_u4 hvalid0 (by rw [hD]; exact hcv))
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
  boxOK_u4 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.drop 6)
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
  smallF_u4 m || Bs.contains m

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
  · exact (smallF_spec_u4 hqp hsmall).elim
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

private lemma ratio5_u4 {p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4) (hb5 : 2 ≤ b5)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) (hp5 : b5 ≤ p5)
    (hconst : 2304 * b1 * b2 * b3 * b4 * b5 ≤
      2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) * 1155) :
    2304 * sigmaPE_u4 p1 e1 * sigmaPE_u4 p2 e2 * sigmaPE_u4 p3 e3 * sigmaPE_u4 p4 e4 * sigmaPE_u4 p5 e5 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le_u4 hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le_u4 hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le_u4 hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le_u4 hb4 hp4 e4
  have h5 := sigmaPE_mul_sub_lt_of_le_u4 hb5 hp5 e5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h5
  set s := sigmaPE_u4 p1 e1 * sigmaPE_u4 p2 e2 * sigmaPE_u4 p3 e3 * sigmaPE_u4 p4 e4 * sigmaPE_u4 p5 e5 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4 * b5) := by
    calc s * M = sigmaPE_u4 p1 e1 * (b1 - 1) * (sigmaPE_u4 p2 e2 * (b2 - 1)) * (sigmaPE_u4 p3 e3 * (b3 - 1)) *
          (sigmaPE_u4 p4 e4 * (b4 - 1)) * (sigmaPE_u4 p5 e5 * (b5 - 1)) := by rw [hs, hM]; ring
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
  calc 2304 * sigmaPE_u4 p1 e1 * sigmaPE_u4 p2 e2 * sigmaPE_u4 p3 e3 * sigmaPE_u4 p4 e4 * sigmaPE_u4 p5 e5
        = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by rw [hN]; ring

private lemma sigma_tail3_u4 {C p2 a2 p3 a3 p4 a4 : ℕ} (hC : 2 ≤ C)
    (hCC : C * C * C ≤ 2 * ((C - 1) * (C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) (hp4 : C ≤ p4) :
    sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hq2 := sigmaPE_mul_sub_lt_of_le_u4 hC hp2 a2
  have hq3 := sigmaPE_mul_sub_lt_of_le_u4 hC hp3 a3
  have hq4 := sigmaPE_mul_sub_lt_of_le_u4 hC hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq2 hq3) hq4
  have h1 : (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) * ((C - 1) * (C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by
    calc (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) * ((C - 1) * (C - 1) * (C - 1))
        = (sigmaPE_u4 p2 a2 * (C - 1)) * (sigmaPE_u4 p3 a3 * (C - 1)) * (sigmaPE_u4 p4 a4 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) * (p4 ^ a4 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) ≤
      (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C)
        ≤ (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * ((C - 1) * (C - 1) * (C - 1))) :=
          Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def filt_u4 (A B t : ℕ) : Bool :=
  (decide (t % 9 = 0) && decide (A % 3 ≠ 0) && decide (B % 3 ≠ 0)) ||
  (decide (sigmaPE_u4 A 1 * sigmaPE_u4 B 1 % 5 = 0) && decide (t % 5 ≠ 0)) ||
  (decide (sigmaPE_u4 A 1 * sigmaPE_u4 B 1 % 7 = 0) && decide (t % 7 ≠ 0)) ||
  (decide (sigmaPE_u4 A 1 * sigmaPE_u4 B 1 % 11 = 0) && decide (t % 11 ≠ 0))

/-- A value D = σ(n) - 2n with filt_u4 A B D = true is impossible: 9 divides σ(n) but not 2n, and a
prime q in {5, 7, 11} dividing σ(A)σ(B) divides both σ(n) and n but not D. -/
private lemma filt_spec_u4 {A B P Y D : ℕ} (hP3 : ¬ 3 ∣ P)
    (hD : D + 2 * (1155 * (A * B * P)) = 2304 * ((sigmaPE_u4 A 1 * sigmaPE_u4 B 1) * Y))
    (hf : filt_u4 A B D = true) : False := by
  simp only [filt_u4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ((⟨⟨h9, hA3⟩, hB3⟩ | ⟨h5, h5'⟩) | ⟨h7, h7'⟩) | ⟨h11, h11'⟩
  · have hX : ¬ 3 ∣ A * B * P := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with hAB | hP
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hAB with hA | hB
        · omega
        · omega
      · exact hP3 hP
    generalize A * B * P = X at hD hX
    generalize sigmaPE_u4 A 1 * sigmaPE_u4 B 1 * Y = Z at hD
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
private def eqY_u4 (a b t y : ℕ) : Bool :=
  Nat.ble a b || Nat.ble 1 ((b - t) % (a - b)) || Nat.ble ((b - t) / (a - b)) y

private lemma eqY_spec_u4 {P Q t y z : ℕ} (ht : t < P) (heq : P * (y + 1) * (z + 1) = Q * y * z + t)
    (hyz : y < z) (h : eqY_u4 (Q * y) (P * (y + 1)) t y = true) : False := by
  have htb : t < P * (y + 1) := lt_of_lt_of_le ht (Nat.le_mul_of_pos_right P (by omega))
  simp only [eqY_u4, Bool.or_eq_true, Nat.ble_eq] at h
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

private lemma eqBig_u4 {P Q t y z : ℕ} (hPQ : P < Q)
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
private def eqXPQ_u4 (P Q cap3 t x : ℕ) : Bool :=
  Nat.blt P Q && Nat.blt t P &&
  (List.range ((min cap3 ((P + Q) / (Q - P) + 1) - x) / 2)).all (fun k =>
    eqY_u4 (Q * (x + 2 + 2 * k)) (P * (x + 2 + 2 * k + 1)) t (x + 2 + 2 * k))

private lemma eqX_spec_u4 {P Q cap3 t x y z : ℕ} (h : eqXPQ_u4 P Q cap3 t x = true)
    (hx : Odd x) (hy : Odd y) (hxy : x + 2 ≤ y) (hyc : y < cap3) (hyz : y < z)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) : False := by
  simp only [eqXPQ_u4, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hPQ, htP⟩, hall⟩ := h
  by_cases hbig : (P + Q) / (Q - P) + 1 ≤ y
  · exact eqBig_u4 hPQ heq hyz hbig
  · generalize (P + Q) / (Q - P) + 1 = M at hbig hall
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hk : j - i - 1 ∈ List.range ((min cap3 M - (2 * i + 1)) / 2) :=
      List.mem_range.mpr (by omega)
    have hj := List.all_eq_true.mp hall _ hk
    have hy' : 2 * i + 1 + 2 + 2 * (j - i - 1) = 2 * j + 1 := by omega
    rw [hy'] at hj
    exact eqY_spec_u4 htP heq hyz hj

private lemma four_le_u4 {c X2 X3 X4 : ℕ} (h2 : c ≤ X2) (h3 : c ≤ X3) (h4 : c ≤ X4)
    (hsq : c * c ≤ X2 ∨ c * c ≤ X3 ∨ c * c ≤ X4) : c * c * c * c ≤ X2 * X3 * X4 := by
  rcases hsq with h | h | h
  · exact Nat.mul_le_mul (Nat.mul_le_mul h h3) h4
  · calc c * c * c * c = c * (c * c) * c := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h) h4
  · calc c * c * c * c = c * c * (c * c) := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h

/-- smallF_u4 with a fast first test: a common factor with the product of the primes below 64 that is
smaller than m already shows m is not prime. -/
private def smallG_u4 (m : ℕ) : Bool :=
  Nat.blt 1 (Nat.gcd m 117288381359406970983270) &&
    (Nat.blt (Nat.gcd m 117288381359406970983270) m || smallF_u4 m)

private lemma smallG_spec_u4 {m : ℕ} (hp : m.Prime) (h : smallG_u4 m = true) : False := by
  simp only [smallG_u4, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2 | h2⟩ := h
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m 117288381359406970983270) with h3 | h3 <;> omega
  · exact smallF_spec_u4 hp h2

/-- exOK_u4 with a fourth route: for the one value te, the second tail prime is in a listed group whose
equation check (eqXPQ_u4) is proved in its own declaration. -/
private def exOKe_u4 (ivs : List (ℕ × ℕ)) (d1 C cap2 cap3 te t : ℕ) (eqss : List (List ℕ)) : Bool :=
  (List.range (cap2 - C)).all (fun i =>
    smallG_u4 (C + i) || (decide (C + i ≤ t) && covd_u4 ivs (t - (C + i))) ||
    (decide (cap3 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 ≤ t + 1 - cap3) && decide (t - (C + i) - 1 ≤ iv.2))) ||
    (decide (1000000000000000000000 ≤ d1 * C * C * C * C) && decide (t = te) &&
      eqss.any (fun xs => xs.any (fun x => decide (x = C + i)))))

private def checkPairG3_u4 (A B LL K Smin cap2 cap3 te : ℕ) (eqss : List (List ℕ)) (exs : List ℕ)
    (L : List ℕ) : Bool :=
  let S := L.sum
  let d1 := 1155 * A * B
  let ivs := subsetSumIvs_u4 L
  nodupBool_u4 L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE_u4 A 1 * sigmaPE_u4 B 1) &&
  decide (LL ≤ d1) &&
  decide (Smin ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ LL) && decide (S - LL ≤ iv.2)) &&
  exs.all (fun t => exOKe_u4 ivs d1 (B + 2) cap2 cap3 te t eqss) &&
  (List.range K).all (fun k =>
    let t := 6 + 12 * k
    exs.any (fun x => decide (t = x)) || filt_u4 A B t ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def boxNum3_u4 (A B cap2 cap3 cap4 LL K Smin : ℕ) : Prop :=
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

private def boxNum3D_u4 (A B cap2 cap3 cap4 LL K Smin : ℕ) :
    Decidable (boxNum3_u4 A B cap2 cap3 cap4 LL K Smin) := by
  delta boxNum3_u4; infer_instance

private def boxOK3_u4 (A B cap2 cap3 cap4 LL K Smin te : ℕ) (eqss : List (List ℕ)) (exs L : List ℕ) : Bool :=
  @decide (boxNum3_u4 A B cap2 cap3 cap4 LL K Smin) (boxNum3D_u4 A B cap2 cap3 cap4 LL K Smin) &&
  checkPairG3_u4 A B LL K Smin cap2 cap3 te eqss exs L

private lemma boxG3E_u4 {A B cap2 cap3 cap4 LL K Smin te : ℕ} {eqss : List (List ℕ)} {exs L0 : List ℕ}
    (hok : boxOK3_u4 A B cap2 cap3 cap4 LL K Smin te eqss exs L0 = true)
    (hE : ∀ xs ∈ eqss, xs.all (fun x =>
      eqXPQ_u4 (2304 * (A + 1) * (B + 1) * (x + 1)) (2 * (1155 * A * B) * x) cap3 te x) = true) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 3 (10^21) := by
  simp only [boxOK3_u4, Bool.and_eq_true] at hok
  obtain ⟨hnumb, hck⟩ := hok
  obtain ⟨hA1155, hAB, hAodd, hBodd, hcap2_2, hcap2, hcap3, hcap4, hlimA, hlimB, hCCC,
    hLL2, hLLK, hstep2c, hstep3c, hstep4c⟩ :=
    @of_decide_eq_true _ (boxNum3D_u4 A B cap2 cap3 cap4 LL K Smin) hnumb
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE_u4 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1 = 2304 := by decide
    calc sigmaPE_u4 3 1 * (sigmaPE_u4 5 1 * (sigmaPE_u4 7 1 * (sigmaPE_u4 11 1 *
          (sigmaPE_u4 A e * (sigmaPE_u4 B a1 * (sigmaPE_u4 p2 a2 * (sigmaPE_u4 p3 a3 * (sigmaPE_u4 p4 a4 * 1))))))))
        = (sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1) *
          sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 := by ring
      _ = 2304 * sigmaPE_u4 A e * sigmaPE_u4 B a1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 := by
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
      2304 * sigmaPE_u4 A 1 * sigmaPE_u4 B 1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 := hsig_eq0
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
      2304 * sigmaPE_u4 A 1 * sigmaPE_u4 B 1 * sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 := by
    rw [← hn_eq0, ← hsig_eq0]; exact hAb_div
  have hp2_lt : p2 < cap2 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio5_u4 (b1 := A) (b2 := B) (b3 := cap2) (b4 := cap2 + 2)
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
  have hsq : sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    sigma_tail3_u4 (C := B + 2) (by omega) hCCC hp2_C (by omega) (by omega)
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
  dsimp only [checkPairG3_u4] at hck
  set S0 := L0.sum
  set d1 := 1155 * A * B with hd1_def
  set ivs0 := subsetSumIvs_u4 L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hexs_all⟩, hsmall_all⟩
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE_u4 A 1 * sigmaPE_u4 B 1 := of_decide_eq_true hsig_b
  have hd1_ge : LL ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : Smin ≤ S0 := of_decide_eq_true hS0_b
  set P := p2 ^ a2 * p3 ^ a3 * p4 ^ a4 with hP_def
  have hn_d1 : n = d1 * P := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) := by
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
        cover_mul_prime_pow_sym_u4 hLLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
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
        exact Nat.mul_le_mul hS0_ge (le_trans hp2_C (le_trans hp2_le_pow (sigmaPE_ge_pow_u4 p2 a2)))
      have hstep3 : 2 * LL + p3 * LL ≤ (∑ d ∈ A1, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp3_lt.le
        omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym_u4 hLLpos (by omega) hndvd_A1_p3 hstep3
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
        exact Nat.mul_le_mul hS1_ge (le_trans hp3_C2 (le_trans hp3_le_pow (sigmaPE_ge_pow_u4 p3 a3)))
      have hstep4 : 2 * LL + p4 * LL ≤ (∑ d ∈ A2, d) + 1 := by
        have := Nat.mul_le_mul_right LL hp4_lt.le
        omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym_u4 hLLpos (by omega) hndvd_A2_p4 hstep4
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
      have hS3_eq : (∑ d ∈ A2, d) * sigmaPE_u4 p4 a4 =
          S0 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) := by
        rw [hA2_sum, hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) + d1 ≤ 2 * (d1 * P) := by
        have h := Nat.mul_le_mul_left d1
          (show sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 + 1 ≤ 2 * P from hsq)
        calc d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) + d1
            = d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4 + 1) := by ring
          _ ≤ d1 * (2 * P) := h
          _ = 2 * (d1 * P) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) =
          S0 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) +
            d1 * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE_u4 p4 a4 - LL := by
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
              2304 * ((sigmaPE_u4 A 1 * sigmaPE_u4 B 1) * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4)) := by
            have h2 : n = 1155 * (A * B * P) := by rw [hn_d1, hd1_def]; ring
            have h3 : ∑ d ∈ n.divisors, d =
                2304 * ((sigmaPE_u4 A 1 * sigmaPE_u4 B 1) * (sigmaPE_u4 p2 a2 * sigmaPE_u4 p3 a3 * sigmaPE_u4 p4 a4)) := by
              rw [hsig_eq]; ring
            have h1 := hAb_div
            dsimp only [Δ]
            clear * - h1 h2 h3
            omega
          exact filt_spec_u4 hP3 hD hfilt
        obtain ⟨t0, ht0, hDt⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = t0 := of_decide_eq_true hDt
        have hex : exOKe_u4 ivs0 d1 (B + 2) cap2 cap3 te t0 eqss = true := List.all_eq_true.mp hexs_all t0 ht0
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
        · exact (smallG_spec_u4 hp2_p hsm).elim
        · exact hins p2 hp2_p hp2_C hp2_dvd (Δ - p2) (covd_spec_u4 hvalid0 (by rw [hD]; exact hcv))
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
            have h4 := four_le_u4 (le_trans hp2_C hp2_le_pow) (le_trans (by omega) hp3_le_pow)
              (le_trans (by omega) hp4_le_pow) hsq
            have h5 : d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) ≤ n := by
              rw [hn_d1, hP_def]; exact Nat.mul_le_mul_left d1 h4
            have h6 : d1 * (B + 2) * (B + 2) * (B + 2) * (B + 2) =
                d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) := by ring
            omega
          obtain ⟨rfl, rfl, rfl⟩ := hexp
          have hs1 : ∀ p, sigmaPE_u4 p 1 = p + 1 := fun p => by
            show sigmaPE_u4 p 0 + p ^ (0 + 1) = p + 1
            simp [sigmaPE_u4, add_comm]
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
          exact (eqX_spec_u4 heqx hp2_odd hp3_odd (by omega) hp3_lt (by omega) heq).elim
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement_u4 hn_pos hAb_div hT hTsum)

private lemma boxG3_u4 {A B cap2 cap3 cap4 LL K Smin : ℕ} {exs L0 : List ℕ}
    (hok : boxOK3_u4 A B cap2 cap3 cap4 LL K Smin 0 [] exs L0 = true) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(B,1,false)] (B + 2) 3 (10^21) :=
  boxG3E_u4 hok (by simp)

private def certOK3E_u4 (A te : ℕ) (eqss : List (List ℕ)) (c : List ℕ) : Bool :=
  boxOK3_u4 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    te eqss (c.drop 7) (genBase_u4 A (c.getD 0 0) 1 1)

private def certOK3_u4 (A : ℕ) (c : List ℕ) : Bool :=
  boxOK3_u4 A (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0) (c.getD 6 0)
    0 [] (c.drop 7) (genBase_u4 A (c.getD 0 0) 1 1)

private def tailNum4_u4 (A Q : ℕ) : Prop :=
  1150 < A ∧ A % 2 = 1 ∧ 2 ≤ Q ∧
  2304 * A * Q * (Q + 2) * (Q + 4) * (Q + 6) ≤
    2 * ((A - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1) * (Q + 6 - 1)) * 1155

private def tailNum4D_u4 (A Q : ℕ) : Decidable (tailNum4_u4 A Q) := by
  delta tailNum4_u4; infer_instance

private def tailOK4_u4 (A Q : ℕ) : Bool := @decide (tailNum4_u4 A Q) (tailNum4D_u4 A Q)

private lemma tailG4_u4 {A Q : ℕ} (hok : tailOK4_u4 A Q = true) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] Q 4 (10^21) := by
  obtain ⟨hA1155, _, hQ2, hc⟩ := @of_decide_eq_true _ (tailNum4D_u4 A Q) hok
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 * sigmaPE_u4 q4 b4 := by
    have h := sum_divisors_eq_prod_sigmaPE_u4 _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1 = 2304 := by decide
    calc sigmaPE_u4 3 1 * (sigmaPE_u4 5 1 * (sigmaPE_u4 7 1 * (sigmaPE_u4 11 1 *
          (sigmaPE_u4 A e * (sigmaPE_u4 q1 b1 * (sigmaPE_u4 q2 b2 * (sigmaPE_u4 q3 b3 * (sigmaPE_u4 q4 b4 * 1))))))))
        = (sigmaPE_u4 3 1 * sigmaPE_u4 5 1 * sigmaPE_u4 7 1 * sigmaPE_u4 11 1) *
          sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 * sigmaPE_u4 q4 b4 := by ring
      _ = 2304 * sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 * sigmaPE_u4 q4 b4 := by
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
      2304 * sigmaPE_u4 A e * sigmaPE_u4 q1 b1 * sigmaPE_u4 q2 b2 * sigmaPE_u4 q3 b3 * sigmaPE_u4 q4 b4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  exact absurd hAb_raw (not_lt.mpr (ratio5_u4 (b1 := A) (b2 := Q) (b3 := Q + 2) (b4 := Q + 4)
    (b5 := Q + 6) (by omega) hQ2 (by omega) (by omega) (by omega) le_rfl hq1 (by omega) (by omega)
    (by omega) hc))

private def windowOK4_u4 (A HI Q : ℕ) (Bs : List ℕ) : Bool :=
  tailOK4_u4 A Q && decide (HI % 2 = 1) &&
  (List.range ((Q - HI) / 2 + 1)).all (fun k => winBody_u4 Q Bs (HI + 2 * k))

private lemma linkG4_u4 {A HI Q : ℕ} {Bs : List ℕ} (hok : windowOK4_u4 A HI Q Bs = true)
    (hbox : ∀ q ∈ Bs, Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false),(q,1,false)]
      (q + 2) 3 (10^21)) :
    Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(A,1,false)] HI 4 (10^21) := by
  simp only [windowOK4_u4, Bool.and_eq_true] at hok
  obtain ⟨⟨htail, hHIodd⟩, hwin⟩ := hok
  have hHI : HI % 2 = 1 := of_decide_eq_true hHIodd
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : Q ≤ q
  · exact tailG4_u4 htail xs [(q, a), y2, y3, y4] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  obtain ⟨j, hj⟩ := hqodd
  have hk : (q - HI) / 2 ∈ List.range ((Q - HI) / 2 + 1) := List.mem_range.mpr (by omega)
  have hm : HI + 2 * ((q - HI) / 2) = q := by omega
  have hck := List.all_eq_true.mp hwin _ hk
  rw [hm] at hck
  simp only [winBody_u4, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) hbig
  · exact (smallF_spec_u4 hqp hsmall).elim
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

private def WCloses_u4 (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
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

private def bandOK_u4 (LO HI : ℕ) (As : List ℕ) : Bool :=
  decide (0 < HI) && decide (LO % 2 = 1) &&
  (List.range ((HI - LO) / 2 + 1)).all (fun k => winBody_u4 HI As (LO + 2 * k))

private lemma bandG5_u4 {LO HI : ℕ} {As : List ℕ} (hok : bandOK_u4 LO HI As = true)
    (hA : ∀ q ∈ As, Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
      (q + 2) 4 (10^21)) :
    WCloses_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true)] LO HI 5 (10^21) := by
  simp only [bandOK_u4, Bool.and_eq_true] at hok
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
  simp only [winBody_u4, Bool.or_eq_true] at hck
  rcases hck with (hQ | hsmall) | hcert
  · exact absurd (of_decide_eq_true hQ) (by omega)
  · exact (smallF_spec_u4 hqp hsmall).elim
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

private def ok1229_1231C_u4 : PLift (certOK3_u4 1229 [1231, 3079, 21544, 375819, 4845, 404, 1743991095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1231_u4 : certOK3_u4 1229 [1231, 3079, 21544, 375819, 4845, 404, 1743991095] = true := ok1229_1231C_u4.down
private def ok1229_1237C_u4 : PLift (certOK3_u4 1229 [1237, 3066, 21440, 370385, 3624, 302, 1752477645] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1237_u4 : certOK3_u4 1229 [1237, 3066, 21440, 370385, 3624, 302, 1752477645] = true := ok1229_1237C_u4.down
private def eq1229_1249_0C_u4 : PLift ([2473, 2477].all (fun x =>
    eqXPQ_u4 (2304 * (1229 + 1) * (1249 + 1) * (x + 1)) (2 * (1155 * 1229 * 1249) * x) 21234 3630 x) = true) := ⟨by decide +kernel⟩
private lemma eq1229_1249_u4 : ∀ xs ∈ [[2473, 2477]], xs.all (fun x =>
    eqXPQ_u4 (2304 * (1229 + 1) * (1249 + 1) * (x + 1)) (2 * (1155 * 1229 * 1249) * x) 21234 3630 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1229_1249_0C_u4.down]
private def ok1229_1249C_u4 : PLift (certOK3E_u4 1229 3630 [[2473, 2477]] [1249, 3042, 21234, 359829, 3636, 303, 1769450745, 3630] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1249_u4 : certOK3E_u4 1229 3630 [[2473, 2477]] [1249, 3042, 21234, 359829, 3636, 303, 1769450745, 3630] = true := ok1229_1249C_u4.down
private def ok1229_1259C_u4 : PLift (certOK3_u4 1229 [1259, 3023, 21066, 351336, 3646, 304, 1783594995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1259_u4 : certOK3_u4 1229 [1259, 3023, 21066, 351336, 3646, 304, 1783594995] = true := ok1229_1259C_u4.down
private def ok1229_1277C_u4 : PLift (certOK3_u4 1229 [1277, 2989, 20769, 336710, 3664, 305, 1809054645] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1277_u4 : certOK3_u4 1229 [1277, 2989, 20769, 336710, 3664, 305, 1809054645] = true := ok1229_1277C_u4.down
private def ok1229_1279C_u4 : PLift (certOK3_u4 1229 [1279, 2985, 20736, 335136, 3666, 305, 1811883495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1279_u4 : certOK3_u4 1229 [1279, 2985, 20736, 335136, 3666, 305, 1811883495] = true := ok1229_1279C_u4.down
private def ok1229_1283C_u4 : PLift (certOK3_u4 1229 [1283, 2978, 20672, 332016, 3670, 306, 1817541195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1283_u4 : certOK3_u4 1229 [1283, 2978, 20672, 332016, 3670, 306, 1817541195] = true := ok1229_1283C_u4.down
private def ok1229_1289C_u4 : PLift (certOK3_u4 1229 [1289, 2967, 20576, 327408, 3676, 306, 1826027745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1289_u4 : certOK3_u4 1229 [1289, 2967, 20576, 327408, 3676, 306, 1826027745] = true := ok1229_1289C_u4.down
private def ok1229_1291C_u4 : PLift (certOK3_u4 1229 [1291, 2964, 20544, 325891, 3678, 306, 1828856595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1291_u4 : certOK3_u4 1229 [1291, 2964, 20544, 325891, 3678, 306, 1828856595] = true := ok1229_1291C_u4.down
private def ok1229_1297C_u4 : PLift (certOK3_u4 1229 [1297, 2953, 20449, 321396, 3684, 307, 1837343145] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1297_u4 : certOK3_u4 1229 [1297, 2953, 20449, 321396, 3684, 307, 1837343145] = true := ok1229_1297C_u4.down
private def ok1229_1301C_u4 : PLift (certOK3_u4 1229 [1301, 2946, 20386, 318445, 3685, 307, 1843000845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1301_u4 : certOK3_u4 1229 [1301, 2946, 20386, 318445, 3685, 307, 1843000845] = true := ok1229_1301C_u4.down
private def ok1229_1303C_u4 : PLift (certOK3_u4 1229 [1303, 2943, 20355, 316983, 3690, 307, 1845829695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1303_u4 : certOK3_u4 1229 [1303, 2943, 20355, 316983, 3690, 307, 1845829695] = true := ok1229_1303C_u4.down
private def ok1229_1307C_u4 : PLift (certOK3_u4 1229 [1307, 2936, 20293, 314086, 3690, 307, 1851487395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1307_u4 : certOK3_u4 1229 [1307, 2936, 20293, 314086, 3690, 307, 1851487395] = true := ok1229_1307C_u4.down
private def ok1229_1319C_u4 : PLift (certOK3_u4 1229 [1319, 2916, 20108, 305604, 1158, 96, 1868460495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1319_u4 : certOK3_u4 1229 [1319, 2916, 20108, 305604, 1158, 96, 1868460495] = true := ok1229_1319C_u4.down
private def ok1229_1321C_u4 : PLift (certOK3_u4 1229 [1321, 2913, 20078, 304220, 1158, 96, 1871289345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1321_u4 : certOK3_u4 1229 [1321, 2913, 20078, 304220, 1158, 96, 1871289345] = true := ok1229_1321C_u4.down
private def ok1229_1327C_u4 : PLift (certOK3_u4 1229 [1327, 2903, 19987, 300119, 1158, 96, 1879775895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1327_u4 : certOK3_u4 1229 [1327, 2903, 19987, 300119, 1158, 96, 1879775895] = true := ok1229_1327C_u4.down
private def ok1229_1361C_u4 : PLift (certOK3_u4 1229 [1361, 2851, 19488, 278215, 1158, 96, 1927866345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1361_u4 : certOK3_u4 1229 [1361, 2851, 19488, 278215, 1158, 96, 1927866345] = true := ok1229_1361C_u4.down
private def ok1229_1367C_u4 : PLift (certOK3_u4 1229 [1367, 2843, 19403, 274573, 1158, 96, 1936352895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1367_u4 : certOK3_u4 1229 [1367, 2843, 19403, 274573, 1158, 96, 1936352895] = true := ok1229_1367C_u4.down
private def ok1229_1373C_u4 : PLift (certOK3_u4 1229 [1373, 2834, 19318, 270994, 1158, 96, 1944839445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1373_u4 : certOK3_u4 1229 [1373, 2834, 19318, 270994, 1158, 96, 1944839445] = true := ok1229_1373C_u4.down
private def ok1229_1381C_u4 : PLift (certOK3_u4 1229 [1381, 2823, 19206, 266318, 1158, 96, 1956154845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1381_u4 : certOK3_u4 1229 [1381, 2823, 19206, 266318, 1158, 96, 1956154845] = true := ok1229_1381C_u4.down
private def ok1229_1399C_u4 : PLift (certOK3_u4 1229 [1399, 2798, 18959, 256185, 1158, 96, 1981614495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1399_u4 : certOK3_u4 1229 [1399, 2798, 18959, 256185, 1158, 96, 1981614495] = true := ok1229_1399C_u4.down
private def ok1229_1409C_u4 : PLift (certOK3_u4 1229 [1409, 2785, 18825, 250776, 1158, 96, 1995758745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1409_u4 : certOK3_u4 1229 [1409, 2785, 18825, 250776, 1158, 96, 1995758745] = true := ok1229_1409C_u4.down
private def ok1229_1423C_u4 : PLift (certOK3_u4 1229 [1423, 2767, 18640, 243458, 1158, 96, 2015560695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1423_u4 : certOK3_u4 1229 [1423, 2767, 18640, 243458, 1158, 96, 2015560695] = true := ok1229_1423C_u4.down
private def ok1229_1427C_u4 : PLift (certOK3_u4 1229 [1427, 2762, 18587, 241419, 1158, 96, 2021218395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1427_u4 : certOK3_u4 1229 [1427, 2762, 18587, 241419, 1158, 96, 2021218395] = true := ok1229_1427C_u4.down
private def ok1229_1429C_u4 : PLift (certOK3_u4 1229 [1429, 2760, 18561, 240408, 1158, 96, 2024047245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1429_u4 : certOK3_u4 1229 [1429, 2760, 18561, 240408, 1158, 96, 2024047245] = true := ok1229_1429C_u4.down
private def ok1229_1433C_u4 : PLift (certOK3_u4 1229 [1433, 2755, 18510, 238403, 1158, 96, 2029704945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1433_u4 : certOK3_u4 1229 [1433, 2755, 18510, 238403, 1158, 96, 2029704945] = true := ok1229_1433C_u4.down
private def ok1229_1439C_u4 : PLift (certOK3_u4 1229 [1439, 2747, 18432, 235438, 1158, 96, 2038191495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1439_u4 : certOK3_u4 1229 [1439, 2747, 18432, 235438, 1158, 96, 2038191495] = true := ok1229_1439C_u4.down
private def ok1229_1447C_u4 : PLift (certOK3_u4 1229 [1447, 2738, 18331, 231560, 1158, 96, 2049506895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1447_u4 : certOK3_u4 1229 [1447, 2738, 18331, 231560, 1158, 96, 2049506895] = true := ok1229_1447C_u4.down
private def ok1229_1451C_u4 : PLift (certOK3_u4 1229 [1451, 2733, 18280, 229652, 1158, 96, 2055164595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1451_u4 : certOK3_u4 1229 [1451, 2733, 18280, 229652, 1158, 96, 2055164595] = true := ok1229_1451C_u4.down
private def ok1229_1453C_u4 : PLift (certOK3_u4 1229 [1453, 2730, 18255, 228707, 1158, 96, 2057993445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1453_u4 : certOK3_u4 1229 [1453, 2730, 18255, 228707, 1158, 96, 2057993445] = true := ok1229_1453C_u4.down
private def ok1229_1459C_u4 : PLift (certOK3_u4 1229 [1459, 2723, 18180, 225901, 1158, 96, 2066479995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1459_u4 : certOK3_u4 1229 [1459, 2723, 18180, 225901, 1158, 96, 2066479995] = true := ok1229_1459C_u4.down
private def ok1229_1471C_u4 : PLift (certOK3_u4 1229 [1471, 2710, 18032, 220424, 1158, 96, 2083453095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1471_u4 : certOK3_u4 1229 [1471, 2710, 18032, 220424, 1158, 96, 2083453095] = true := ok1229_1471C_u4.down
private def ok1229_1481C_u4 : PLift (certOK3_u4 1229 [1481, 2698, 17910, 215995, 1158, 96, 2097597345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1481_u4 : certOK3_u4 1229 [1481, 2698, 17910, 215995, 1158, 96, 2097597345] = true := ok1229_1481C_u4.down
private def ok1229_1483C_u4 : PLift (certOK3_u4 1229 [1483, 2696, 17886, 215124, 1158, 96, 2100426195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1483_u4 : certOK3_u4 1229 [1483, 2696, 17886, 215124, 1158, 96, 2100426195] = true := ok1229_1483C_u4.down
private def ok1229_1487C_u4 : PLift (certOK3_u4 1229 [1487, 2692, 17838, 213395, 1158, 96, 2106083895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1487_u4 : certOK3_u4 1229 [1487, 2692, 17838, 213395, 1158, 96, 2106083895] = true := ok1229_1487C_u4.down
private def ok1229_1489C_u4 : PLift (certOK3_u4 1229 [1489, 2690, 17814, 212537, 1158, 96, 2108912745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1489_u4 : certOK3_u4 1229 [1489, 2690, 17814, 212537, 1158, 96, 2108912745] = true := ok1229_1489C_u4.down
private def ok1229_1493C_u4 : PLift (certOK3_u4 1229 [1493, 2685, 17766, 210836, 1158, 96, 2114570445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1493_u4 : certOK3_u4 1229 [1493, 2685, 17766, 210836, 1158, 96, 2114570445] = true := ok1229_1493C_u4.down
private def ok1229_1499C_u4 : PLift (certOK3_u4 1229 [1499, 2679, 17695, 208318, 1158, 96, 2123056995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1499_u4 : certOK3_u4 1229 [1499, 2679, 17695, 208318, 1158, 96, 2123056995] = true := ok1229_1499C_u4.down
private def ok1229_1511C_u4 : PLift (certOK3_u4 1229 [1511, 2666, 17555, 203400, 1158, 96, 2140030095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1511_u4 : certOK3_u4 1229 [1511, 2666, 17555, 203400, 1158, 96, 2140030095] = true := ok1229_1511C_u4.down
private def ok1229_1523C_u4 : PLift (certOK3_u4 1229 [1523, 2654, 17416, 198636, 1158, 96, 2157003195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1523_u4 : certOK3_u4 1229 [1523, 2654, 17416, 198636, 1158, 96, 2157003195] = true := ok1229_1523C_u4.down
private def ok1229_1531C_u4 : PLift (certOK3_u4 1229 [1531, 2646, 17326, 195543, 1158, 96, 2168318595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1531_u4 : certOK3_u4 1229 [1531, 2646, 17326, 195543, 1158, 96, 2168318595] = true := ok1229_1531C_u4.down
private def ok1229_1543C_u4 : PLift (certOK3_u4 1229 [1543, 2634, 17191, 191022, 1158, 96, 2185291695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1543_u4 : certOK3_u4 1229 [1543, 2634, 17191, 191022, 1158, 96, 2185291695] = true := ok1229_1543C_u4.down
private def ok1229_1549C_u4 : PLift (certOK3_u4 1229 [1549, 2628, 17124, 188813, 1158, 96, 2193778245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1549_u4 : certOK3_u4 1229 [1549, 2628, 17124, 188813, 1158, 96, 2193778245] = true := ok1229_1549C_u4.down
private def ok1229_1553C_u4 : PLift (certOK3_u4 1229 [1553, 2624, 17080, 187360, 1158, 96, 2199435945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1553_u4 : certOK3_u4 1229 [1553, 2624, 17080, 187360, 1158, 96, 2199435945] = true := ok1229_1553C_u4.down
private def ok1229_1559C_u4 : PLift (certOK3_u4 1229 [1559, 2619, 17015, 185208, 1158, 96, 2207922495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1559_u4 : certOK3_u4 1229 [1559, 2619, 17015, 185208, 1158, 96, 2207922495] = true := ok1229_1559C_u4.down
private def ok1229_1567C_u4 : PLift (certOK3_u4 1229 [1567, 2611, 16928, 182389, 1158, 96, 2219237895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1567_u4 : certOK3_u4 1229 [1567, 2611, 16928, 182389, 1158, 96, 2219237895] = true := ok1229_1567C_u4.down
private def ok1229_1571C_u4 : PLift (certOK3_u4 1229 [1571, 2608, 16885, 181001, 1158, 96, 2224895595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1571_u4 : certOK3_u4 1229 [1571, 2608, 16885, 181001, 1158, 96, 2224895595] = true := ok1229_1571C_u4.down
private def ok1229_1579C_u4 : PLift (certOK3_u4 1229 [1579, 2600, 16799, 178268, 1158, 96, 2236210995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1579_u4 : certOK3_u4 1229 [1579, 2600, 16799, 178268, 1158, 96, 2236210995] = true := ok1229_1579C_u4.down
private def ok1229_1583C_u4 : PLift (certOK3_u4 1229 [1583, 2597, 16757, 176921, 1158, 96, 2241868695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1583_u4 : certOK3_u4 1229 [1583, 2597, 16757, 176921, 1158, 96, 2241868695] = true := ok1229_1583C_u4.down
private def ok1229_1597C_u4 : PLift (certOK3_u4 1229 [1597, 2584, 16610, 172315, 1158, 96, 2261670645] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1597_u4 : certOK3_u4 1229 [1597, 2584, 16610, 172315, 1158, 96, 2261670645] = true := ok1229_1597C_u4.down
private def ok1229_1601C_u4 : PLift (certOK3_u4 1229 [1601, 2581, 16569, 171028, 1158, 96, 2267328345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1601_u4 : certOK3_u4 1229 [1601, 2581, 16569, 171028, 1158, 96, 2267328345] = true := ok1229_1601C_u4.down
private def ok1229_1607C_u4 : PLift (certOK3_u4 1229 [1607, 2576, 16507, 169122, 1158, 96, 2275814895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1607_u4 : certOK3_u4 1229 [1607, 2576, 16507, 169122, 1158, 96, 2275814895] = true := ok1229_1607C_u4.down
private def ok1229_1609C_u4 : PLift (certOK3_u4 1229 [1609, 2574, 16486, 168493, 1158, 96, 2278643745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1609_u4 : certOK3_u4 1229 [1609, 2574, 16486, 168493, 1158, 96, 2278643745] = true := ok1229_1609C_u4.down
private def ok1229_1613C_u4 : PLift (certOK3_u4 1229 [1613, 2571, 16445, 167244, 1158, 96, 2284301445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1613_u4 : certOK3_u4 1229 [1613, 2571, 16445, 167244, 1158, 96, 2284301445] = true := ok1229_1613C_u4.down
private def ok1229_1619C_u4 : PLift (certOK3_u4 1229 [1619, 2565, 16384, 165394, 1158, 96, 2292787995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1619_u4 : certOK3_u4 1229 [1619, 2565, 16384, 165394, 1158, 96, 2292787995] = true := ok1229_1619C_u4.down
private def ok1229_1621C_u4 : PLift (certOK3_u4 1229 [1621, 2564, 16364, 164783, 1158, 96, 2295616845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1621_u4 : certOK3_u4 1229 [1621, 2564, 16364, 164783, 1158, 96, 2295616845] = true := ok1229_1621C_u4.down
private def ok1229_1627C_u4 : PLift (certOK3_u4 1229 [1627, 2559, 16304, 162969, 1158, 96, 2304103395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1627_u4 : certOK3_u4 1229 [1627, 2559, 16304, 162969, 1158, 96, 2304103395] = true := ok1229_1627C_u4.down
private def ok1229_1637C_u4 : PLift (certOK3_u4 1229 [1637, 2551, 16204, 160004, 1158, 96, 2318247645] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1637_u4 : certOK3_u4 1229 [1637, 2551, 16204, 160004, 1158, 96, 2318247645] = true := ok1229_1637C_u4.down
private def ok1229_1657C_u4 : PLift (certOK3_u4 1229 [1657, 2535, 16009, 154287, 1158, 96, 2346536145] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1657_u4 : certOK3_u4 1229 [1657, 2535, 16009, 154287, 1158, 96, 2346536145] = true := ok1229_1657C_u4.down
private def ok1229_1663C_u4 : PLift (certOK3_u4 1229 [1663, 2530, 15951, 152625, 1158, 96, 2355022695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1663_u4 : certOK3_u4 1229 [1663, 2530, 15951, 152625, 1158, 96, 2355022695] = true := ok1229_1663C_u4.down
private def ok1229_1667C_u4 : PLift (certOK3_u4 1229 [1667, 2527, 15913, 151530, 1158, 96, 2360680395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1667_u4 : certOK3_u4 1229 [1667, 2527, 15913, 151530, 1158, 96, 2360680395] = true := ok1229_1667C_u4.down
private def ok1229_1669C_u4 : PLift (certOK3_u4 1229 [1669, 2525, 15894, 150987, 1158, 96, 2363509245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1669_u4 : certOK3_u4 1229 [1669, 2525, 15894, 150987, 1158, 96, 2363509245] = true := ok1229_1669C_u4.down
private def ok1229_1693C_u4 : PLift (certOK3_u4 1229 [1693, 2507, 15669, 144664, 1158, 96, 2397455445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1693_u4 : certOK3_u4 1229 [1693, 2507, 15669, 144664, 1158, 96, 2397455445] = true := ok1229_1693C_u4.down
private def ok1229_1697C_u4 : PLift (certOK3_u4 1229 [1697, 2505, 15632, 143644, 1158, 96, 2403113145] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1697_u4 : certOK3_u4 1229 [1697, 2505, 15632, 143644, 1158, 96, 2403113145] = true := ok1229_1697C_u4.down
private def ok1229_1699C_u4 : PLift (certOK3_u4 1229 [1699, 2503, 15613, 143138, 1158, 96, 2405941995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1699_u4 : certOK3_u4 1229 [1699, 2503, 15613, 143138, 1158, 96, 2405941995] = true := ok1229_1699C_u4.down
private def ok1229_1709C_u4 : PLift (certOK3_u4 1229 [1709, 2496, 15522, 140643, 1158, 96, 2420086245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1709_u4 : certOK3_u4 1229 [1709, 2496, 15522, 140643, 1158, 96, 2420086245] = true := ok1229_1709C_u4.down
private def ok1229_1721C_u4 : PLift (certOK3_u4 1229 [1721, 2487, 15414, 137725, 1158, 96, 2437059345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1721_u4 : certOK3_u4 1229 [1721, 2487, 15414, 137725, 1158, 96, 2437059345] = true := ok1229_1721C_u4.down
private def ok1229_1723C_u4 : PLift (certOK3_u4 1229 [1723, 2486, 15396, 137246, 1158, 96, 2439888195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1723_u4 : certOK3_u4 1229 [1723, 2486, 15396, 137246, 1158, 96, 2439888195] = true := ok1229_1723C_u4.down
private def ok1229_1733C_u4 : PLift (certOK3_u4 1229 [1733, 2479, 15307, 134887, 1158, 96, 2454032445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1733_u4 : certOK3_u4 1229 [1733, 2479, 15307, 134887, 1158, 96, 2454032445] = true := ok1229_1733C_u4.down
private def ok1229_1741C_u4 : PLift (certOK3_u4 1229 [1741, 2474, 15237, 133038, 1158, 96, 2465347845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1741_u4 : certOK3_u4 1229 [1741, 2474, 15237, 133038, 1158, 96, 2465347845] = true := ok1229_1741C_u4.down
private def ok1229_1747C_u4 : PLift (certOK3_u4 1229 [1747, 2470, 15185, 131674, 1158, 96, 2473834395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1747_u4 : certOK3_u4 1229 [1747, 2470, 15185, 131674, 1158, 96, 2473834395] = true := ok1229_1747C_u4.down
private def ok1229_1753C_u4 : PLift (certOK3_u4 1229 [1753, 2466, 15133, 130328, 1158, 96, 2482320945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1753_u4 : certOK3_u4 1229 [1753, 2466, 15133, 130328, 1158, 96, 2482320945] = true := ok1229_1753C_u4.down
private def ok1229_1759C_u4 : PLift (certOK3_u4 1229 [1759, 2462, 15081, 129000, 1158, 96, 2490807495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1759_u4 : certOK3_u4 1229 [1759, 2462, 15081, 129000, 1158, 96, 2490807495] = true := ok1229_1759C_u4.down
private def ok1229_1777C_u4 : PLift (certOK3_u4 1229 [1777, 2450, 14928, 125124, 1158, 96, 2516267145] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1777_u4 : certOK3_u4 1229 [1777, 2450, 14928, 125124, 1158, 96, 2516267145] = true := ok1229_1777C_u4.down
private def ok1229_1783C_u4 : PLift (certOK3_u4 1229 [1783, 2446, 14878, 123866, 1158, 96, 2524753695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1783_u4 : certOK3_u4 1229 [1783, 2446, 14878, 123866, 1158, 96, 2524753695] = true := ok1229_1783C_u4.down
private def ok1229_1787C_u4 : PLift (certOK3_u4 1229 [1787, 2444, 14845, 123037, 1158, 96, 2530411395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1787_u4 : certOK3_u4 1229 [1787, 2444, 14845, 123037, 1158, 96, 2530411395] = true := ok1229_1787C_u4.down
private def ok1229_1789C_u4 : PLift (certOK3_u4 1229 [1789, 2443, 14828, 122626, 1158, 96, 2533240245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1789_u4 : certOK3_u4 1229 [1789, 2443, 14828, 122626, 1158, 96, 2533240245] = true := ok1229_1789C_u4.down
private def ok1229_1801C_u4 : PLift (certOK3_u4 1229 [1801, 2435, 14730, 120194, 1158, 96, 2550213345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1801_u4 : certOK3_u4 1229 [1801, 2435, 14730, 120194, 1158, 96, 2550213345] = true := ok1229_1801C_u4.down
private def ok1229_1811C_u4 : PLift (certOK3_u4 1229 [1811, 2429, 14648, 118216, 1158, 96, 2564357595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1811_u4 : certOK3_u4 1229 [1811, 2429, 14648, 118216, 1158, 96, 2564357595] = true := ok1229_1811C_u4.down
private def ok1229_1823C_u4 : PLift (certOK3_u4 1229 [1823, 2422, 14552, 115899, 1158, 96, 2581330695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1823_u4 : certOK3_u4 1229 [1823, 2422, 14552, 115899, 1158, 96, 2581330695] = true := ok1229_1823C_u4.down
private def ok1229_1831C_u4 : PLift (certOK3_u4 1229 [1831, 2417, 14488, 114388, 1158, 96, 2592646095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1831_u4 : certOK3_u4 1229 [1831, 2417, 14488, 114388, 1158, 96, 2592646095] = true := ok1229_1831C_u4.down
private def ok1229_1847C_u4 : PLift (certOK3_u4 1229 [1847, 2408, 14363, 111444, 1158, 96, 2615276895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1847_u4 : certOK3_u4 1229 [1847, 2408, 14363, 111444, 1158, 96, 2615276895] = true := ok1229_1847C_u4.down
private def ok1229_1861C_u4 : PLift (certOK3_u4 1229 [1861, 2400, 14255, 108951, 1158, 96, 2635078845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1861_u4 : certOK3_u4 1229 [1861, 2400, 14255, 108951, 1158, 96, 2635078845] = true := ok1229_1861C_u4.down
private def ok1229_1867C_u4 : PLift (certOK3_u4 1229 [1867, 2397, 14209, 107905, 1158, 96, 2643565395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1867_u4 : certOK3_u4 1229 [1867, 2397, 14209, 107905, 1158, 96, 2643565395] = true := ok1229_1867C_u4.down
private def ok1229_1871C_u4 : PLift (certOK3_u4 1229 [1871, 2395, 14179, 107215, 1158, 96, 2649223095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1871_u4 : certOK3_u4 1229 [1871, 2395, 14179, 107215, 1158, 96, 2649223095] = true := ok1229_1871C_u4.down
private def ok1229_1873C_u4 : PLift (certOK3_u4 1229 [1873, 2394, 14164, 106872, 1158, 96, 2652051945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1873_u4 : certOK3_u4 1229 [1873, 2394, 14164, 106872, 1158, 96, 2652051945] = true := ok1229_1873C_u4.down
private def ok1229_1877C_u4 : PLift (certOK3_u4 1229 [1877, 2392, 14134, 106191, 1158, 96, 2657709645] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1877_u4 : certOK3_u4 1229 [1877, 2392, 14134, 106191, 1158, 96, 2657709645] = true := ok1229_1877C_u4.down
private def ok1229_1879C_u4 : PLift (certOK3_u4 1229 [1879, 2391, 14119, 105853, 1158, 96, 2660538495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1879_u4 : certOK3_u4 1229 [1879, 2391, 14119, 105853, 1158, 96, 2660538495] = true := ok1229_1879C_u4.down
private def ok1229_1889C_u4 : PLift (certOK3_u4 1229 [1889, 2385, 14044, 104182, 1158, 96, 2674682745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1889_u4 : certOK3_u4 1229 [1889, 2385, 14044, 104182, 1158, 96, 2674682745] = true := ok1229_1889C_u4.down
private def ok1229_1901C_u4 : PLift (certOK3_u4 1229 [1901, 2379, 13955, 102224, 1158, 96, 2691655845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1901_u4 : certOK3_u4 1229 [1901, 2379, 13955, 102224, 1158, 96, 2691655845] = true := ok1229_1901C_u4.down
private def ok1229_1907C_u4 : PLift (certOK3_u4 1229 [1907, 2376, 13911, 101263, 1158, 96, 2700142395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1907_u4 : certOK3_u4 1229 [1907, 2376, 13911, 101263, 1158, 96, 2700142395] = true := ok1229_1907C_u4.down
private def ok1229_1913C_u4 : PLift (certOK3_u4 1229 [1913, 2373, 13868, 100314, 1158, 96, 2708628945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1913_u4 : certOK3_u4 1229 [1913, 2373, 13868, 100314, 1158, 96, 2708628945] = true := ok1229_1913C_u4.down
private def ok1229_1931C_u4 : PLift (certOK3_u4 1229 [1931, 2363, 13739, 97538, 1158, 96, 2734088595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1931_u4 : certOK3_u4 1229 [1931, 2363, 13739, 97538, 1158, 96, 2734088595] = true := ok1229_1931C_u4.down
private def ok1229_1933C_u4 : PLift (certOK3_u4 1229 [1933, 2362, 13724, 97236, 1158, 96, 2736917445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1933_u4 : certOK3_u4 1229 [1933, 2362, 13724, 97236, 1158, 96, 2736917445] = true := ok1229_1933C_u4.down
private def ok1229_1949C_u4 : PLift (certOK3_u4 1229 [1949, 2355, 13612, 94863, 1158, 96, 2759548245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1949_u4 : certOK3_u4 1229 [1949, 2355, 13612, 94863, 1158, 96, 2759548245] = true := ok1229_1949C_u4.down
private def ok1229_1951C_u4 : PLift (certOK3_u4 1229 [1951, 2354, 13598, 94572, 1158, 96, 2762377095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1951_u4 : certOK3_u4 1229 [1951, 2354, 13598, 94572, 1158, 96, 2762377095] = true := ok1229_1951C_u4.down
private def ok1229_1973C_u4 : PLift (certOK3_u4 1229 [1973, 2343, 13446, 91447, 1158, 96, 2793494445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1973_u4 : certOK3_u4 1229 [1973, 2343, 13446, 91447, 1158, 96, 2793494445] = true := ok1229_1973C_u4.down
private def ok1229_1979C_u4 : PLift (certOK3_u4 1229 [1979, 2340, 13406, 90618, 1158, 96, 2801980995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1979_u4 : certOK3_u4 1229 [1979, 2340, 13406, 90618, 1158, 96, 2801980995] = true := ok1229_1979C_u4.down
private def ok1229_1987C_u4 : PLift (certOK3_u4 1229 [1987, 2337, 13352, 89529, 1158, 96, 2813296395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1987_u4 : certOK3_u4 1229 [1987, 2337, 13352, 89529, 1158, 96, 2813296395] = true := ok1229_1987C_u4.down
private def ok1229_1993C_u4 : PLift (certOK3_u4 1229 [1993, 2334, 13311, 88724, 1158, 96, 2821782945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1993_u4 : certOK3_u4 1229 [1993, 2334, 13311, 88724, 1158, 96, 2821782945] = true := ok1229_1993C_u4.down
private def ok1229_1997C_u4 : PLift (certOK3_u4 1229 [1997, 2332, 13285, 88192, 1158, 96, 2827440645] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1997_u4 : certOK3_u4 1229 [1997, 2332, 13285, 88192, 1158, 96, 2827440645] = true := ok1229_1997C_u4.down
private def ok1229_1999C_u4 : PLift (certOK3_u4 1229 [1999, 2331, 13271, 87928, 1158, 96, 2830269495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_1999_u4 : certOK3_u4 1229 [1999, 2331, 13271, 87928, 1158, 96, 2830269495] = true := ok1229_1999C_u4.down
private def ok1229_2003C_u4 : PLift (certOK3_u4 1229 [2003, 2329, 13245, 87403, 1158, 96, 2835927195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2003_u4 : certOK3_u4 1229 [2003, 2329, 13245, 87403, 1158, 96, 2835927195] = true := ok1229_2003C_u4.down
private def ok1229_2011C_u4 : PLift (certOK3_u4 1229 [2011, 2326, 13192, 86365, 1158, 96, 2847242595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2011_u4 : certOK3_u4 1229 [2011, 2326, 13192, 86365, 1158, 96, 2847242595] = true := ok1229_2011C_u4.down
private def ok1229_2017C_u4 : PLift (certOK3_u4 1229 [2017, 2323, 13153, 85597, 1158, 96, 2855729145] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2017_u4 : certOK3_u4 1229 [2017, 2323, 13153, 85597, 1158, 96, 2855729145] = true := ok1229_2017C_u4.down
private def ok1229_2027C_u4 : PLift (certOK3_u4 1229 [2027, 2319, 13088, 84338, 1158, 96, 2869873395] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2027_u4 : certOK3_u4 1229 [2027, 2319, 13088, 84338, 1158, 96, 2869873395] = true := ok1229_2027C_u4.down
private def ok1229_2029C_u4 : PLift (certOK3_u4 1229 [2029, 2318, 13075, 84089, 1158, 96, 2872702245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2029_u4 : certOK3_u4 1229 [2029, 2318, 13075, 84089, 1158, 96, 2872702245] = true := ok1229_2029C_u4.down
private def ok1229_2039C_u4 : PLift (certOK3_u4 1229 [2039, 2313, 13011, 82859, 1158, 96, 2886846495] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2039_u4 : certOK3_u4 1229 [2039, 2313, 13011, 82859, 1158, 96, 2886846495] = true := ok1229_2039C_u4.down
private def ok1229_2053C_u4 : PLift (certOK3_u4 1229 [2053, 2307, 12923, 81177, 1158, 96, 2906648445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2053_u4 : certOK3_u4 1229 [2053, 2307, 12923, 81177, 1158, 96, 2906648445] = true := ok1229_2053C_u4.down
private def ok1229_2063C_u4 : PLift (certOK3_u4 1229 [2063, 2303, 12860, 80004, 1158, 96, 2920792695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2063_u4 : certOK3_u4 1229 [2063, 2303, 12860, 80004, 1158, 96, 2920792695] = true := ok1229_2063C_u4.down
private def ok1229_2069C_u4 : PLift (certOK3_u4 1229 [2069, 2301, 12823, 79310, 1158, 96, 2929279245] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2069_u4 : certOK3_u4 1229 [2069, 2301, 12823, 79310, 1158, 96, 2929279245] = true := ok1229_2069C_u4.down
private def ok1229_2081C_u4 : PLift (certOK3_u4 1229 [2081, 2296, 12749, 77947, 1158, 96, 2946252345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2081_u4 : certOK3_u4 1229 [2081, 2296, 12749, 77947, 1158, 96, 2946252345] = true := ok1229_2081C_u4.down
private def ok1229_2083C_u4 : PLift (certOK3_u4 1229 [2083, 2295, 12737, 77723, 1158, 96, 2949081195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2083_u4 : certOK3_u4 1229 [2083, 2295, 12737, 77723, 1158, 96, 2949081195] = true := ok1229_2083C_u4.down
private def ok1229_2087C_u4 : PLift (certOK3_u4 1229 [2087, 2293, 12712, 77278, 1158, 96, 2954738895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2087_u4 : certOK3_u4 1229 [2087, 2293, 12712, 77278, 1158, 96, 2954738895] = true := ok1229_2087C_u4.down
private def ok1229_2089C_u4 : PLift (certOK3_u4 1229 [2089, 2293, 12700, 77056, 1158, 96, 2957567745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2089_u4 : certOK3_u4 1229 [2089, 2293, 12700, 77056, 1158, 96, 2957567745] = true := ok1229_2089C_u4.down
private def ok1229_2099C_u4 : PLift (certOK3_u4 1229 [2099, 2289, 12640, 75961, 1158, 96, 2971711995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2099_u4 : certOK3_u4 1229 [2099, 2289, 12640, 75961, 1158, 96, 2971711995] = true := ok1229_2099C_u4.down
private def ok1229_2111C_u4 : PLift (certOK3_u4 1229 [2111, 2284, 12568, 74674, 1158, 96, 2988685095] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2111_u4 : certOK3_u4 1229 [2111, 2284, 12568, 74674, 1158, 96, 2988685095] = true := ok1229_2111C_u4.down
private def ok1229_2113C_u4 : PLift (certOK3_u4 1229 [2113, 2283, 12556, 74463, 1158, 96, 2991513945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2113_u4 : certOK3_u4 1229 [2113, 2283, 12556, 74463, 1158, 96, 2991513945] = true := ok1229_2113C_u4.down
private def ok1229_2129C_u4 : PLift (certOK3_u4 1229 [2129, 2277, 12462, 72798, 1158, 96, 3014144745] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2129_u4 : certOK3_u4 1229 [2129, 2277, 12462, 72798, 1158, 96, 3014144745] = true := ok1229_2129C_u4.down
private def ok1229_2131C_u4 : PLift (certOK3_u4 1229 [2131, 2276, 12450, 72593, 1158, 96, 3016973595] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2131_u4 : certOK3_u4 1229 [2131, 2276, 12450, 72593, 1158, 96, 3016973595] = true := ok1229_2131C_u4.down
private def ok1229_2137C_u4 : PLift (certOK3_u4 1229 [2137, 2274, 12415, 71984, 1158, 96, 3025460145] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2137_u4 : certOK3_u4 1229 [2137, 2274, 12415, 71984, 1158, 96, 3025460145] = true := ok1229_2137C_u4.down
private def ok1229_2141C_u4 : PLift (certOK3_u4 1229 [2141, 2272, 12392, 71582, 1158, 96, 3031117845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2141_u4 : certOK3_u4 1229 [2141, 2272, 12392, 71582, 1158, 96, 3031117845] = true := ok1229_2141C_u4.down
private def ok1229_2143C_u4 : PLift (certOK3_u4 1229 [2143, 2272, 12380, 71382, 1158, 96, 3033946695] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2143_u4 : certOK3_u4 1229 [2143, 2272, 12380, 71382, 1158, 96, 3033946695] = true := ok1229_2143C_u4.down
private def ok1229_2153C_u4 : PLift (certOK3_u4 1229 [2153, 2268, 12323, 70393, 1158, 96, 3048090945] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2153_u4 : certOK3_u4 1229 [2153, 2268, 12323, 70393, 1158, 96, 3048090945] = true := ok1229_2153C_u4.down
private def ok1229_2161C_u4 : PLift (certOK3_u4 1229 [2161, 2265, 12277, 69615, 1158, 96, 3059406345] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2161_u4 : certOK3_u4 1229 [2161, 2265, 12277, 69615, 1158, 96, 3059406345] = true := ok1229_2161C_u4.down
private def ok1229_2179C_u4 : PLift (certOK3_u4 1229 [2179, 2258, 12176, 67905, 1158, 96, 3084865995] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2179_u4 : certOK3_u4 1229 [2179, 2258, 12176, 67905, 1158, 96, 3084865995] = true := ok1229_2179C_u4.down
private def ok1229_2203C_u4 : PLift (certOK3_u4 1229 [2203, 2250, 12043, 65712, 1158, 96, 3118812195] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2203_u4 : certOK3_u4 1229 [2203, 2250, 12043, 65712, 1158, 96, 3118812195] = true := ok1229_2203C_u4.down
private def ok1229_2207C_u4 : PLift (certOK3_u4 1229 [2207, 2249, 12021, 65356, 1158, 96, 3124469895] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2207_u4 : certOK3_u4 1229 [2207, 2249, 12021, 65356, 1158, 96, 3124469895] = true := ok1229_2207C_u4.down
private def ok1229_2213C_u4 : PLift (certOK3_u4 1229 [2213, 2247, 11989, 64826, 1158, 96, 3132956445] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2213_u4 : certOK3_u4 1229 [2213, 2247, 11989, 64826, 1158, 96, 3132956445] = true := ok1229_2213C_u4.down
private def ok1229_2221C_u4 : PLift (certOK3_u4 1229 [2221, 2244, 11946, 64129, 1158, 96, 3144271845] = true) := ⟨by decide +kernel⟩
private lemma ok1229_2221_u4 : certOK3_u4 1229 [2221, 2244, 11946, 64129, 1158, 96, 3144271845] = true := ok1229_2221C_u4.down

private def window1229C_u4 : PLift (windowOK4_u4 1229 1231 2237 [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221] = true) := ⟨by decide +kernel⟩

private lemma chain1229_u4 : Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] (1229 + 2) 4 (10^21) := by
  refine linkG4_u4 window1229C_u4.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3_u4 ok1229_1231_u4, boxG3_u4 ok1229_1237_u4, boxG3E_u4 ok1229_1249_u4 eq1229_1249_u4, boxG3_u4 ok1229_1259_u4, boxG3_u4 ok1229_1277_u4, boxG3_u4 ok1229_1279_u4, boxG3_u4 ok1229_1283_u4, boxG3_u4 ok1229_1289_u4, boxG3_u4 ok1229_1291_u4, boxG3_u4 ok1229_1297_u4, boxG3_u4 ok1229_1301_u4, boxG3_u4 ok1229_1303_u4, boxG3_u4 ok1229_1307_u4, boxG3_u4 ok1229_1319_u4, boxG3_u4 ok1229_1321_u4, boxG3_u4 ok1229_1327_u4, boxG3_u4 ok1229_1361_u4, boxG3_u4 ok1229_1367_u4, boxG3_u4 ok1229_1373_u4, boxG3_u4 ok1229_1381_u4, boxG3_u4 ok1229_1399_u4, boxG3_u4 ok1229_1409_u4, boxG3_u4 ok1229_1423_u4, boxG3_u4 ok1229_1427_u4, boxG3_u4 ok1229_1429_u4, boxG3_u4 ok1229_1433_u4, boxG3_u4 ok1229_1439_u4, boxG3_u4 ok1229_1447_u4, boxG3_u4 ok1229_1451_u4, boxG3_u4 ok1229_1453_u4, boxG3_u4 ok1229_1459_u4, boxG3_u4 ok1229_1471_u4, boxG3_u4 ok1229_1481_u4, boxG3_u4 ok1229_1483_u4, boxG3_u4 ok1229_1487_u4, boxG3_u4 ok1229_1489_u4, boxG3_u4 ok1229_1493_u4, boxG3_u4 ok1229_1499_u4, boxG3_u4 ok1229_1511_u4, boxG3_u4 ok1229_1523_u4, boxG3_u4 ok1229_1531_u4, boxG3_u4 ok1229_1543_u4, boxG3_u4 ok1229_1549_u4, boxG3_u4 ok1229_1553_u4, boxG3_u4 ok1229_1559_u4, boxG3_u4 ok1229_1567_u4, boxG3_u4 ok1229_1571_u4, boxG3_u4 ok1229_1579_u4, boxG3_u4 ok1229_1583_u4, boxG3_u4 ok1229_1597_u4, boxG3_u4 ok1229_1601_u4, boxG3_u4 ok1229_1607_u4, boxG3_u4 ok1229_1609_u4, boxG3_u4 ok1229_1613_u4, boxG3_u4 ok1229_1619_u4, boxG3_u4 ok1229_1621_u4, boxG3_u4 ok1229_1627_u4, boxG3_u4 ok1229_1637_u4, boxG3_u4 ok1229_1657_u4, boxG3_u4 ok1229_1663_u4, boxG3_u4 ok1229_1667_u4, boxG3_u4 ok1229_1669_u4, boxG3_u4 ok1229_1693_u4, boxG3_u4 ok1229_1697_u4, boxG3_u4 ok1229_1699_u4, boxG3_u4 ok1229_1709_u4, boxG3_u4 ok1229_1721_u4, boxG3_u4 ok1229_1723_u4, boxG3_u4 ok1229_1733_u4, boxG3_u4 ok1229_1741_u4, boxG3_u4 ok1229_1747_u4, boxG3_u4 ok1229_1753_u4, boxG3_u4 ok1229_1759_u4, boxG3_u4 ok1229_1777_u4, boxG3_u4 ok1229_1783_u4, boxG3_u4 ok1229_1787_u4, boxG3_u4 ok1229_1789_u4, boxG3_u4 ok1229_1801_u4, boxG3_u4 ok1229_1811_u4, boxG3_u4 ok1229_1823_u4, boxG3_u4 ok1229_1831_u4, boxG3_u4 ok1229_1847_u4, boxG3_u4 ok1229_1861_u4, boxG3_u4 ok1229_1867_u4, boxG3_u4 ok1229_1871_u4, boxG3_u4 ok1229_1873_u4, boxG3_u4 ok1229_1877_u4, boxG3_u4 ok1229_1879_u4, boxG3_u4 ok1229_1889_u4, boxG3_u4 ok1229_1901_u4, boxG3_u4 ok1229_1907_u4, boxG3_u4 ok1229_1913_u4, boxG3_u4 ok1229_1931_u4, boxG3_u4 ok1229_1933_u4, boxG3_u4 ok1229_1949_u4, boxG3_u4 ok1229_1951_u4, boxG3_u4 ok1229_1973_u4, boxG3_u4 ok1229_1979_u4, boxG3_u4 ok1229_1987_u4, boxG3_u4 ok1229_1993_u4, boxG3_u4 ok1229_1997_u4, boxG3_u4 ok1229_1999_u4, boxG3_u4 ok1229_2003_u4, boxG3_u4 ok1229_2011_u4, boxG3_u4 ok1229_2017_u4, boxG3_u4 ok1229_2027_u4, boxG3_u4 ok1229_2029_u4, boxG3_u4 ok1229_2039_u4, boxG3_u4 ok1229_2053_u4, boxG3_u4 ok1229_2063_u4, boxG3_u4 ok1229_2069_u4, boxG3_u4 ok1229_2081_u4, boxG3_u4 ok1229_2083_u4, boxG3_u4 ok1229_2087_u4, boxG3_u4 ok1229_2089_u4, boxG3_u4 ok1229_2099_u4, boxG3_u4 ok1229_2111_u4, boxG3_u4 ok1229_2113_u4, boxG3_u4 ok1229_2129_u4, boxG3_u4 ok1229_2131_u4, boxG3_u4 ok1229_2137_u4, boxG3_u4 ok1229_2141_u4, boxG3_u4 ok1229_2143_u4, boxG3_u4 ok1229_2153_u4, boxG3_u4 ok1229_2161_u4, boxG3_u4 ok1229_2179_u4, boxG3_u4 ok1229_2203_u4, boxG3_u4 ok1229_2207_u4, boxG3_u4 ok1229_2213_u4, boxG3_u4 ok1229_2221_u4]


private def band_okC_u4 : PLift (bandOK_u4 1229 1231 [1229] = true) := ⟨by decide +kernel⟩

private lemma chains_u4 : ∀ q ∈ [1229], Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exacts [chain1229_u4]

end Erdos470Band1229

private theorem h_3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := Erdos470Band1229.bandG5_u4 Erdos470Band1229.band_okC_u4.down Erdos470Band1229.chains_u4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.main h_1 h_3
