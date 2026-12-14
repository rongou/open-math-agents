import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1187 1193 5 (10 ^ 21)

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
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1193 1201 5 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hband1 hband2 xs ys hu hm hp n hlt hw hproper
  cases ys with
  | nil => have hlen := hm.2.2; simp at hlen
  | cons y ys =>
    rcases hm with ⟨hs, ht, hlen⟩
    by_cases h1 : y.1 < 1193
    · exact hband1 xs (y :: ys) (Or.inr (by simpa using h1))
        ⟨hs, ht, hlen⟩ hp hlt hw hproper
    ·
      exact hband2 xs (y :: ys) hu ⟨hs, ⟨Nat.le_of_not_gt h1, ht.2⟩, hlen⟩ hp hlt hw hproper

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1:
-- hypothesis H1 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1187, 1193).
-- Thanks: the pure-ℕ sigmaPE_u2 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s. Here it is extended to boxes with three free tail primes and a congruence filter.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1187 ≤ A < 1193 and A < B < p2 < p3 < p4 primes.
For each prime A in the band, if B is at least a cutoff Q(A) the abundancy bound fails. Otherwise
the box (A, B) closes it: n < 10^21 forces e = a = 1, abundance caps p2, size caps p3 and p4, and
interval lists of proper divisors of 1155·A·B, lifted three times, cover σ(n) - 2n, so n is
pseudoperfect, not weird. Small values of σ(n) - 2n that are 0 mod 9, or not divisible by a prime
q in {5, 7, 11} dividing σ(A)σ(B), cannot occur (q divides both σ(n) and n). Other small values
not covered directly are listed as exceptions and each is covered by adding the prime p2 (or p3)
to a subset. All box data is checked by kernel computation; the divisor lists are generated and
validated inside it.
-/

namespace Erdos470Band1187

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

private def ok1187_1193C_u2 : PLift (certOK3_u2 1187 [1193, 3262, 22620, 427430, 3538, 295, 1632574383] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1193_u2 : certOK3_u2 1187 [1193, 3262, 22620, 427430, 3538, 295, 1632574383] = true := ok1187_1193C_u2.down
private def ok1187_1201C_u2 : PLift (certOK3_u2 1187 [1201, 3242, 22469, 418960, 3546, 295, 1643503719] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1201_u2 : certOK3_u2 1187 [1201, 3242, 22469, 418960, 3546, 295, 1643503719] = true := ok1187_1201C_u2.down
private def ok1187_1213C_u2 : PLift (certOK3_u2 1187 [1213, 3214, 22247, 406668, 3558, 296, 1659897723] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1213_u2 : certOK3_u2 1187 [1213, 3214, 22247, 406668, 3558, 296, 1659897723] = true := ok1187_1213C_u2.down
private def ok1187_1217C_u2 : PLift (certOK3_u2 1187 [1217, 3204, 22174, 402678, 3559, 297, 1665362391] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1217_u2 : certOK3_u2 1187 [1217, 3204, 22174, 402678, 3559, 297, 1665362391] = true := ok1187_1217C_u2.down
private def ok1187_1223C_u2 : PLift (certOK3_u2 1187 [1223, 3191, 22065, 396790, 3564, 297, 1673559393] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1223_u2 : certOK3_u2 1187 [1223, 3191, 22065, 396790, 3564, 297, 1673559393] = true := ok1187_1223C_u2.down
private def ok1187_1229C_u2 : PLift (certOK3_u2 1187 [1229, 3177, 21958, 391016, 3564, 297, 1681756395] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1229_u2 : certOK3_u2 1187 [1229, 3177, 21958, 391016, 3564, 297, 1681756395] = true := ok1187_1229C_u2.down
private def ok1187_1231C_u2 : PLift (certOK3_u2 1187 [1231, 3173, 21922, 389117, 1158, 96, 1684488729] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1231_u2 : certOK3_u2 1187 [1231, 3173, 21922, 389117, 1158, 96, 1684488729] = true := ok1187_1231C_u2.down
private def ok1187_1237C_u2 : PLift (certOK3_u2 1187 [1237, 3159, 21816, 383491, 1158, 96, 1692685731] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1237_u2 : certOK3_u2 1187 [1237, 3159, 21816, 383491, 1158, 96, 1692685731] = true := ok1187_1237C_u2.down
private def ok1187_1249C_u2 : PLift (certOK3_u2 1187 [1249, 3134, 21606, 372561, 1158, 96, 1709079735] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1249_u2 : certOK3_u2 1187 [1249, 3134, 21606, 372561, 1158, 96, 1709079735] = true := ok1187_1249C_u2.down
private def ok1187_1259C_u2 : PLift (certOK3_u2 1187 [1259, 3113, 21435, 363767, 1158, 96, 1722741405] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1259_u2 : certOK3_u2 1187 [1259, 3113, 21435, 363767, 1158, 96, 1722741405] = true := ok1187_1259C_u2.down
private def ok1187_1277C_u2 : PLift (certOK3_u2 1187 [1277, 3077, 21133, 348624, 1158, 96, 1747332411] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1277_u2 : certOK3_u2 1187 [1277, 3077, 21133, 348624, 1158, 96, 1747332411] = true := ok1187_1277C_u2.down
private def ok1187_1279C_u2 : PLift (certOK3_u2 1187 [1279, 3073, 21100, 346994, 1158, 96, 1750064745] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1279_u2 : certOK3_u2 1187 [1279, 3073, 21100, 346994, 1158, 96, 1750064745] = true := ok1187_1279C_u2.down
private def ok1187_1283C_u2 : PLift (certOK3_u2 1187 [1283, 3066, 21034, 343763, 1158, 96, 1755529413] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1283_u2 : certOK3_u2 1187 [1283, 3066, 21034, 343763, 1158, 96, 1755529413] = true := ok1187_1283C_u2.down
private def ok1187_1289C_u2 : PLift (certOK3_u2 1187 [1289, 3054, 20937, 338993, 1158, 96, 1763726415] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1289_u2 : certOK3_u2 1187 [1289, 3054, 20937, 338993, 1158, 96, 1763726415] = true := ok1187_1289C_u2.down
private def ok1187_1291C_u2 : PLift (certOK3_u2 1187 [1291, 3051, 20904, 337422, 1158, 96, 1766458749] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1291_u2 : certOK3_u2 1187 [1291, 3051, 20904, 337422, 1158, 96, 1766458749] = true := ok1187_1291C_u2.down
private def ok1187_1297C_u2 : PLift (certOK3_u2 1187 [1297, 3040, 20807, 332768, 1158, 96, 1774655751] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1297_u2 : certOK3_u2 1187 [1297, 3040, 20807, 332768, 1158, 96, 1774655751] = true := ok1187_1297C_u2.down
private def ok1187_1301C_u2 : PLift (certOK3_u2 1187 [1301, 3032, 20744, 329713, 1158, 96, 1780120419] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1301_u2 : certOK3_u2 1187 [1301, 3032, 20744, 329713, 1158, 96, 1780120419] = true := ok1187_1301C_u2.down
private def ok1187_1303C_u2 : PLift (certOK3_u2 1187 [1303, 3029, 20712, 328199, 1158, 96, 1782852753] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1303_u2 : certOK3_u2 1187 [1303, 3029, 20712, 328199, 1158, 96, 1782852753] = true := ok1187_1303C_u2.down
private def ok1187_1307C_u2 : PLift (certOK3_u2 1187 [1307, 3021, 20648, 325200, 1158, 96, 1788317421] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1307_u2 : certOK3_u2 1187 [1307, 3021, 20648, 325200, 1158, 96, 1788317421] = true := ok1187_1307C_u2.down
private def ok1187_1319C_u2 : PLift (certOK3_u2 1187 [1319, 3000, 20461, 316418, 1158, 96, 1804711425] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1319_u2 : certOK3_u2 1187 [1319, 3000, 20461, 316418, 1158, 96, 1804711425] = true := ok1187_1319C_u2.down
private def ok1187_1321C_u2 : PLift (certOK3_u2 1187 [1321, 2997, 20430, 314985, 1158, 96, 1807443759] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1321_u2 : certOK3_u2 1187 [1321, 2997, 20430, 314985, 1158, 96, 1807443759] = true := ok1187_1321C_u2.down
private def ok1187_1327C_u2 : PLift (certOK3_u2 1187 [1327, 2987, 20337, 310738, 1158, 96, 1815640761] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1327_u2 : certOK3_u2 1187 [1327, 2987, 20337, 310738, 1158, 96, 1815640761] = true := ok1187_1327C_u2.down
private def ok1187_1361C_u2 : PLift (certOK3_u2 1187 [1361, 2932, 19830, 288059, 1158, 96, 1862090439] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1361_u2 : certOK3_u2 1187 [1361, 2932, 19830, 288059, 1158, 96, 1862090439] = true := ok1187_1361C_u2.down
private def ok1187_1367C_u2 : PLift (certOK3_u2 1187 [1367, 2922, 19743, 284288, 1158, 96, 1870287441] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1367_u2 : certOK3_u2 1187 [1367, 2922, 19743, 284288, 1158, 96, 1870287441] = true := ok1187_1367C_u2.down
private def ok1187_1373C_u2 : PLift (certOK3_u2 1187 [1373, 2913, 19657, 280583, 1158, 96, 1878484443] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1373_u2 : certOK3_u2 1187 [1373, 2913, 19657, 280583, 1158, 96, 1878484443] = true := ok1187_1373C_u2.down
private def ok1187_1381C_u2 : PLift (certOK3_u2 1187 [1381, 2902, 19543, 275742, 1158, 96, 1889413779] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1381_u2 : certOK3_u2 1187 [1381, 2902, 19543, 275742, 1158, 96, 1889413779] = true := ok1187_1381C_u2.down
private def ok1187_1399C_u2 : PLift (certOK3_u2 1187 [1399, 2876, 19292, 265250, 1158, 96, 1914004785] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1399_u2 : certOK3_u2 1187 [1399, 2876, 19292, 265250, 1158, 96, 1914004785] = true := ok1187_1399C_u2.down
private def ok1187_1409C_u2 : PLift (certOK3_u2 1187 [1409, 2862, 19155, 259650, 1158, 96, 1927666455] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1409_u2 : certOK3_u2 1187 [1409, 2862, 19155, 259650, 1158, 96, 1927666455] = true := ok1187_1409C_u2.down
private def ok1187_1423C_u2 : PLift (certOK3_u2 1187 [1423, 2843, 18966, 252072, 1158, 96, 1946792793] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1423_u2 : certOK3_u2 1187 [1423, 2843, 18966, 252072, 1158, 96, 1946792793] = true := ok1187_1423C_u2.down
private def ok1187_1427C_u2 : PLift (certOK3_u2 1187 [1427, 2837, 18913, 249961, 1158, 96, 1952257461] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1427_u2 : certOK3_u2 1187 [1427, 2837, 18913, 249961, 1158, 96, 1952257461] = true := ok1187_1427C_u2.down
private def ok1187_1429C_u2 : PLift (certOK3_u2 1187 [1429, 2835, 18887, 248914, 1158, 96, 1954989795] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1429_u2 : certOK3_u2 1187 [1429, 2835, 18887, 248914, 1158, 96, 1954989795] = true := ok1187_1429C_u2.down
private def ok1187_1433C_u2 : PLift (certOK3_u2 1187 [1433, 2829, 18834, 246839, 1158, 96, 1960454463] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1433_u2 : certOK3_u2 1187 [1433, 2829, 18834, 246839, 1158, 96, 1960454463] = true := ok1187_1433C_u2.down
private def ok1187_1439C_u2 : PLift (certOK3_u2 1187 [1439, 2822, 18756, 243768, 1158, 96, 1968651465] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1439_u2 : certOK3_u2 1187 [1439, 2822, 18756, 243768, 1158, 96, 1968651465] = true := ok1187_1439C_u2.down
private def ok1187_1447C_u2 : PLift (certOK3_u2 1187 [1447, 2812, 18652, 239753, 1158, 96, 1979580801] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1447_u2 : certOK3_u2 1187 [1447, 2812, 18652, 239753, 1158, 96, 1979580801] = true := ok1187_1447C_u2.down
private def ok1187_1451C_u2 : PLift (certOK3_u2 1187 [1451, 2807, 18601, 237778, 1158, 96, 1985045469] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1451_u2 : certOK3_u2 1187 [1451, 2807, 18601, 237778, 1158, 96, 1985045469] = true := ok1187_1451C_u2.down
private def ok1187_1453C_u2 : PLift (certOK3_u2 1187 [1453, 2804, 18575, 236799, 1158, 96, 1987777803] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1453_u2 : certOK3_u2 1187 [1453, 2804, 18575, 236799, 1158, 96, 1987777803] = true := ok1187_1453C_u2.down
private def ok1187_1459C_u2 : PLift (certOK3_u2 1187 [1459, 2797, 18499, 233894, 1158, 96, 1995974805] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1459_u2 : certOK3_u2 1187 [1459, 2797, 18499, 233894, 1158, 96, 1995974805] = true := ok1187_1459C_u2.down
private def ok1187_1471C_u2 : PLift (certOK3_u2 1187 [1471, 2782, 18348, 228224, 1158, 96, 2012368809] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1471_u2 : certOK3_u2 1187 [1471, 2782, 18348, 228224, 1158, 96, 2012368809] = true := ok1187_1471C_u2.down
private def ok1187_1481C_u2 : PLift (certOK3_u2 1187 [1481, 2770, 18224, 223638, 1158, 96, 2026030479] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1481_u2 : certOK3_u2 1187 [1481, 2770, 18224, 223638, 1158, 96, 2026030479] = true := ok1187_1481C_u2.down
private def ok1187_1483C_u2 : PLift (certOK3_u2 1187 [1483, 2768, 18200, 222736, 1158, 96, 2028762813] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1483_u2 : certOK3_u2 1187 [1483, 2768, 18200, 222736, 1158, 96, 2028762813] = true := ok1187_1483C_u2.down
private def ok1187_1487C_u2 : PLift (certOK3_u2 1187 [1487, 2763, 18151, 220945, 1158, 96, 2034227481] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1487_u2 : certOK3_u2 1187 [1487, 2763, 18151, 220945, 1158, 96, 2034227481] = true := ok1187_1487C_u2.down
private def ok1187_1489C_u2 : PLift (certOK3_u2 1187 [1489, 2761, 18126, 220057, 1158, 96, 2036959815] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1489_u2 : certOK3_u2 1187 [1489, 2761, 18126, 220057, 1158, 96, 2036959815] = true := ok1187_1489C_u2.down
private def ok1187_1493C_u2 : PLift (certOK3_u2 1187 [1493, 2756, 18078, 218296, 1158, 96, 2042424483] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1493_u2 : certOK3_u2 1187 [1493, 2756, 18078, 218296, 1158, 96, 2042424483] = true := ok1187_1493C_u2.down
private def ok1187_1499C_u2 : PLift (certOK3_u2 1187 [1499, 2750, 18005, 215689, 1158, 96, 2050621485] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1499_u2 : certOK3_u2 1187 [1499, 2750, 18005, 215689, 1158, 96, 2050621485] = true := ok1187_1499C_u2.down
private def ok1187_1511C_u2 : PLift (certOK3_u2 1187 [1511, 2736, 17863, 210597, 1158, 96, 2067015489] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1511_u2 : certOK3_u2 1187 [1511, 2736, 17863, 210597, 1158, 96, 2067015489] = true := ok1187_1511C_u2.down
private def ok1187_1523C_u2 : PLift (certOK3_u2 1187 [1523, 2723, 17722, 205665, 1158, 96, 2083409493] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1523_u2 : certOK3_u2 1187 [1523, 2723, 17722, 205665, 1158, 96, 2083409493] = true := ok1187_1523C_u2.down
private def ok1187_1531C_u2 : PLift (certOK3_u2 1187 [1531, 2715, 17629, 202462, 1158, 96, 2094338829] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1531_u2 : certOK3_u2 1187 [1531, 2715, 17629, 202462, 1158, 96, 2094338829] = true := ok1187_1531C_u2.down
private def ok1187_1543C_u2 : PLift (certOK3_u2 1187 [1543, 2703, 17492, 197781, 1158, 96, 2110732833] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1543_u2 : certOK3_u2 1187 [1543, 2703, 17492, 197781, 1158, 96, 2110732833] = true := ok1187_1543C_u2.down
private def ok1187_1549C_u2 : PLift (certOK3_u2 1187 [1549, 2696, 17425, 195494, 1158, 96, 2118929835] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1549_u2 : certOK3_u2 1187 [1549, 2696, 17425, 195494, 1158, 96, 2118929835] = true := ok1187_1549C_u2.down
private def ok1187_1553C_u2 : PLift (certOK3_u2 1187 [1553, 2692, 17380, 193989, 1158, 96, 2124394503] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1553_u2 : certOK3_u2 1187 [1553, 2692, 17380, 193989, 1158, 96, 2124394503] = true := ok1187_1553C_u2.down
private def ok1187_1559C_u2 : PLift (certOK3_u2 1187 [1559, 2686, 17313, 191761, 1158, 96, 2132591505] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1559_u2 : certOK3_u2 1187 [1559, 2686, 17313, 191761, 1158, 96, 2132591505] = true := ok1187_1559C_u2.down
private def ok1187_1567C_u2 : PLift (certOK3_u2 1187 [1567, 2679, 17225, 188843, 1158, 96, 2143520841] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1567_u2 : certOK3_u2 1187 [1567, 2679, 17225, 188843, 1158, 96, 2143520841] = true := ok1187_1567C_u2.down
private def ok1187_1571C_u2 : PLift (certOK3_u2 1187 [1571, 2675, 17181, 187406, 1158, 96, 2148985509] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1571_u2 : certOK3_u2 1187 [1571, 2675, 17181, 187406, 1158, 96, 2148985509] = true := ok1187_1571C_u2.down
private def ok1187_1579C_u2 : PLift (certOK3_u2 1187 [1579, 2667, 17094, 184575, 1158, 96, 2159914845] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1579_u2 : certOK3_u2 1187 [1579, 2667, 17094, 184575, 1158, 96, 2159914845] = true := ok1187_1579C_u2.down
private def ok1187_1583C_u2 : PLift (certOK3_u2 1187 [1583, 2663, 17051, 183181, 1158, 96, 2165379513] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1583_u2 : certOK3_u2 1187 [1583, 2663, 17051, 183181, 1158, 96, 2165379513] = true := ok1187_1583C_u2.down
private def ok1187_1597C_u2 : PLift (certOK3_u2 1187 [1597, 2650, 16901, 178412, 1158, 96, 2184505851] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1597_u2 : certOK3_u2 1187 [1597, 2650, 16901, 178412, 1158, 96, 2184505851] = true := ok1187_1597C_u2.down
private def ok1187_1601C_u2 : PLift (certOK3_u2 1187 [1601, 2646, 16859, 177080, 1158, 96, 2189970519] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1601_u2 : certOK3_u2 1187 [1601, 2646, 16859, 177080, 1158, 96, 2189970519] = true := ok1187_1601C_u2.down
private def ok1187_1607C_u2 : PLift (certOK3_u2 1187 [1607, 2641, 16796, 175106, 1158, 96, 2198167521] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1607_u2 : certOK3_u2 1187 [1607, 2641, 16796, 175106, 1158, 96, 2198167521] = true := ok1187_1607C_u2.down
private def ok1187_1609C_u2 : PLift (certOK3_u2 1187 [1609, 2639, 16775, 174455, 1158, 96, 2200899855] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1609_u2 : certOK3_u2 1187 [1609, 2639, 16775, 174455, 1158, 96, 2200899855] = true := ok1187_1609C_u2.down
private def ok1187_1613C_u2 : PLift (certOK3_u2 1187 [1613, 2636, 16734, 173162, 1158, 96, 2206364523] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1613_u2 : certOK3_u2 1187 [1613, 2636, 16734, 173162, 1158, 96, 2206364523] = true := ok1187_1613C_u2.down
private def ok1187_1619C_u2 : PLift (certOK3_u2 1187 [1619, 2630, 16672, 171246, 1158, 96, 2214561525] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1619_u2 : certOK3_u2 1187 [1619, 2630, 16672, 171246, 1158, 96, 2214561525] = true := ok1187_1619C_u2.down
private def ok1187_1621C_u2 : PLift (certOK3_u2 1187 [1621, 2629, 16651, 170614, 1158, 96, 2217293859] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1621_u2 : certOK3_u2 1187 [1621, 2629, 16651, 170614, 1158, 96, 2217293859] = true := ok1187_1621C_u2.down
private def ok1187_1627C_u2 : PLift (certOK3_u2 1187 [1627, 2623, 16590, 168735, 1158, 96, 2225490861] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1627_u2 : certOK3_u2 1187 [1627, 2623, 16590, 168735, 1158, 96, 2225490861] = true := ok1187_1627C_u2.down
private def ok1187_1637C_u2 : PLift (certOK3_u2 1187 [1637, 2615, 16489, 165666, 1158, 96, 2239152531] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1637_u2 : certOK3_u2 1187 [1637, 2615, 16489, 165666, 1158, 96, 2239152531] = true := ok1187_1637C_u2.down
private def ok1187_1657C_u2 : PLift (certOK3_u2 1187 [1657, 2598, 16290, 159746, 1158, 96, 2266475871] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1657_u2 : certOK3_u2 1187 [1657, 2598, 16290, 159746, 1158, 96, 2266475871] = true := ok1187_1657C_u2.down
private def ok1187_1663C_u2 : PLift (certOK3_u2 1187 [1663, 2593, 16231, 158025, 1158, 96, 2274672873] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1663_u2 : certOK3_u2 1187 [1663, 2593, 16231, 158025, 1158, 96, 2274672873] = true := ok1187_1663C_u2.down
private def ok1187_1667C_u2 : PLift (certOK3_u2 1187 [1667, 2590, 16192, 156892, 1158, 96, 2280137541] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1667_u2 : certOK3_u2 1187 [1667, 2590, 16192, 156892, 1158, 96, 2280137541] = true := ok1187_1667C_u2.down
private def ok1187_1669C_u2 : PLift (certOK3_u2 1187 [1669, 2588, 16173, 156329, 1158, 96, 2282869875] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1669_u2 : certOK3_u2 1187 [1669, 2588, 16173, 156329, 1158, 96, 2282869875] = true := ok1187_1669C_u2.down
private def ok1187_1693C_u2 : PLift (certOK3_u2 1187 [1693, 2569, 15944, 149782, 1158, 96, 2315657883] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1693_u2 : certOK3_u2 1187 [1693, 2569, 15944, 149782, 1158, 96, 2315657883] = true := ok1187_1693C_u2.down
private def ok1187_1697C_u2 : PLift (certOK3_u2 1187 [1697, 2566, 15906, 148727, 1158, 96, 2321122551] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1697_u2 : certOK3_u2 1187 [1697, 2566, 15906, 148727, 1158, 96, 2321122551] = true := ok1187_1697C_u2.down
private def ok1187_1699C_u2 : PLift (certOK3_u2 1187 [1699, 2565, 15887, 148203, 1158, 96, 2323854885] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1699_u2 : certOK3_u2 1187 [1699, 2565, 15887, 148203, 1158, 96, 2323854885] = true := ok1187_1699C_u2.down
private def ok1187_1709C_u2 : PLift (certOK3_u2 1187 [1709, 2557, 15794, 145619, 1158, 96, 2337516555] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1709_u2 : certOK3_u2 1187 [1709, 2557, 15794, 145619, 1158, 96, 2337516555] = true := ok1187_1709C_u2.down
private def ok1187_1721C_u2 : PLift (certOK3_u2 1187 [1721, 2548, 15684, 142598, 1158, 96, 2353910559] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1721_u2 : certOK3_u2 1187 [1721, 2548, 15684, 142598, 1158, 96, 2353910559] = true := ok1187_1721C_u2.down
private def ok1187_1723C_u2 : PLift (certOK3_u2 1187 [1723, 2547, 15666, 142103, 1158, 96, 2356642893] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1723_u2 : certOK3_u2 1187 [1723, 2547, 15666, 142103, 1158, 96, 2356642893] = true := ok1187_1723C_u2.down
private def ok1187_1733C_u2 : PLift (certOK3_u2 1187 [1733, 2540, 15576, 139660, 1158, 96, 2370304563] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1733_u2 : certOK3_u2 1187 [1733, 2540, 15576, 139660, 1158, 96, 2370304563] = true := ok1187_1733C_u2.down
private def ok1187_1741C_u2 : PLift (certOK3_u2 1187 [1741, 2534, 15504, 137745, 1158, 96, 2381233899] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1741_u2 : certOK3_u2 1187 [1741, 2534, 15504, 137745, 1158, 96, 2381233899] = true := ok1187_1741C_u2.down
private def ok1187_1747C_u2 : PLift (certOK3_u2 1187 [1747, 2530, 15451, 136333, 1158, 96, 2389430901] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1747_u2 : certOK3_u2 1187 [1747, 2530, 15451, 136333, 1158, 96, 2389430901] = true := ok1187_1747C_u2.down
private def ok1187_1753C_u2 : PLift (certOK3_u2 1187 [1753, 2526, 15398, 134939, 1158, 96, 2397627903] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1753_u2 : certOK3_u2 1187 [1753, 2526, 15398, 134939, 1158, 96, 2397627903] = true := ok1187_1753C_u2.down
private def ok1187_1759C_u2 : PLift (certOK3_u2 1187 [1759, 2521, 15346, 133565, 1158, 96, 2405824905] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1759_u2 : certOK3_u2 1187 [1759, 2521, 15346, 133565, 1158, 96, 2405824905] = true := ok1187_1759C_u2.down
private def ok1187_1777C_u2 : PLift (certOK3_u2 1187 [1777, 2509, 15190, 129551, 1158, 96, 2430415911] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1777_u2 : certOK3_u2 1187 [1777, 2509, 15190, 129551, 1158, 96, 2430415911] = true := ok1187_1777C_u2.down
private def ok1187_1783C_u2 : PLift (certOK3_u2 1187 [1783, 2505, 15139, 128249, 1158, 96, 2438612913] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1783_u2 : certOK3_u2 1187 [1783, 2505, 15139, 128249, 1158, 96, 2438612913] = true := ok1187_1783C_u2.down
private def ok1187_1787C_u2 : PLift (certOK3_u2 1187 [1787, 2503, 15105, 127391, 1158, 96, 2444077581] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1787_u2 : certOK3_u2 1187 [1787, 2503, 15105, 127391, 1158, 96, 2444077581] = true := ok1187_1787C_u2.down
private def ok1187_1789C_u2 : PLift (certOK3_u2 1187 [1789, 2501, 15088, 126965, 1158, 96, 2446809915] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1789_u2 : certOK3_u2 1187 [1789, 2501, 15088, 126965, 1158, 96, 2446809915] = true := ok1187_1789C_u2.down
private def ok1187_1801C_u2 : PLift (certOK3_u2 1187 [1801, 2494, 14988, 124446, 1158, 96, 2463203919] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1801_u2 : certOK3_u2 1187 [1801, 2494, 14988, 124446, 1158, 96, 2463203919] = true := ok1187_1801C_u2.down
private def ok1187_1811C_u2 : PLift (certOK3_u2 1187 [1811, 2487, 14905, 122399, 1158, 96, 2476865589] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1811_u2 : certOK3_u2 1187 [1811, 2487, 14905, 122399, 1158, 96, 2476865589] = true := ok1187_1811C_u2.down
private def ok1187_1823C_u2 : PLift (certOK3_u2 1187 [1823, 2480, 14807, 120000, 1158, 96, 2493259593] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1823_u2 : certOK3_u2 1187 [1823, 2480, 14807, 120000, 1158, 96, 2493259593] = true := ok1187_1823C_u2.down
private def ok1187_1831C_u2 : PLift (certOK3_u2 1187 [1831, 2475, 14743, 118436, 1158, 96, 2504188929] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1831_u2 : certOK3_u2 1187 [1831, 2475, 14743, 118436, 1158, 96, 2504188929] = true := ok1187_1831C_u2.down
private def ok1187_1847C_u2 : PLift (certOK3_u2 1187 [1847, 2465, 14615, 115388, 1158, 96, 2526047601] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1847_u2 : certOK3_u2 1187 [1847, 2465, 14615, 115388, 1158, 96, 2526047601] = true := ok1187_1847C_u2.down
private def ok1187_1861C_u2 : PLift (certOK3_u2 1187 [1861, 2457, 14505, 112806, 1158, 96, 2545173939] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1861_u2 : certOK3_u2 1187 [1861, 2457, 14505, 112806, 1158, 96, 2545173939] = true := ok1187_1861C_u2.down
private def ok1187_1867C_u2 : PLift (certOK3_u2 1187 [1867, 2454, 14458, 111723, 1158, 96, 2553370941] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1867_u2 : certOK3_u2 1187 [1867, 2454, 14458, 111723, 1158, 96, 2553370941] = true := ok1187_1867C_u2.down
private def ok1187_1871C_u2 : PLift (certOK3_u2 1187 [1871, 2451, 14428, 111009, 1158, 96, 2558835609] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1871_u2 : certOK3_u2 1187 [1871, 2451, 14428, 111009, 1158, 96, 2558835609] = true := ok1187_1871C_u2.down
private def ok1187_1873C_u2 : PLift (certOK3_u2 1187 [1873, 2450, 14412, 110654, 1158, 96, 2561567943] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1873_u2 : certOK3_u2 1187 [1873, 2450, 14412, 110654, 1158, 96, 2561567943] = true := ok1187_1873C_u2.down
private def ok1187_1877C_u2 : PLift (certOK3_u2 1187 [1877, 2448, 14381, 109949, 1158, 96, 2567032611] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1877_u2 : certOK3_u2 1187 [1877, 2448, 14381, 109949, 1158, 96, 2567032611] = true := ok1187_1877C_u2.down
private def ok1187_1879C_u2 : PLift (certOK3_u2 1187 [1879, 2447, 14366, 109598, 1158, 96, 2569764945] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1879_u2 : certOK3_u2 1187 [1879, 2447, 14366, 109598, 1158, 96, 2569764945] = true := ok1187_1879C_u2.down
private def ok1187_1889C_u2 : PLift (certOK3_u2 1187 [1889, 2441, 14290, 107869, 1158, 96, 2583426615] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1889_u2 : certOK3_u2 1187 [1889, 2441, 14290, 107869, 1158, 96, 2583426615] = true := ok1187_1889C_u2.down
private def ok1187_1901C_u2 : PLift (certOK3_u2 1187 [1901, 2434, 14200, 105841, 1158, 96, 2599820619] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1901_u2 : certOK3_u2 1187 [1901, 2434, 14200, 105841, 1158, 96, 2599820619] = true := ok1187_1901C_u2.down
private def ok1187_1907C_u2 : PLift (certOK3_u2 1187 [1907, 2431, 14155, 104846, 1158, 96, 2608017621] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1907_u2 : certOK3_u2 1187 [1907, 2431, 14155, 104846, 1158, 96, 2608017621] = true := ok1187_1907C_u2.down
private def ok1187_1913C_u2 : PLift (certOK3_u2 1187 [1913, 2428, 14111, 103864, 1158, 96, 2616214623] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1913_u2 : certOK3_u2 1187 [1913, 2428, 14111, 103864, 1158, 96, 2616214623] = true := ok1187_1913C_u2.down
private def ok1187_1931C_u2 : PLift (certOK3_u2 1187 [1931, 2418, 13980, 100989, 1158, 96, 2640805629] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1931_u2 : certOK3_u2 1187 [1931, 2418, 13980, 100989, 1158, 96, 2640805629] = true := ok1187_1931C_u2.down
private def ok1187_1933C_u2 : PLift (certOK3_u2 1187 [1933, 2417, 13965, 100676, 1158, 96, 2643537963] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1933_u2 : certOK3_u2 1187 [1933, 2417, 13965, 100676, 1158, 96, 2643537963] = true := ok1187_1933C_u2.down
private def ok1187_1949C_u2 : PLift (certOK3_u2 1187 [1949, 2409, 13850, 98220, 1158, 96, 2665396635] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1949_u2 : certOK3_u2 1187 [1949, 2409, 13850, 98220, 1158, 96, 2665396635] = true := ok1187_1949C_u2.down
private def ok1187_1951C_u2 : PLift (certOK3_u2 1187 [1951, 2408, 13836, 97918, 1158, 96, 2668128969] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1951_u2 : certOK3_u2 1187 [1951, 2408, 13836, 97918, 1158, 96, 2668128969] = true := ok1187_1951C_u2.down
private def ok1187_1973C_u2 : PLift (certOK3_u2 1187 [1973, 2397, 13682, 94682, 1158, 96, 2698184643] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1973_u2 : certOK3_u2 1187 [1973, 2397, 13682, 94682, 1158, 96, 2698184643] = true := ok1187_1973C_u2.down
private def ok1187_1979C_u2 : PLift (certOK3_u2 1187 [1979, 2394, 13641, 93825, 1158, 96, 2706381645] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1979_u2 : certOK3_u2 1187 [1979, 2394, 13641, 93825, 1158, 96, 2706381645] = true := ok1187_1979C_u2.down
private def ok1187_1987C_u2 : PLift (certOK3_u2 1187 [1987, 2390, 13586, 92697, 1158, 96, 2717310981] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1987_u2 : certOK3_u2 1187 [1987, 2390, 13586, 92697, 1158, 96, 2717310981] = true := ok1187_1987C_u2.down
private def ok1187_1993C_u2 : PLift (certOK3_u2 1187 [1993, 2387, 13545, 91863, 1158, 96, 2725507983] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1993_u2 : certOK3_u2 1187 [1993, 2387, 13545, 91863, 1158, 96, 2725507983] = true := ok1187_1993C_u2.down
private def ok1187_1997C_u2 : PLift (certOK3_u2 1187 [1997, 2385, 13518, 91313, 1158, 96, 2730972651] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1997_u2 : certOK3_u2 1187 [1997, 2385, 13518, 91313, 1158, 96, 2730972651] = true := ok1187_1997C_u2.down
private def ok1187_1999C_u2 : PLift (certOK3_u2 1187 [1999, 2385, 13504, 91039, 1158, 96, 2733704985] = true) := ⟨by decide +kernel⟩
private lemma ok1187_1999_u2 : certOK3_u2 1187 [1999, 2385, 13504, 91039, 1158, 96, 2733704985] = true := ok1187_1999C_u2.down
private def ok1187_2003C_u2 : PLift (certOK3_u2 1187 [2003, 2383, 13477, 90496, 1158, 96, 2739169653] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2003_u2 : certOK3_u2 1187 [2003, 2383, 13477, 90496, 1158, 96, 2739169653] = true := ok1187_2003C_u2.down
private def ok1187_2011C_u2 : PLift (certOK3_u2 1187 [2011, 2379, 13424, 89421, 1158, 96, 2750098989] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2011_u2 : certOK3_u2 1187 [2011, 2379, 13424, 89421, 1158, 96, 2750098989] = true := ok1187_2011C_u2.down
private def ok1187_2017C_u2 : PLift (certOK3_u2 1187 [2017, 2376, 13384, 88626, 1158, 96, 2758295991] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2017_u2 : certOK3_u2 1187 [2017, 2376, 13384, 88626, 1158, 96, 2758295991] = true := ok1187_2017C_u2.down
private def ok1187_2027C_u2 : PLift (certOK3_u2 1187 [2027, 2371, 13318, 87322, 1158, 96, 2771957661] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2027_u2 : certOK3_u2 1187 [2027, 2371, 13318, 87322, 1158, 96, 2771957661] = true := ok1187_2027C_u2.down
private def ok1187_2029C_u2 : PLift (certOK3_u2 1187 [2029, 2371, 13305, 87064, 1158, 96, 2774689995] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2029_u2 : certOK3_u2 1187 [2029, 2371, 13305, 87064, 1158, 96, 2774689995] = true := ok1187_2029C_u2.down
private def ok1187_2039C_u2 : PLift (certOK3_u2 1187 [2039, 2366, 13239, 85791, 1158, 96, 2788351665] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2039_u2 : certOK3_u2 1187 [2039, 2366, 13239, 85791, 1158, 96, 2788351665] = true := ok1187_2039C_u2.down
private def ok1187_2053C_u2 : PLift (certOK3_u2 1187 [2053, 2360, 13149, 84049, 1158, 96, 2807478003] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2053_u2 : certOK3_u2 1187 [2053, 2360, 13149, 84049, 1158, 96, 2807478003] = true := ok1187_2053C_u2.down
private def ok1187_2063C_u2 : PLift (certOK3_u2 1187 [2063, 2355, 13086, 82834, 1158, 96, 2821139673] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2063_u2 : certOK3_u2 1187 [2063, 2355, 13086, 82834, 1158, 96, 2821139673] = true := ok1187_2063C_u2.down
private def ok1187_2069C_u2 : PLift (certOK3_u2 1187 [2069, 2353, 13048, 82116, 1158, 96, 2829336675] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2069_u2 : certOK3_u2 1187 [2069, 2353, 13048, 82116, 1158, 96, 2829336675] = true := ok1187_2069C_u2.down
private def ok1187_2081C_u2 : PLift (certOK3_u2 1187 [2081, 2348, 12972, 80705, 1158, 96, 2845730679] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2081_u2 : certOK3_u2 1187 [2081, 2348, 12972, 80705, 1158, 96, 2845730679] = true := ok1187_2081C_u2.down
private def ok1187_2083C_u2 : PLift (certOK3_u2 1187 [2083, 2347, 12960, 80473, 1158, 96, 2848463013] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2083_u2 : certOK3_u2 1187 [2083, 2347, 12960, 80473, 1158, 96, 2848463013] = true := ok1187_2083C_u2.down
private def ok1187_2087C_u2 : PLift (certOK3_u2 1187 [2087, 2345, 12935, 80012, 1158, 96, 2853927681] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2087_u2 : certOK3_u2 1187 [2087, 2345, 12935, 80012, 1158, 96, 2853927681] = true := ok1187_2087C_u2.down
private def ok1187_2089C_u2 : PLift (certOK3_u2 1187 [2089, 2344, 12923, 79783, 1158, 96, 2856660015] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2089_u2 : certOK3_u2 1187 [2089, 2344, 12923, 79783, 1158, 96, 2856660015] = true := ok1187_2089C_u2.down
private def ok1187_2099C_u2 : PLift (certOK3_u2 1187 [2099, 2340, 12861, 78649, 1158, 96, 2870321685] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2099_u2 : certOK3_u2 1187 [2099, 2340, 12861, 78649, 1158, 96, 2870321685] = true := ok1187_2099C_u2.down
private def ok1187_2111C_u2 : PLift (certOK3_u2 1187 [2111, 2335, 12788, 77316, 1158, 96, 2886715689] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2111_u2 : certOK3_u2 1187 [2111, 2335, 12788, 77316, 1158, 96, 2886715689] = true := ok1187_2111C_u2.down
private def ok1187_2113C_u2 : PLift (certOK3_u2 1187 [2113, 2334, 12776, 77097, 1158, 96, 2889448023] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2113_u2 : certOK3_u2 1187 [2113, 2334, 12776, 77097, 1158, 96, 2889448023] = true := ok1187_2113C_u2.down
private def ok1187_2129C_u2 : PLift (certOK3_u2 1187 [2129, 2328, 12680, 75374, 1158, 96, 2911306695] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2129_u2 : certOK3_u2 1187 [2129, 2328, 12680, 75374, 1158, 96, 2911306695] = true := ok1187_2129C_u2.down
private def ok1187_2131C_u2 : PLift (certOK3_u2 1187 [2131, 2327, 12668, 75162, 1158, 96, 2914039029] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2131_u2 : certOK3_u2 1187 [2131, 2327, 12668, 75162, 1158, 96, 2914039029] = true := ok1187_2131C_u2.down
private def ok1187_2137C_u2 : PLift (certOK3_u2 1187 [2137, 2325, 12633, 74531, 1158, 96, 2922236031] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2137_u2 : certOK3_u2 1187 [2137, 2325, 12633, 74531, 1158, 96, 2922236031] = true := ok1187_2137C_u2.down
private def ok1187_2141C_u2 : PLift (certOK3_u2 1187 [2141, 2323, 12609, 74115, 1158, 96, 2927700699] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2141_u2 : certOK3_u2 1187 [2141, 2323, 12609, 74115, 1158, 96, 2927700699] = true := ok1187_2141C_u2.down
private def ok1187_2143C_u2 : PLift (certOK3_u2 1187 [2143, 2322, 12597, 73908, 1158, 96, 2930433033] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2143_u2 : certOK3_u2 1187 [2143, 2322, 12597, 73908, 1158, 96, 2930433033] = true := ok1187_2143C_u2.down
private def ok1187_2153C_u2 : PLift (certOK3_u2 1187 [2153, 2318, 12539, 72883, 1158, 96, 2944094703] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2153_u2 : certOK3_u2 1187 [2153, 2318, 12539, 72883, 1158, 96, 2944094703] = true := ok1187_2153C_u2.down
private def ok1187_2161C_u2 : PLift (certOK3_u2 1187 [2161, 2315, 12492, 72078, 1158, 96, 2955024039] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2161_u2 : certOK3_u2 1187 [2161, 2315, 12492, 72078, 1158, 96, 2955024039] = true := ok1187_2161C_u2.down
private def ok1187_2179C_u2 : PLift (certOK3_u2 1187 [2179, 2309, 12389, 70308, 1158, 96, 2979615045] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2179_u2 : certOK3_u2 1187 [2179, 2309, 12389, 70308, 1158, 96, 2979615045] = true := ok1187_2179C_u2.down
private def ok1187_2203C_u2 : PLift (certOK3_u2 1187 [2203, 2300, 12254, 68037, 1158, 96, 3012403053] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2203_u2 : certOK3_u2 1187 [2203, 2300, 12254, 68037, 1158, 96, 3012403053] = true := ok1187_2203C_u2.down
private def ok1187_2207C_u2 : PLift (certOK3_u2 1187 [2207, 2298, 12232, 67668, 1158, 96, 3017867721] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2207_u2 : certOK3_u2 1187 [2207, 2298, 12232, 67668, 1158, 96, 3017867721] = true := ok1187_2207C_u2.down
private def ok1187_2213C_u2 : PLift (certOK3_u2 1187 [2213, 2296, 12199, 67120, 1158, 96, 3026064723] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2213_u2 : certOK3_u2 1187 [2213, 2296, 12199, 67120, 1158, 96, 3026064723] = true := ok1187_2213C_u2.down
private def ok1187_2221C_u2 : PLift (certOK3_u2 1187 [2221, 2293, 12155, 66398, 1158, 96, 3036994059] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2221_u2 : certOK3_u2 1187 [2221, 2293, 12155, 66398, 1158, 96, 3036994059] = true := ok1187_2221C_u2.down
private def ok1187_2237C_u2 : PLift (certOK3_u2 1187 [2237, 2288, 12068, 64984, 1158, 96, 3058852731] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2237_u2 : certOK3_u2 1187 [2237, 2288, 12068, 64984, 1158, 96, 3058852731] = true := ok1187_2237C_u2.down
private def ok1187_2239C_u2 : PLift (certOK3_u2 1187 [2239, 2287, 12057, 64811, 1158, 96, 3061585065] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2239_u2 : certOK3_u2 1187 [2239, 2287, 12057, 64811, 1158, 96, 3061585065] = true := ok1187_2239C_u2.down
private def ok1187_2243C_u2 : PLift (certOK3_u2 1187 [2243, 2286, 12036, 64465, 1158, 96, 3067049733] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2243_u2 : certOK3_u2 1187 [2243, 2286, 12036, 64465, 1158, 96, 3067049733] = true := ok1187_2243C_u2.down
private def ok1187_2251C_u2 : PLift (certOK3_u2 1187 [2251, 2283, 11993, 63780, 1158, 96, 3077979069] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2251_u2 : certOK3_u2 1187 [2251, 2283, 11993, 63780, 1158, 96, 3077979069] = true := ok1187_2251C_u2.down
private def ok1187_2267C_u2 : PLift (certOK3_u2 1187 [2267, 2277, 11909, 62441, 1158, 96, 3099837741] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2267_u2 : certOK3_u2 1187 [2267, 2277, 11909, 62441, 1158, 96, 3099837741] = true := ok1187_2267C_u2.down
private def ok1187_2269C_u2 : PLift (certOK3_u2 1187 [2269, 2277, 11898, 62276, 1158, 96, 3102570075] = true) := ⟨by decide +kernel⟩
private lemma ok1187_2269_u2 : certOK3_u2 1187 [2269, 2277, 11898, 62276, 1158, 96, 3102570075] = true := ok1187_2269C_u2.down

private def window1187C_u2 : PLift (windowOK4_u2 1187 1189 2273 [1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269] = true) := ⟨by decide +kernel⟩

private lemma chain1187_u2 : Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1187,1,false)] (1187 + 2) 4 (10^21) := by
  refine linkG4_u2 window1187C_u2.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3_u2 ok1187_1193_u2, boxG3_u2 ok1187_1201_u2, boxG3_u2 ok1187_1213_u2, boxG3_u2 ok1187_1217_u2, boxG3_u2 ok1187_1223_u2, boxG3_u2 ok1187_1229_u2, boxG3_u2 ok1187_1231_u2, boxG3_u2 ok1187_1237_u2, boxG3_u2 ok1187_1249_u2, boxG3_u2 ok1187_1259_u2, boxG3_u2 ok1187_1277_u2, boxG3_u2 ok1187_1279_u2, boxG3_u2 ok1187_1283_u2, boxG3_u2 ok1187_1289_u2, boxG3_u2 ok1187_1291_u2, boxG3_u2 ok1187_1297_u2, boxG3_u2 ok1187_1301_u2, boxG3_u2 ok1187_1303_u2, boxG3_u2 ok1187_1307_u2, boxG3_u2 ok1187_1319_u2, boxG3_u2 ok1187_1321_u2, boxG3_u2 ok1187_1327_u2, boxG3_u2 ok1187_1361_u2, boxG3_u2 ok1187_1367_u2, boxG3_u2 ok1187_1373_u2, boxG3_u2 ok1187_1381_u2, boxG3_u2 ok1187_1399_u2, boxG3_u2 ok1187_1409_u2, boxG3_u2 ok1187_1423_u2, boxG3_u2 ok1187_1427_u2, boxG3_u2 ok1187_1429_u2, boxG3_u2 ok1187_1433_u2, boxG3_u2 ok1187_1439_u2, boxG3_u2 ok1187_1447_u2, boxG3_u2 ok1187_1451_u2, boxG3_u2 ok1187_1453_u2, boxG3_u2 ok1187_1459_u2, boxG3_u2 ok1187_1471_u2, boxG3_u2 ok1187_1481_u2, boxG3_u2 ok1187_1483_u2, boxG3_u2 ok1187_1487_u2, boxG3_u2 ok1187_1489_u2, boxG3_u2 ok1187_1493_u2, boxG3_u2 ok1187_1499_u2, boxG3_u2 ok1187_1511_u2, boxG3_u2 ok1187_1523_u2, boxG3_u2 ok1187_1531_u2, boxG3_u2 ok1187_1543_u2, boxG3_u2 ok1187_1549_u2, boxG3_u2 ok1187_1553_u2, boxG3_u2 ok1187_1559_u2, boxG3_u2 ok1187_1567_u2, boxG3_u2 ok1187_1571_u2, boxG3_u2 ok1187_1579_u2, boxG3_u2 ok1187_1583_u2, boxG3_u2 ok1187_1597_u2, boxG3_u2 ok1187_1601_u2, boxG3_u2 ok1187_1607_u2, boxG3_u2 ok1187_1609_u2, boxG3_u2 ok1187_1613_u2, boxG3_u2 ok1187_1619_u2, boxG3_u2 ok1187_1621_u2, boxG3_u2 ok1187_1627_u2, boxG3_u2 ok1187_1637_u2, boxG3_u2 ok1187_1657_u2, boxG3_u2 ok1187_1663_u2, boxG3_u2 ok1187_1667_u2, boxG3_u2 ok1187_1669_u2, boxG3_u2 ok1187_1693_u2, boxG3_u2 ok1187_1697_u2, boxG3_u2 ok1187_1699_u2, boxG3_u2 ok1187_1709_u2, boxG3_u2 ok1187_1721_u2, boxG3_u2 ok1187_1723_u2, boxG3_u2 ok1187_1733_u2, boxG3_u2 ok1187_1741_u2, boxG3_u2 ok1187_1747_u2, boxG3_u2 ok1187_1753_u2, boxG3_u2 ok1187_1759_u2, boxG3_u2 ok1187_1777_u2, boxG3_u2 ok1187_1783_u2, boxG3_u2 ok1187_1787_u2, boxG3_u2 ok1187_1789_u2, boxG3_u2 ok1187_1801_u2, boxG3_u2 ok1187_1811_u2, boxG3_u2 ok1187_1823_u2, boxG3_u2 ok1187_1831_u2, boxG3_u2 ok1187_1847_u2, boxG3_u2 ok1187_1861_u2, boxG3_u2 ok1187_1867_u2, boxG3_u2 ok1187_1871_u2, boxG3_u2 ok1187_1873_u2, boxG3_u2 ok1187_1877_u2, boxG3_u2 ok1187_1879_u2, boxG3_u2 ok1187_1889_u2, boxG3_u2 ok1187_1901_u2, boxG3_u2 ok1187_1907_u2, boxG3_u2 ok1187_1913_u2, boxG3_u2 ok1187_1931_u2, boxG3_u2 ok1187_1933_u2, boxG3_u2 ok1187_1949_u2, boxG3_u2 ok1187_1951_u2, boxG3_u2 ok1187_1973_u2, boxG3_u2 ok1187_1979_u2, boxG3_u2 ok1187_1987_u2, boxG3_u2 ok1187_1993_u2, boxG3_u2 ok1187_1997_u2, boxG3_u2 ok1187_1999_u2, boxG3_u2 ok1187_2003_u2, boxG3_u2 ok1187_2011_u2, boxG3_u2 ok1187_2017_u2, boxG3_u2 ok1187_2027_u2, boxG3_u2 ok1187_2029_u2, boxG3_u2 ok1187_2039_u2, boxG3_u2 ok1187_2053_u2, boxG3_u2 ok1187_2063_u2, boxG3_u2 ok1187_2069_u2, boxG3_u2 ok1187_2081_u2, boxG3_u2 ok1187_2083_u2, boxG3_u2 ok1187_2087_u2, boxG3_u2 ok1187_2089_u2, boxG3_u2 ok1187_2099_u2, boxG3_u2 ok1187_2111_u2, boxG3_u2 ok1187_2113_u2, boxG3_u2 ok1187_2129_u2, boxG3_u2 ok1187_2131_u2, boxG3_u2 ok1187_2137_u2, boxG3_u2 ok1187_2141_u2, boxG3_u2 ok1187_2143_u2, boxG3_u2 ok1187_2153_u2, boxG3_u2 ok1187_2161_u2, boxG3_u2 ok1187_2179_u2, boxG3_u2 ok1187_2203_u2, boxG3_u2 ok1187_2207_u2, boxG3_u2 ok1187_2213_u2, boxG3_u2 ok1187_2221_u2, boxG3_u2 ok1187_2237_u2, boxG3_u2 ok1187_2239_u2, boxG3_u2 ok1187_2243_u2, boxG3_u2 ok1187_2251_u2, boxG3_u2 ok1187_2267_u2, boxG3_u2 ok1187_2269_u2]


private def band_okC_u2 : PLift (bandOK_u2 1187 1193 [1187] = true) := ⟨by decide +kernel⟩

private lemma chains_u2 : ∀ q ∈ [1187], Closes_u2 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exacts [chain1187_u2]

end Erdos470Band1187

private theorem h_1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := Erdos470Band1187.bandG5_u2 Erdos470Band1187.band_okC_u2.down Erdos470Band1187.chains_u2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2:
-- hypothesis H2 of the reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1 (Erdős Problem 470, odd weird numbers below 10^21):
-- the band where the first of five tail primes after 3, 5, 7, 11 lies in [1193, 1201).
-- Thanks: the pure-ℕ sigmaPE_u4 lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused from `bdolan02`'s box-closure proofs
-- of sibling steps (pull requests 235310 and 235023); the box method (certificate search) is also
-- `bdolan02`'s, and the window form of the prime scan is Andrew Regnier's. Here it is extended to
-- boxes with three free tail primes, a congruence filter and an equation route for the last values.

/-!
n = 1155 · A^e · B^a · p2^a2 · p3^a3 · p4^a4 with 1193 ≤ A < 1201 and A < B < p2 < p3 < p4 primes.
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

namespace Erdos470Band1193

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

private def ok1193_1201C_u4 : PLift (certOK3_u4 1193 [1201, 3228, 22413, 416853, 3552, 296, 1651797237] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1201_u4 : certOK3_u4 1193 [1201, 3228, 22413, 416853, 3552, 296, 1651797237] = true := ok1193_1201C_u4.down
private def eq1193_1213_0C_u4 : PLift ([2411].all (fun x =>
    eqXPQ_u4 (2304 * (1193 + 1) * (1213 + 1) * (x + 1)) (2 * (1155 * 1193 * 1213) * x) 22191 3558 x) = true) := ⟨by decide +kernel⟩
private lemma eq1193_1213_u4 : ∀ xs ∈ [[2411]], xs.all (fun x =>
    eqXPQ_u4 (2304 * (1193 + 1) * (1213 + 1) * (x + 1)) (2 * (1155 * 1193 * 1213) * x) 22191 3558 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1193_1213_0C_u4.down]
private def ok1193_1213C_u4 : PLift (certOK3E_u4 1193 3558 [[2411]] [1213, 3199, 22191, 404623, 3564, 297, 1668273969, 3558] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1213_u4 : certOK3E_u4 1193 3558 [[2411]] [1213, 3199, 22191, 404623, 3564, 297, 1668273969, 3558] = true := ok1193_1213C_u4.down
private def ok1193_1217C_u4 : PLift (certOK3_u4 1193 [1217, 3190, 22118, 400653, 3568, 297, 1673766213] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1217_u4 : certOK3_u4 1193 [1217, 3190, 22118, 400653, 3568, 297, 1673766213] = true := ok1193_1217C_u4.down
private def eq1193_1223_0C_u4 : PLift ([2417, 2423].all (fun x =>
    eqXPQ_u4 (2304 * (1193 + 1) * (1223 + 1) * (x + 1)) (2 * (1155 * 1193 * 1223) * x) 22010 3570 x) = true) := ⟨by decide +kernel⟩
private lemma eq1193_1223_u4 : ∀ xs ∈ [[2417, 2423]], xs.all (fun x =>
    eqXPQ_u4 (2304 * (1193 + 1) * (1223 + 1) * (x + 1)) (2 * (1155 * 1193 * 1223) * x) 22010 3570 x) = true := by
  intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl
  exacts [eq1193_1223_0C_u4.down]
private def ok1193_1223C_u4 : PLift (certOK3E_u4 1193 3570 [[2417, 2423]] [1223, 3176, 22010, 394794, 3574, 298, 1682004579, 3570] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1223_u4 : certOK3E_u4 1193 3570 [[2417, 2423]] [1223, 3176, 22010, 394794, 3574, 298, 1682004579, 3570] = true := ok1193_1223C_u4.down
private def ok1193_1229C_u4 : PLift (certOK3_u4 1193 [1229, 3163, 21903, 389050, 3577, 298, 1690242945] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1229_u4 : certOK3_u4 1193 [1229, 3163, 21903, 389050, 3577, 298, 1690242945] = true := ok1193_1229C_u4.down
private def ok1193_1231C_u4 : PLift (certOK3_u4 1193 [1231, 3158, 21867, 387160, 3582, 298, 1692989067] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1231_u4 : certOK3_u4 1193 [1231, 3158, 21867, 387160, 3582, 298, 1692989067] = true := ok1193_1231C_u4.down
private def ok1193_1237C_u4 : PLift (certOK3_u4 1193 [1237, 3145, 21761, 381562, 3582, 298, 1701227433] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1237_u4 : certOK3_u4 1193 [1237, 3145, 21761, 381562, 3582, 298, 1701227433] = true := ok1193_1237C_u4.down
private def ok1193_1249C_u4 : PLift (certOK3_u4 1193 [1249, 3120, 21552, 370687, 1158, 96, 1717704165] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1249_u4 : certOK3_u4 1193 [1249, 3120, 21552, 370687, 1158, 96, 1717704165] = true := ok1193_1249C_u4.down
private def ok1193_1259C_u4 : PLift (certOK3_u4 1193 [1259, 3099, 21381, 361938, 1158, 96, 1731434775] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1259_u4 : certOK3_u4 1193 [1259, 3099, 21381, 361938, 1158, 96, 1731434775] = true := ok1193_1259C_u4.down
private def ok1193_1277C_u4 : PLift (certOK3_u4 1193 [1277, 3064, 21080, 346871, 1158, 96, 1756149873] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1277_u4 : certOK3_u4 1193 [1277, 3064, 21080, 346871, 1158, 96, 1756149873] = true := ok1193_1277C_u4.down
private def ok1193_1279C_u4 : PLift (certOK3_u4 1193 [1279, 3060, 21047, 345249, 1158, 96, 1758895995] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1279_u4 : certOK3_u4 1193 [1279, 3060, 21047, 345249, 1158, 96, 1758895995] = true := ok1193_1279C_u4.down
private def ok1193_1283C_u4 : PLift (certOK3_u4 1193 [1283, 3052, 20981, 342034, 1158, 96, 1764388239] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1283_u4 : certOK3_u4 1193 [1283, 3052, 20981, 342034, 1158, 96, 1764388239] = true := ok1193_1283C_u4.down
private def ok1193_1289C_u4 : PLift (certOK3_u4 1193 [1289, 3041, 20884, 337288, 1158, 96, 1772626605] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1289_u4 : certOK3_u4 1193 [1289, 3041, 20884, 337288, 1158, 96, 1772626605] = true := ok1193_1289C_u4.down
private def ok1193_1291C_u4 : PLift (certOK3_u4 1193 [1291, 3038, 20851, 335725, 1158, 96, 1775372727] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1291_u4 : certOK3_u4 1193 [1291, 3038, 20851, 335725, 1158, 96, 1775372727] = true := ok1193_1291C_u4.down
private def ok1193_1297C_u4 : PLift (certOK3_u4 1193 [1297, 3027, 20755, 331094, 1158, 96, 1783611093] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1297_u4 : certOK3_u4 1193 [1297, 3027, 20755, 331094, 1158, 96, 1783611093] = true := ok1193_1297C_u4.down
private def ok1193_1301C_u4 : PLift (certOK3_u4 1193 [1301, 3019, 20691, 328055, 1158, 96, 1789103337] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1301_u4 : certOK3_u4 1193 [1301, 3019, 20691, 328055, 1158, 96, 1789103337] = true := ok1193_1301C_u4.down
private def ok1193_1303C_u4 : PLift (certOK3_u4 1193 [1303, 3016, 20660, 326549, 1158, 96, 1791849459] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1303_u4 : certOK3_u4 1193 [1303, 3016, 20660, 326549, 1158, 96, 1791849459] = true := ok1193_1303C_u4.down
private def ok1193_1307C_u4 : PLift (certOK3_u4 1193 [1307, 3009, 20596, 323564, 1158, 96, 1797341703] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1307_u4 : certOK3_u4 1193 [1307, 3009, 20596, 323564, 1158, 96, 1797341703] = true := ok1193_1307C_u4.down
private def ok1193_1319C_u4 : PLift (certOK3_u4 1193 [1319, 2988, 20409, 314826, 1158, 96, 1813818435] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1319_u4 : certOK3_u4 1193 [1319, 2988, 20409, 314826, 1158, 96, 1813818435] = true := ok1193_1319C_u4.down
private def ok1193_1321C_u4 : PLift (certOK3_u4 1193 [1321, 2984, 20378, 313401, 1158, 96, 1816564557] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1321_u4 : certOK3_u4 1193 [1321, 2984, 20378, 313401, 1158, 96, 1816564557] = true := ok1193_1321C_u4.down
private def ok1193_1327C_u4 : PLift (certOK3_u4 1193 [1327, 2974, 20286, 309175, 1158, 96, 1824802923] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1327_u4 : certOK3_u4 1193 [1327, 2974, 20286, 309175, 1158, 96, 1824802923] = true := ok1193_1327C_u4.down
private def ok1193_1361C_u4 : PLift (certOK3_u4 1193 [1361, 2920, 19780, 286610, 1158, 96, 1871486997] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1361_u4 : certOK3_u4 1193 [1361, 2920, 19780, 286610, 1158, 96, 1871486997] = true := ok1193_1361C_u4.down
private def ok1193_1367C_u4 : PLift (certOK3_u4 1193 [1367, 2910, 19693, 282858, 1158, 96, 1879725363] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1367_u4 : certOK3_u4 1193 [1367, 2910, 19693, 282858, 1158, 96, 1879725363] = true := ok1193_1367C_u4.down
private def ok1193_1373C_u4 : PLift (certOK3_u4 1193 [1373, 2901, 19607, 279172, 1158, 96, 1887963729] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1373_u4 : certOK3_u4 1193 [1373, 2901, 19607, 279172, 1158, 96, 1887963729] = true := ok1193_1373C_u4.down
private def ok1193_1381C_u4 : PLift (certOK3_u4 1193 [1381, 2890, 19494, 274355, 1158, 96, 1898948217] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1381_u4 : certOK3_u4 1193 [1381, 2890, 19494, 274355, 1158, 96, 1898948217] = true := ok1193_1381C_u4.down
private def ok1193_1399C_u4 : PLift (certOK3_u4 1193 [1399, 2864, 19243, 263915, 1158, 96, 1923663315] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1399_u4 : certOK3_u4 1193 [1399, 2864, 19243, 263915, 1158, 96, 1923663315] = true := ok1193_1399C_u4.down
private def ok1193_1409C_u4 : PLift (certOK3_u4 1193 [1409, 2850, 19107, 258344, 1158, 96, 1937393925] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1409_u4 : certOK3_u4 1193 [1409, 2850, 19107, 258344, 1158, 96, 1937393925] = true := ok1193_1409C_u4.down
private def ok1193_1423C_u4 : PLift (certOK3_u4 1193 [1423, 2831, 18919, 250804, 1158, 96, 1956616779] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1423_u4 : certOK3_u4 1193 [1423, 2831, 18919, 250804, 1158, 96, 1956616779] = true := ok1193_1423C_u4.down
private def ok1193_1427C_u4 : PLift (certOK3_u4 1193 [1427, 2826, 18866, 248704, 1158, 96, 1962109023] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1427_u4 : certOK3_u4 1193 [1427, 2826, 18866, 248704, 1158, 96, 1962109023] = true := ok1193_1427C_u4.down
private def ok1193_1429C_u4 : PLift (certOK3_u4 1193 [1429, 2823, 18839, 247663, 1158, 96, 1964855145] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1429_u4 : certOK3_u4 1193 [1429, 2823, 18839, 247663, 1158, 96, 1964855145] = true := ok1193_1429C_u4.down
private def ok1193_1433C_u4 : PLift (certOK3_u4 1193 [1433, 2818, 18787, 245597, 1158, 96, 1970347389] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1433_u4 : certOK3_u4 1193 [1433, 2818, 18787, 245597, 1158, 96, 1970347389] = true := ok1193_1433C_u4.down
private def ok1193_1439C_u4 : PLift (certOK3_u4 1193 [1439, 2811, 18708, 242542, 1158, 96, 1978585755] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1439_u4 : certOK3_u4 1193 [1439, 2811, 18708, 242542, 1158, 96, 1978585755] = true := ok1193_1439C_u4.down
private def ok1193_1447C_u4 : PLift (certOK3_u4 1193 [1447, 2800, 18605, 238547, 1158, 96, 1989570243] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1447_u4 : certOK3_u4 1193 [1447, 2800, 18605, 238547, 1158, 96, 1989570243] = true := ok1193_1447C_u4.down
private def ok1193_1451C_u4 : PLift (certOK3_u4 1193 [1451, 2795, 18554, 236582, 1158, 96, 1995062487] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1451_u4 : certOK3_u4 1193 [1451, 2795, 18554, 236582, 1158, 96, 1995062487] = true := ok1193_1451C_u4.down
private def ok1193_1453C_u4 : PLift (certOK3_u4 1193 [1453, 2793, 18528, 235608, 1158, 96, 1997808609] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1453_u4 : certOK3_u4 1193 [1453, 2793, 18528, 235608, 1158, 96, 1997808609] = true := ok1193_1453C_u4.down
private def ok1193_1459C_u4 : PLift (certOK3_u4 1193 [1459, 2786, 18452, 232717, 1158, 96, 2006046975] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1459_u4 : certOK3_u4 1193 [1459, 2786, 18452, 232717, 1158, 96, 2006046975] = true := ok1193_1459C_u4.down
private def ok1193_1471C_u4 : PLift (certOK3_u4 1193 [1471, 2771, 18302, 227076, 1158, 96, 2022523707] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1471_u4 : certOK3_u4 1193 [1471, 2771, 18302, 227076, 1158, 96, 2022523707] = true := ok1193_1471C_u4.down
private def ok1193_1481C_u4 : PLift (certOK3_u4 1193 [1481, 2760, 18178, 222513, 1158, 96, 2036254317] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1481_u4 : certOK3_u4 1193 [1481, 2760, 18178, 222513, 1158, 96, 2036254317] = true := ok1193_1481C_u4.down
private def ok1193_1483C_u4 : PLift (certOK3_u4 1193 [1483, 2757, 18154, 221615, 1158, 96, 2039000439] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1483_u4 : certOK3_u4 1193 [1483, 2757, 18154, 221615, 1158, 96, 2039000439] = true := ok1193_1483C_u4.down
private def ok1193_1487C_u4 : PLift (certOK3_u4 1193 [1487, 2753, 18105, 219834, 1158, 96, 2044492683] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1487_u4 : certOK3_u4 1193 [1487, 2753, 18105, 219834, 1158, 96, 2044492683] = true := ok1193_1487C_u4.down
private def ok1193_1489C_u4 : PLift (certOK3_u4 1193 [1489, 2750, 18081, 218951, 1158, 96, 2047238805] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1489_u4 : certOK3_u4 1193 [1489, 2750, 18081, 218951, 1158, 96, 2047238805] = true := ok1193_1489C_u4.down
private def ok1193_1493C_u4 : PLift (certOK3_u4 1193 [1493, 2746, 18032, 217198, 1158, 96, 2052731049] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1493_u4 : certOK3_u4 1193 [1493, 2746, 18032, 217198, 1158, 96, 2052731049] = true := ok1193_1493C_u4.down
private def ok1193_1499C_u4 : PLift (certOK3_u4 1193 [1499, 2739, 17960, 214604, 1158, 96, 2060969415] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1499_u4 : certOK3_u4 1193 [1499, 2739, 17960, 214604, 1158, 96, 2060969415] = true := ok1193_1499C_u4.down
private def ok1193_1511C_u4 : PLift (certOK3_u4 1193 [1511, 2726, 17818, 209538, 1158, 96, 2077446147] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1511_u4 : certOK3_u4 1193 [1511, 2726, 17818, 209538, 1158, 96, 2077446147] = true := ok1193_1511C_u4.down
private def ok1193_1523C_u4 : PLift (certOK3_u4 1193 [1523, 2713, 17677, 204630, 1158, 96, 2093922879] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1523_u4 : certOK3_u4 1193 [1523, 2713, 17677, 204630, 1158, 96, 2093922879] = true := ok1193_1523C_u4.down
private def ok1193_1531C_u4 : PLift (certOK3_u4 1193 [1531, 2705, 17585, 201443, 1158, 96, 2104907367] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1531_u4 : certOK3_u4 1193 [1531, 2705, 17585, 201443, 1158, 96, 2104907367] = true := ok1193_1531C_u4.down
private def ok1193_1543C_u4 : PLift (certOK3_u4 1193 [1543, 2692, 17448, 196786, 1158, 96, 2121384099] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1543_u4 : certOK3_u4 1193 [1543, 2692, 17448, 196786, 1158, 96, 2121384099] = true := ok1193_1543C_u4.down
private def ok1193_1549C_u4 : PLift (certOK3_u4 1193 [1549, 2686, 17381, 194511, 1158, 96, 2129622465] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1549_u4 : certOK3_u4 1193 [1549, 2686, 17381, 194511, 1158, 96, 2129622465] = true := ok1193_1549C_u4.down
private def ok1193_1553C_u4 : PLift (certOK3_u4 1193 [1553, 2682, 17336, 193014, 1158, 96, 2135114709] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1553_u4 : certOK3_u4 1193 [1553, 2682, 17336, 193014, 1158, 96, 2135114709] = true := ok1193_1553C_u4.down
private def ok1193_1559C_u4 : PLift (certOK3_u4 1193 [1559, 2676, 17269, 190797, 1158, 96, 2143353075] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1559_u4 : certOK3_u4 1193 [1559, 2676, 17269, 190797, 1158, 96, 2143353075] = true := ok1193_1559C_u4.down
private def ok1193_1567C_u4 : PLift (certOK3_u4 1193 [1567, 2668, 17181, 187893, 1158, 96, 2154337563] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1567_u4 : certOK3_u4 1193 [1567, 2668, 17181, 187893, 1158, 96, 2154337563] = true := ok1193_1567C_u4.down
private def ok1193_1571C_u4 : PLift (certOK3_u4 1193 [1571, 2665, 17138, 186463, 1158, 96, 2159829807] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1571_u4 : certOK3_u4 1193 [1571, 2665, 17138, 186463, 1158, 96, 2159829807] = true := ok1193_1571C_u4.down
private def ok1193_1579C_u4 : PLift (certOK3_u4 1193 [1579, 2657, 17051, 183647, 1158, 96, 2170814295] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1579_u4 : certOK3_u4 1193 [1579, 2657, 17051, 183647, 1158, 96, 2170814295] = true := ok1193_1579C_u4.down
private def ok1193_1583C_u4 : PLift (certOK3_u4 1193 [1583, 2653, 17008, 182260, 1158, 96, 2176306539] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1583_u4 : certOK3_u4 1193 [1583, 2653, 17008, 182260, 1158, 96, 2176306539] = true := ok1193_1583C_u4.down
private def ok1193_1597C_u4 : PLift (certOK3_u4 1193 [1597, 2640, 16859, 177515, 1158, 96, 2195529393] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1597_u4 : certOK3_u4 1193 [1597, 2640, 16859, 177515, 1158, 96, 2195529393] = true := ok1193_1597C_u4.down
private def ok1193_1601C_u4 : PLift (certOK3_u4 1193 [1601, 2637, 16817, 176189, 1158, 96, 2201021637] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1601_u4 : certOK3_u4 1193 [1601, 2637, 16817, 176189, 1158, 96, 2201021637] = true := ok1193_1601C_u4.down
private def ok1193_1607C_u4 : PLift (certOK3_u4 1193 [1607, 2631, 16754, 174225, 1158, 96, 2209260003] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1607_u4 : certOK3_u4 1193 [1607, 2631, 16754, 174225, 1158, 96, 2209260003] = true := ok1193_1607C_u4.down
private def ok1193_1609C_u4 : PLift (certOK3_u4 1193 [1609, 2629, 16733, 173577, 1158, 96, 2212006125] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1609_u4 : certOK3_u4 1193 [1609, 2629, 16733, 173577, 1158, 96, 2212006125] = true := ok1193_1609C_u4.down
private def ok1193_1613C_u4 : PLift (certOK3_u4 1193 [1613, 2626, 16692, 172291, 1158, 96, 2217498369] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1613_u4 : certOK3_u4 1193 [1613, 2626, 16692, 172291, 1158, 96, 2217498369] = true := ok1193_1613C_u4.down
private def ok1193_1619C_u4 : PLift (certOK3_u4 1193 [1619, 2621, 16630, 170385, 1158, 96, 2225736735] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1619_u4 : certOK3_u4 1193 [1619, 2621, 16630, 170385, 1158, 96, 2225736735] = true := ok1193_1619C_u4.down
private def ok1193_1621C_u4 : PLift (certOK3_u4 1193 [1621, 2619, 16609, 169756, 1158, 96, 2228482857] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1621_u4 : certOK3_u4 1193 [1621, 2619, 16609, 169756, 1158, 96, 2228482857] = true := ok1193_1621C_u4.down
private def ok1193_1627C_u4 : PLift (certOK3_u4 1193 [1627, 2614, 16548, 167887, 1158, 96, 2236721223] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1627_u4 : certOK3_u4 1193 [1627, 2614, 16548, 167887, 1158, 96, 2236721223] = true := ok1193_1627C_u4.down
private def ok1193_1637C_u4 : PLift (certOK3_u4 1193 [1637, 2605, 16447, 164832, 1158, 96, 2250451833] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1637_u4 : certOK3_u4 1193 [1637, 2605, 16447, 164832, 1158, 96, 2250451833] = true := ok1193_1637C_u4.down
private def ok1193_1657C_u4 : PLift (certOK3_u4 1193 [1657, 2589, 16249, 158943, 1158, 96, 2277913053] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1657_u4 : certOK3_u4 1193 [1657, 2589, 16249, 158943, 1158, 96, 2277913053] = true := ok1193_1657C_u4.down
private def ok1193_1663C_u4 : PLift (certOK3_u4 1193 [1663, 2584, 16190, 157231, 1158, 96, 2286151419] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1663_u4 : certOK3_u4 1193 [1663, 2584, 16190, 157231, 1158, 96, 2286151419] = true := ok1193_1663C_u4.down
private def ok1193_1667C_u4 : PLift (certOK3_u4 1193 [1667, 2580, 16151, 156103, 1158, 96, 2291643663] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1667_u4 : certOK3_u4 1193 [1667, 2580, 16151, 156103, 1158, 96, 2291643663] = true := ok1193_1667C_u4.down
private def ok1193_1669C_u4 : PLift (certOK3_u4 1193 [1669, 2579, 16132, 155543, 1158, 96, 2294389785] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1669_u4 : certOK3_u4 1193 [1669, 2579, 16132, 155543, 1158, 96, 2294389785] = true := ok1193_1669C_u4.down
private def ok1193_1693C_u4 : PLift (certOK3_u4 1193 [1693, 2560, 15903, 149029, 1158, 96, 2327343249] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1693_u4 : certOK3_u4 1193 [1693, 2560, 15903, 149029, 1158, 96, 2327343249] = true := ok1193_1693C_u4.down
private def ok1193_1697C_u4 : PLift (certOK3_u4 1193 [1697, 2557, 15866, 147979, 1158, 96, 2332835493] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1697_u4 : certOK3_u4 1193 [1697, 2557, 15866, 147979, 1158, 96, 2332835493] = true := ok1193_1697C_u4.down
private def ok1193_1699C_u4 : PLift (certOK3_u4 1193 [1699, 2556, 15847, 147457, 1158, 96, 2335581615] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1699_u4 : certOK3_u4 1193 [1699, 2556, 15847, 147457, 1158, 96, 2335581615] = true := ok1193_1699C_u4.down
private def ok1193_1709C_u4 : PLift (certOK3_u4 1193 [1709, 2548, 15755, 144887, 1158, 96, 2349312225] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1709_u4 : certOK3_u4 1193 [1709, 2548, 15755, 144887, 1158, 96, 2349312225] = true := ok1193_1709C_u4.down
private def ok1193_1721C_u4 : PLift (certOK3_u4 1193 [1721, 2539, 15645, 141881, 1158, 96, 2365788957] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1721_u4 : certOK3_u4 1193 [1721, 2539, 15645, 141881, 1158, 96, 2365788957] = true := ok1193_1721C_u4.down
private def ok1193_1723C_u4 : PLift (certOK3_u4 1193 [1723, 2538, 15627, 141388, 1158, 96, 2368535079] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1723_u4 : certOK3_u4 1193 [1723, 2538, 15627, 141388, 1158, 96, 2368535079] = true := ok1193_1723C_u4.down
private def ok1193_1733C_u4 : PLift (certOK3_u4 1193 [1733, 2531, 15537, 138957, 1158, 96, 2382265689] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1733_u4 : certOK3_u4 1193 [1733, 2531, 15537, 138957, 1158, 96, 2382265689] = true := ok1193_1733C_u4.down
private def ok1193_1741C_u4 : PLift (certOK3_u4 1193 [1741, 2525, 15465, 137053, 1158, 96, 2393250177] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1741_u4 : certOK3_u4 1193 [1741, 2525, 15465, 137053, 1158, 96, 2393250177] = true := ok1193_1741C_u4.down
private def ok1193_1747C_u4 : PLift (certOK3_u4 1193 [1747, 2521, 15412, 135647, 1158, 96, 2401488543] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1747_u4 : certOK3_u4 1193 [1747, 2521, 15412, 135647, 1158, 96, 2401488543] = true := ok1193_1747C_u4.down
private def ok1193_1753C_u4 : PLift (certOK3_u4 1193 [1753, 2517, 15359, 134261, 1158, 96, 2409726909] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1753_u4 : certOK3_u4 1193 [1753, 2517, 15359, 134261, 1158, 96, 2409726909] = true := ok1193_1753C_u4.down
private def ok1193_1759C_u4 : PLift (certOK3_u4 1193 [1759, 2513, 15307, 132893, 1158, 96, 2417965275] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1759_u4 : certOK3_u4 1193 [1759, 2513, 15307, 132893, 1158, 96, 2417965275] = true := ok1193_1759C_u4.down
private def ok1193_1777C_u4 : PLift (certOK3_u4 1193 [1777, 2500, 15152, 128900, 1158, 96, 2442680373] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1777_u4 : certOK3_u4 1193 [1777, 2500, 15152, 128900, 1158, 96, 2442680373] = true := ok1193_1777C_u4.down
private def ok1193_1783C_u4 : PLift (certOK3_u4 1193 [1783, 2497, 15101, 127604, 1158, 96, 2450918739] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1783_u4 : certOK3_u4 1193 [1783, 2497, 15101, 127604, 1158, 96, 2450918739] = true := ok1193_1783C_u4.down
private def ok1193_1787C_u4 : PLift (certOK3_u4 1193 [1787, 2494, 15067, 126750, 1158, 96, 2456410983] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1787_u4 : certOK3_u4 1193 [1787, 2494, 15067, 126750, 1158, 96, 2456410983] = true := ok1193_1787C_u4.down
private def ok1193_1789C_u4 : PLift (certOK3_u4 1193 [1789, 2493, 15050, 126326, 1158, 96, 2459157105] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1789_u4 : certOK3_u4 1193 [1789, 2493, 15050, 126326, 1158, 96, 2459157105] = true := ok1193_1789C_u4.down
private def ok1193_1801C_u4 : PLift (certOK3_u4 1193 [1801, 2485, 14950, 123821, 1158, 96, 2475633837] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1801_u4 : certOK3_u4 1193 [1801, 2485, 14950, 123821, 1158, 96, 2475633837] = true := ok1193_1801C_u4.down
private def ok1193_1811C_u4 : PLift (certOK3_u4 1193 [1811, 2479, 14868, 121783, 1158, 96, 2489364447] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1811_u4 : certOK3_u4 1193 [1811, 2479, 14868, 121783, 1158, 96, 2489364447] = true := ok1193_1811C_u4.down
private def ok1193_1823C_u4 : PLift (certOK3_u4 1193 [1823, 2471, 14770, 119396, 1158, 96, 2505841179] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1823_u4 : certOK3_u4 1193 [1823, 2471, 14770, 119396, 1158, 96, 2505841179] = true := ok1193_1823C_u4.down
private def ok1193_1831C_u4 : PLift (certOK3_u4 1193 [1831, 2466, 14705, 117840, 1158, 96, 2516825667] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1831_u4 : certOK3_u4 1193 [1831, 2466, 14705, 117840, 1158, 96, 2516825667] = true := ok1193_1831C_u4.down
private def ok1193_1847C_u4 : PLift (certOK3_u4 1193 [1847, 2457, 14578, 114807, 1158, 96, 2538794643] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1847_u4 : certOK3_u4 1193 [1847, 2457, 14578, 114807, 1158, 96, 2538794643] = true := ok1193_1847C_u4.down
private def ok1193_1861C_u4 : PLift (certOK3_u4 1193 [1861, 2449, 14469, 112238, 1158, 96, 2558017497] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1861_u4 : certOK3_u4 1193 [1861, 2449, 14469, 112238, 1158, 96, 2558017497] = true := ok1193_1861C_u4.down
private def ok1193_1867C_u4 : PLift (certOK3_u4 1193 [1867, 2445, 14422, 111161, 1158, 96, 2566255863] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1867_u4 : certOK3_u4 1193 [1867, 2445, 14422, 111161, 1158, 96, 2566255863] = true := ok1193_1867C_u4.down
private def ok1193_1871C_u4 : PLift (certOK3_u4 1193 [1871, 2443, 14391, 110450, 1158, 96, 2571748107] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1871_u4 : certOK3_u4 1193 [1871, 2443, 14391, 110450, 1158, 96, 2571748107] = true := ok1193_1871C_u4.down
private def ok1193_1873C_u4 : PLift (certOK3_u4 1193 [1873, 2442, 14376, 110097, 1158, 96, 2574494229] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1873_u4 : certOK3_u4 1193 [1873, 2442, 14376, 110097, 1158, 96, 2574494229] = true := ok1193_1873C_u4.down
private def ok1193_1877C_u4 : PLift (certOK3_u4 1193 [1877, 2439, 14345, 109396, 1158, 96, 2579986473] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1877_u4 : certOK3_u4 1193 [1877, 2439, 14345, 109396, 1158, 96, 2579986473] = true := ok1193_1877C_u4.down
private def ok1193_1879C_u4 : PLift (certOK3_u4 1193 [1879, 2438, 14330, 109047, 1158, 96, 2582732595] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1879_u4 : certOK3_u4 1193 [1879, 2438, 14330, 109047, 1158, 96, 2582732595] = true := ok1193_1879C_u4.down
private def ok1193_1889C_u4 : PLift (certOK3_u4 1193 [1889, 2433, 14254, 107326, 1158, 96, 2596463205] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1889_u4 : certOK3_u4 1193 [1889, 2433, 14254, 107326, 1158, 96, 2596463205] = true := ok1193_1889C_u4.down
private def ok1193_1901C_u4 : PLift (certOK3_u4 1193 [1901, 2426, 14164, 105309, 1158, 96, 2612939937] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1901_u4 : certOK3_u4 1193 [1901, 2426, 14164, 105309, 1158, 96, 2612939937] = true := ok1193_1901C_u4.down
private def ok1193_1907C_u4 : PLift (certOK3_u4 1193 [1907, 2423, 14120, 104319, 1158, 96, 2621178303] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1907_u4 : certOK3_u4 1193 [1907, 2423, 14120, 104319, 1158, 96, 2621178303] = true := ok1193_1907C_u4.down
private def ok1193_1913C_u4 : PLift (certOK3_u4 1193 [1913, 2420, 14075, 103341, 1158, 96, 2629416669] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1913_u4 : certOK3_u4 1193 [1913, 2420, 14075, 103341, 1158, 96, 2629416669] = true := ok1193_1913C_u4.down
private def ok1193_1931C_u4 : PLift (certOK3_u4 1193 [1931, 2410, 13944, 100481, 1158, 96, 2654131767] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1931_u4 : certOK3_u4 1193 [1931, 2410, 13944, 100481, 1158, 96, 2654131767] = true := ok1193_1931C_u4.down
private def ok1193_1933C_u4 : PLift (certOK3_u4 1193 [1933, 2409, 13930, 100170, 1158, 96, 2656877889] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1933_u4 : certOK3_u4 1193 [1933, 2409, 13930, 100170, 1158, 96, 2656877889] = true := ok1193_1933C_u4.down
private def ok1193_1949C_u4 : PLift (certOK3_u4 1193 [1949, 2401, 13816, 97726, 1158, 96, 2678846865] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1949_u4 : certOK3_u4 1193 [1949, 2401, 13816, 97726, 1158, 96, 2678846865] = true := ok1193_1949C_u4.down
private def ok1193_1951C_u4 : PLift (certOK3_u4 1193 [1951, 2400, 13801, 97426, 1158, 96, 2681592987] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1951_u4 : certOK3_u4 1193 [1951, 2400, 13801, 97426, 1158, 96, 2681592987] = true := ok1193_1951C_u4.down
private def ok1193_1973C_u4 : PLift (certOK3_u4 1193 [1973, 2389, 13648, 94206, 1158, 96, 2711800329] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1973_u4 : certOK3_u4 1193 [1973, 2389, 13648, 94206, 1158, 96, 2711800329] = true := ok1193_1973C_u4.down
private def ok1193_1979C_u4 : PLift (certOK3_u4 1193 [1979, 2386, 13606, 93353, 1158, 96, 2720038695] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1979_u4 : certOK3_u4 1193 [1979, 2386, 13606, 93353, 1158, 96, 2720038695] = true := ok1193_1979C_u4.down
private def ok1193_1987C_u4 : PLift (certOK3_u4 1193 [1987, 2382, 13552, 92231, 1158, 96, 2731023183] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1987_u4 : certOK3_u4 1193 [1987, 2382, 13552, 92231, 1158, 96, 2731023183] = true := ok1193_1987C_u4.down
private def ok1193_1993C_u4 : PLift (certOK3_u4 1193 [1993, 2379, 13511, 91401, 1158, 96, 2739261549] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1993_u4 : certOK3_u4 1193 [1993, 2379, 13511, 91401, 1158, 96, 2739261549] = true := ok1193_1993C_u4.down
private def ok1193_1997C_u4 : PLift (certOK3_u4 1193 [1997, 2377, 13484, 90854, 1158, 96, 2744753793] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1997_u4 : certOK3_u4 1193 [1997, 2377, 13484, 90854, 1158, 96, 2744753793] = true := ok1193_1997C_u4.down
private def ok1193_1999C_u4 : PLift (certOK3_u4 1193 [1999, 2376, 13470, 90581, 1158, 96, 2747499915] = true) := ⟨by decide +kernel⟩
private lemma ok1193_1999_u4 : certOK3_u4 1193 [1999, 2376, 13470, 90581, 1158, 96, 2747499915] = true := ok1193_1999C_u4.down
private def ok1193_2003C_u4 : PLift (certOK3_u4 1193 [2003, 2375, 13443, 90040, 1158, 96, 2752992159] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2003_u4 : certOK3_u4 1193 [2003, 2375, 13443, 90040, 1158, 96, 2752992159] = true := ok1193_2003C_u4.down
private def ok1193_2011C_u4 : PLift (certOK3_u4 1193 [2011, 2371, 13390, 88971, 1158, 96, 2763976647] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2011_u4 : certOK3_u4 1193 [2011, 2371, 13390, 88971, 1158, 96, 2763976647] = true := ok1193_2011C_u4.down
private def ok1193_2017C_u4 : PLift (certOK3_u4 1193 [2017, 2368, 13350, 88180, 1158, 96, 2772215013] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2017_u4 : certOK3_u4 1193 [2017, 2368, 13350, 88180, 1158, 96, 2772215013] = true := ok1193_2017C_u4.down
private def ok1193_2027C_u4 : PLift (certOK3_u4 1193 [2027, 2364, 13284, 86883, 1158, 96, 2785945623] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2027_u4 : certOK3_u4 1193 [2027, 2364, 13284, 86883, 1158, 96, 2785945623] = true := ok1193_2027C_u4.down
private def ok1193_2029C_u4 : PLift (certOK3_u4 1193 [2029, 2363, 13271, 86626, 1158, 96, 2788691745] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2029_u4 : certOK3_u4 1193 [2029, 2363, 13271, 86626, 1158, 96, 2788691745] = true := ok1193_2029C_u4.down
private def ok1193_2039C_u4 : PLift (certOK3_u4 1193 [2039, 2358, 13206, 85359, 1158, 96, 2802422355] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2039_u4 : certOK3_u4 1193 [2039, 2358, 13206, 85359, 1158, 96, 2802422355] = true := ok1193_2039C_u4.down
private def ok1193_2053C_u4 : PLift (certOK3_u4 1193 [2053, 2352, 13116, 83627, 1158, 96, 2821645209] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2053_u4 : certOK3_u4 1193 [2053, 2352, 13116, 83627, 1158, 96, 2821645209] = true := ok1193_2053C_u4.down
private def ok1193_2063C_u4 : PLift (certOK3_u4 1193 [2063, 2348, 13053, 82418, 1158, 96, 2835375819] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2063_u4 : certOK3_u4 1193 [2063, 2348, 13053, 82418, 1158, 96, 2835375819] = true := ok1193_2063C_u4.down
private def ok1193_2069C_u4 : PLift (certOK3_u4 1193 [2069, 2345, 13015, 81703, 1158, 96, 2843614185] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2069_u4 : certOK3_u4 1193 [2069, 2345, 13015, 81703, 1158, 96, 2843614185] = true := ok1193_2069C_u4.down
private def ok1193_2081C_u4 : PLift (certOK3_u4 1193 [2081, 2340, 12940, 80300, 1158, 96, 2860090917] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2081_u4 : certOK3_u4 1193 [2081, 2340, 12940, 80300, 1158, 96, 2860090917] = true := ok1193_2081C_u4.down
private def ok1193_2083C_u4 : PLift (certOK3_u4 1193 [2083, 2339, 12927, 80069, 1158, 96, 2862837039] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2083_u4 : certOK3_u4 1193 [2083, 2339, 12927, 80069, 1158, 96, 2862837039] = true := ok1193_2083C_u4.down
private def ok1193_2087C_u4 : PLift (certOK3_u4 1193 [2087, 2337, 12903, 79610, 1158, 96, 2868329283] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2087_u4 : certOK3_u4 1193 [2087, 2337, 12903, 79610, 1158, 96, 2868329283] = true := ok1193_2087C_u4.down
private def ok1193_2089C_u4 : PLift (certOK3_u4 1193 [2089, 2337, 12890, 79381, 1158, 96, 2871075405] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2089_u4 : certOK3_u4 1193 [2089, 2337, 12890, 79381, 1158, 96, 2871075405] = true := ok1193_2089C_u4.down
private def ok1193_2099C_u4 : PLift (certOK3_u4 1193 [2099, 2332, 12829, 78253, 1158, 96, 2884806015] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2099_u4 : certOK3_u4 1193 [2099, 2332, 12829, 78253, 1158, 96, 2884806015] = true := ok1193_2099C_u4.down
private def ok1193_2111C_u4 : PLift (certOK3_u4 1193 [2111, 2327, 12756, 76928, 1158, 96, 2901282747] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2111_u4 : certOK3_u4 1193 [2111, 2327, 12756, 76928, 1158, 96, 2901282747] = true := ok1193_2111C_u4.down
private def ok1193_2113C_u4 : PLift (certOK3_u4 1193 [2113, 2327, 12744, 76710, 1158, 96, 2904028869] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2113_u4 : certOK3_u4 1193 [2113, 2327, 12744, 76710, 1158, 96, 2904028869] = true := ok1193_2113C_u4.down
private def ok1193_2129C_u4 : PLift (certOK3_u4 1193 [2129, 2320, 12648, 74995, 1158, 96, 2925997845] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2129_u4 : certOK3_u4 1193 [2129, 2320, 12648, 74995, 1158, 96, 2925997845] = true := ok1193_2129C_u4.down
private def ok1193_2131C_u4 : PLift (certOK3_u4 1193 [2131, 2319, 12636, 74784, 1158, 96, 2928743967] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2131_u4 : certOK3_u4 1193 [2131, 2319, 12636, 74784, 1158, 96, 2928743967] = true := ok1193_2131C_u4.down
private def ok1193_2137C_u4 : PLift (certOK3_u4 1193 [2137, 2317, 12601, 74156, 1158, 96, 2936982333] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2137_u4 : certOK3_u4 1193 [2137, 2317, 12601, 74156, 1158, 96, 2936982333] = true := ok1193_2137C_u4.down
private def ok1193_2141C_u4 : PLift (certOK3_u4 1193 [2141, 2316, 12577, 73742, 1158, 96, 2942474577] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2141_u4 : certOK3_u4 1193 [2141, 2316, 12577, 73742, 1158, 96, 2942474577] = true := ok1193_2141C_u4.down
private def ok1193_2143C_u4 : PLift (certOK3_u4 1193 [2143, 2315, 12566, 73536, 1158, 96, 2945220699] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2143_u4 : certOK3_u4 1193 [2143, 2315, 12566, 73536, 1158, 96, 2945220699] = true := ok1193_2143C_u4.down
private def ok1193_2153C_u4 : PLift (certOK3_u4 1193 [2153, 2311, 12507, 72517, 1158, 96, 2958951309] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2153_u4 : certOK3_u4 1193 [2153, 2311, 12507, 72517, 1158, 96, 2958951309] = true := ok1193_2153C_u4.down
private def ok1193_2161C_u4 : PLift (certOK3_u4 1193 [2161, 2308, 12461, 71715, 1158, 96, 2969935797] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2161_u4 : certOK3_u4 1193 [2161, 2308, 12461, 71715, 1158, 96, 2969935797] = true := ok1193_2161C_u4.down
private def ok1193_2179C_u4 : PLift (certOK3_u4 1193 [2179, 2301, 12358, 69954, 1158, 96, 2994650895] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2179_u4 : certOK3_u4 1193 [2179, 2301, 12358, 69954, 1158, 96, 2994650895] = true := ok1193_2179C_u4.down
private def ok1193_2203C_u4 : PLift (certOK3_u4 1193 [2203, 2292, 12223, 67695, 1158, 96, 3027604359] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2203_u4 : certOK3_u4 1193 [2203, 2292, 12223, 67695, 1158, 96, 3027604359] = true := ok1193_2203C_u4.down
private def ok1193_2207C_u4 : PLift (certOK3_u4 1193 [2207, 2291, 12201, 67328, 1158, 96, 3033096603] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2207_u4 : certOK3_u4 1193 [2207, 2291, 12201, 67328, 1158, 96, 3033096603] = true := ok1193_2207C_u4.down
private def ok1193_2213C_u4 : PLift (certOK3_u4 1193 [2213, 2289, 12168, 66782, 1158, 96, 3041334969] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2213_u4 : certOK3_u4 1193 [2213, 2289, 12168, 66782, 1158, 96, 3041334969] = true := ok1193_2213C_u4.down
private def ok1193_2221C_u4 : PLift (certOK3_u4 1193 [2221, 2286, 12124, 66064, 1158, 96, 3052319457] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2221_u4 : certOK3_u4 1193 [2221, 2286, 12124, 66064, 1158, 96, 3052319457] = true := ok1193_2221C_u4.down
private def ok1193_2237C_u4 : PLift (certOK3_u4 1193 [2237, 2280, 12038, 64658, 1158, 96, 3074288433] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2237_u4 : certOK3_u4 1193 [2237, 2280, 12038, 64658, 1158, 96, 3074288433] = true := ok1193_2237C_u4.down
private def ok1193_2239C_u4 : PLift (certOK3_u4 1193 [2239, 2280, 12027, 64485, 1158, 96, 3077034555] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2239_u4 : certOK3_u4 1193 [2239, 2280, 12027, 64485, 1158, 96, 3077034555] = true := ok1193_2239C_u4.down
private def ok1193_2243C_u4 : PLift (certOK3_u4 1193 [2243, 2278, 12006, 64140, 1158, 96, 3082526799] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2243_u4 : certOK3_u4 1193 [2243, 2278, 12006, 64140, 1158, 96, 3082526799] = true := ok1193_2243C_u4.down
private def ok1193_2251C_u4 : PLift (certOK3_u4 1193 [2251, 2275, 11963, 63460, 1158, 96, 3093511287] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2251_u4 : certOK3_u4 1193 [2251, 2275, 11963, 63460, 1158, 96, 3093511287] = true := ok1193_2251C_u4.down
private def ok1193_2267C_u4 : PLift (certOK3_u4 1193 [2267, 2270, 11879, 62127, 1158, 96, 3115480263] = true) := ⟨by decide +kernel⟩
private lemma ok1193_2267_u4 : certOK3_u4 1193 [2267, 2270, 11879, 62127, 1158, 96, 3115480263] = true := ok1193_2267C_u4.down

private def window1193C_u4 : PLift (windowOK4_u4 1193 1195 2268 [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267] = true) := ⟨by decide +kernel⟩

private lemma chain1193_u4 : Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] (1193 + 2) 4 (10^21) := by
  refine linkG4_u4 window1193C_u4.down ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [boxG3_u4 ok1193_1201_u4, boxG3E_u4 ok1193_1213_u4 eq1193_1213_u4, boxG3_u4 ok1193_1217_u4, boxG3E_u4 ok1193_1223_u4 eq1193_1223_u4, boxG3_u4 ok1193_1229_u4, boxG3_u4 ok1193_1231_u4, boxG3_u4 ok1193_1237_u4, boxG3_u4 ok1193_1249_u4, boxG3_u4 ok1193_1259_u4, boxG3_u4 ok1193_1277_u4, boxG3_u4 ok1193_1279_u4, boxG3_u4 ok1193_1283_u4, boxG3_u4 ok1193_1289_u4, boxG3_u4 ok1193_1291_u4, boxG3_u4 ok1193_1297_u4, boxG3_u4 ok1193_1301_u4, boxG3_u4 ok1193_1303_u4, boxG3_u4 ok1193_1307_u4, boxG3_u4 ok1193_1319_u4, boxG3_u4 ok1193_1321_u4, boxG3_u4 ok1193_1327_u4, boxG3_u4 ok1193_1361_u4, boxG3_u4 ok1193_1367_u4, boxG3_u4 ok1193_1373_u4, boxG3_u4 ok1193_1381_u4, boxG3_u4 ok1193_1399_u4, boxG3_u4 ok1193_1409_u4, boxG3_u4 ok1193_1423_u4, boxG3_u4 ok1193_1427_u4, boxG3_u4 ok1193_1429_u4, boxG3_u4 ok1193_1433_u4, boxG3_u4 ok1193_1439_u4, boxG3_u4 ok1193_1447_u4, boxG3_u4 ok1193_1451_u4, boxG3_u4 ok1193_1453_u4, boxG3_u4 ok1193_1459_u4, boxG3_u4 ok1193_1471_u4, boxG3_u4 ok1193_1481_u4, boxG3_u4 ok1193_1483_u4, boxG3_u4 ok1193_1487_u4, boxG3_u4 ok1193_1489_u4, boxG3_u4 ok1193_1493_u4, boxG3_u4 ok1193_1499_u4, boxG3_u4 ok1193_1511_u4, boxG3_u4 ok1193_1523_u4, boxG3_u4 ok1193_1531_u4, boxG3_u4 ok1193_1543_u4, boxG3_u4 ok1193_1549_u4, boxG3_u4 ok1193_1553_u4, boxG3_u4 ok1193_1559_u4, boxG3_u4 ok1193_1567_u4, boxG3_u4 ok1193_1571_u4, boxG3_u4 ok1193_1579_u4, boxG3_u4 ok1193_1583_u4, boxG3_u4 ok1193_1597_u4, boxG3_u4 ok1193_1601_u4, boxG3_u4 ok1193_1607_u4, boxG3_u4 ok1193_1609_u4, boxG3_u4 ok1193_1613_u4, boxG3_u4 ok1193_1619_u4, boxG3_u4 ok1193_1621_u4, boxG3_u4 ok1193_1627_u4, boxG3_u4 ok1193_1637_u4, boxG3_u4 ok1193_1657_u4, boxG3_u4 ok1193_1663_u4, boxG3_u4 ok1193_1667_u4, boxG3_u4 ok1193_1669_u4, boxG3_u4 ok1193_1693_u4, boxG3_u4 ok1193_1697_u4, boxG3_u4 ok1193_1699_u4, boxG3_u4 ok1193_1709_u4, boxG3_u4 ok1193_1721_u4, boxG3_u4 ok1193_1723_u4, boxG3_u4 ok1193_1733_u4, boxG3_u4 ok1193_1741_u4, boxG3_u4 ok1193_1747_u4, boxG3_u4 ok1193_1753_u4, boxG3_u4 ok1193_1759_u4, boxG3_u4 ok1193_1777_u4, boxG3_u4 ok1193_1783_u4, boxG3_u4 ok1193_1787_u4, boxG3_u4 ok1193_1789_u4, boxG3_u4 ok1193_1801_u4, boxG3_u4 ok1193_1811_u4, boxG3_u4 ok1193_1823_u4, boxG3_u4 ok1193_1831_u4, boxG3_u4 ok1193_1847_u4, boxG3_u4 ok1193_1861_u4, boxG3_u4 ok1193_1867_u4, boxG3_u4 ok1193_1871_u4, boxG3_u4 ok1193_1873_u4, boxG3_u4 ok1193_1877_u4, boxG3_u4 ok1193_1879_u4, boxG3_u4 ok1193_1889_u4, boxG3_u4 ok1193_1901_u4, boxG3_u4 ok1193_1907_u4, boxG3_u4 ok1193_1913_u4, boxG3_u4 ok1193_1931_u4, boxG3_u4 ok1193_1933_u4, boxG3_u4 ok1193_1949_u4, boxG3_u4 ok1193_1951_u4, boxG3_u4 ok1193_1973_u4, boxG3_u4 ok1193_1979_u4, boxG3_u4 ok1193_1987_u4, boxG3_u4 ok1193_1993_u4, boxG3_u4 ok1193_1997_u4, boxG3_u4 ok1193_1999_u4, boxG3_u4 ok1193_2003_u4, boxG3_u4 ok1193_2011_u4, boxG3_u4 ok1193_2017_u4, boxG3_u4 ok1193_2027_u4, boxG3_u4 ok1193_2029_u4, boxG3_u4 ok1193_2039_u4, boxG3_u4 ok1193_2053_u4, boxG3_u4 ok1193_2063_u4, boxG3_u4 ok1193_2069_u4, boxG3_u4 ok1193_2081_u4, boxG3_u4 ok1193_2083_u4, boxG3_u4 ok1193_2087_u4, boxG3_u4 ok1193_2089_u4, boxG3_u4 ok1193_2099_u4, boxG3_u4 ok1193_2111_u4, boxG3_u4 ok1193_2113_u4, boxG3_u4 ok1193_2129_u4, boxG3_u4 ok1193_2131_u4, boxG3_u4 ok1193_2137_u4, boxG3_u4 ok1193_2141_u4, boxG3_u4 ok1193_2143_u4, boxG3_u4 ok1193_2153_u4, boxG3_u4 ok1193_2161_u4, boxG3_u4 ok1193_2179_u4, boxG3_u4 ok1193_2203_u4, boxG3_u4 ok1193_2207_u4, boxG3_u4 ok1193_2213_u4, boxG3_u4 ok1193_2221_u4, boxG3_u4 ok1193_2237_u4, boxG3_u4 ok1193_2239_u4, boxG3_u4 ok1193_2243_u4, boxG3_u4 ok1193_2251_u4, boxG3_u4 ok1193_2267_u4]


private def band_okC_u4 : PLift (bandOK_u4 1193 1201 [1193] = true) := ⟨by decide +kernel⟩

private lemma chains_u4 : ∀ q ∈ [1193], Closes_u4 [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(q,1,false)]
    (q + 2) 4 (10^21) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exacts [chain1193_u4]

end Erdos470Band1193

private theorem h_3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := Erdos470Band1193.bandG5_u4 Erdos470Band1193.band_okC_u4.down Erdos470Band1193.chains_u4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.main h_1 h_3
