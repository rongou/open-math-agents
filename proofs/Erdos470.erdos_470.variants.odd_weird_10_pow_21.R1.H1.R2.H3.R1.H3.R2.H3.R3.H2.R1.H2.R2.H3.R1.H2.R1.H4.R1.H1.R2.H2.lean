import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2
import Mathlib

namespace Erdos470Tail1303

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

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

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

private def divs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => p ^ (k + 1) :: powList p k

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def properDivsBase (pA e pB a : ℕ) : List ℕ :=
  let d1 := 1155 * pA ^ e * pB ^ a
  let raw := (powList pA e).flatMap fun x =>
    (powList pB a).flatMap fun y =>
      divs1155.map fun d => d * x * y
  sortDesc (raw.filter (· < d1))

private structure BoxSpec where
  pB : ℕ
  b2 : ℕ
  b3 : ℕ
  L_cut : ℕ
  N_range : ℕ
  S_min : ℕ
  excs : List (ℕ × ℕ × ℕ)

private def checkPair (pA : ℕ) (s : BoxSpec) (e a : ℕ) : Bool :=
  let L := properDivsBase pA e s.pB a
  let S := L.sum
  let d1 := 1155 * pA ^ e * s.pB ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE pA e * sigmaPE s.pB a) &&
  decide (s.L_cut ≤ d1) &&
  decide (s.S_min ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ s.L_cut) && decide (S - s.L_cut ≤ iv.2)) &&
  s.excs.all (fun ex => ivs.any (fun iv => decide (iv.1 ≤ ex.2.1) && decide (ex.2.2 ≤ iv.2))) &&
  (List.range s.N_range).all (fun k =>
    let t := 6 + 12 * k
    s.excs.any (fun ex => decide (t = ex.1)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def checkSpec (pA : ℕ) (s : BoxSpec) : Bool :=
  let nxt := s.pB + 2
  decide (11 < pA ∧ 1155 < s.pB) &&
  decide (pA < s.pB) &&
  decide (pA % 2 = 1) &&
  decide (s.pB % 2 = 1) &&
  decide (nxt ≤ s.b2) &&
  decide (nxt + 2 ≤ s.b3) &&
  decide (2304 * pA * s.pB * s.b2 * (s.b2 + 2) ≤ 2 * (pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1) * 1155) &&
  decide (2304 * pA * s.pB * nxt * s.b3 ≤ 2 * (pA - 1) * (s.pB - 1) * (nxt - 1) * (s.b3 - 1) * 1155) &&
  decide (nxt * nxt ≤ 2 * (nxt - 1) * (nxt - 1)) &&
  decide (LIMIT ≤ 1155 * pA ^ 3 * s.pB * nxt * (nxt + 2)) &&
  decide (LIMIT ≤ 1155 * pA * s.pB ^ 3 * nxt * (nxt + 2)) &&
  decide (LIMIT ≤ 1155 * pA ^ 2 * s.pB ^ 2 * nxt * (nxt + 2)) &&
  decide (0 < s.L_cut) &&
  decide (s.L_cut = 12 * s.N_range) &&
  decide (2 * s.L_cut + s.b2 * s.L_cut ≤ s.S_min + 1) &&
  decide (2 * s.L_cut + s.b3 * s.L_cut ≤ s.S_min + 1) &&
  s.excs.all (fun ex => decide (s.b2 ≤ ex.1) && decide (ex.2.1 + (s.b2 - 1) ≤ ex.1) && decide (ex.1 ≤ ex.2.2 + nxt)) &&
  [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair pA s q.1 q.2)

private lemma tail_ratio_bound {pA pB e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hpA : 2 ≤ pA) (hpB : 2 ≤ pB)
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE pA e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      ((pA - 1) * (pB - 1) * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * pA ^ e * pB ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * pA * pB * b2 * b3) := by
  have hA : sigmaPE pA e * (pA - 1) < pA ^ e * pA :=
    sigmaPE_mul_sub_lt_of_le hpA le_rfl e
  have hB : sigmaPE pB a1 * (pB - 1) < pB ^ a1 * pB :=
    sigmaPE_mul_sub_lt_of_le hpB le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE pA e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        ((pA - 1) * (pB - 1) * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE pA e * (pA - 1)) * (sigmaPE pB a1 * (pB - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((pA ^ e * pA) * (pB ^ a1 * pB)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * pA ^ e * pB ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * pA * pB * b2 * b3) := by ring

private lemma box_generic {pA : ℕ} {s : BoxSpec} (hspec : checkSpec pA s = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(pA,1,false),(s.pB,1,false)] (s.pB + 2) 2 (10^21) := by
  dsimp only [checkSpec] at hspec
  simp only [Bool.and_eq_true] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpA_gt_b, hpAB_b⟩, hpA_odd_b⟩, hpB_odd_b⟩, hb2_ge_b⟩, hb3_ge_b⟩,
    hb2_c_b⟩, hb3_c_b⟩, hsq_c_b⟩, he3_b⟩, ha3_b⟩, h22_b⟩, hLpos_b⟩, hL12_b⟩, hst2_b⟩, hst3_b⟩, hexcs_b⟩, hpairs_b⟩
  have ⟨hpA_gt, hpB_gt⟩ : 11 < pA ∧ 1155 < s.pB := of_decide_eq_true hpA_gt_b
  have hpAB : pA < s.pB := of_decide_eq_true hpAB_b
  have hpA_odd : Odd pA := Nat.odd_iff.mpr (of_decide_eq_true hpA_odd_b)
  have hpB_odd : Odd s.pB := Nat.odd_iff.mpr (of_decide_eq_true hpB_odd_b)
  have hb2_ge : s.pB + 2 ≤ s.b2 := of_decide_eq_true hb2_ge_b
  have hb3_ge : s.pB + 4 ≤ s.b3 := of_decide_eq_true hb3_ge_b
  have hb2_c : 2304 * pA * s.pB * s.b2 * (s.b2 + 2) ≤
      2 * (pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1) * 1155 := of_decide_eq_true hb2_c_b
  have hb3_c : 2304 * pA * s.pB * (s.pB + 2) * s.b3 ≤
      2 * (pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1) * 1155 := of_decide_eq_true hb3_c_b
  have hsq_c : (s.pB + 2) * (s.pB + 2) ≤ 2 * (s.pB + 2 - 1) * (s.pB + 2 - 1) := of_decide_eq_true hsq_c_b
  have he3_c : LIMIT ≤ 1155 * pA ^ 3 * s.pB * (s.pB + 2) * (s.pB + 2 + 2) := of_decide_eq_true he3_b
  have ha3_c : LIMIT ≤ 1155 * pA * s.pB ^ 3 * (s.pB + 2) * (s.pB + 2 + 2) := of_decide_eq_true ha3_b
  have h22_c : LIMIT ≤ 1155 * pA ^ 2 * s.pB ^ 2 * (s.pB + 2) * (s.pB + 2 + 2) := of_decide_eq_true h22_b
  have hLpos : 0 < s.L_cut := of_decide_eq_true hLpos_b
  have hL12 : s.L_cut = 12 * s.N_range := of_decide_eq_true hL12_b
  have hst2_c : 2 * s.L_cut + s.b2 * s.L_cut ≤ s.S_min + 1 := of_decide_eq_true hst2_b
  have hst3_c : 2 * s.L_cut + s.b3 * s.L_cut ≤ s.S_min + 1 := of_decide_eq_true hst3_b
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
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
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_nxt, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE pA e * (sigmaPE s.pB a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by omega : 0 < pA) e
    have h2 := pow_pos (by omega : 0 < s.pB) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : s.pB + 4 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < s.b2 := by
    by_contra hge
    have hlt := tail_ratio_bound (pA := pA) (pB := s.pB) (e := e) (a1 := a1)
      (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (b2 := s.b2) (b3 := s.b2 + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    set n0 := 1155 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3
    set s0 := 2304 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3
    have hb2_c' : 2304 * pA * s.pB * s.b2 * (s.b2 + 2) ≤
        2 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155 := by
      calc 2304 * pA * s.pB * s.b2 * (s.b2 + 2)
          ≤ 2 * (pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1) * 1155 := hb2_c
        _ = 2 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155 := by ring
    have hfin : s0 * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155) <
        (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155) := by
      calc s0 * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155)
          = s0 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155 := by ring
        _ < n0 * (2304 * pA * s.pB * s.b2 * (s.b2 + 2)) := hlt
        _ ≤ n0 * (2 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155) :=
            Nat.mul_le_mul_left _ hb2_c'
        _ = (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 1155) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp3_lt : p3 < s.b3 := by
    by_contra hge
    have hlt := tail_ratio_bound (pA := pA) (pB := s.pB) (e := e) (a1 := a1)
      (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (b2 := s.pB + 2) (b3 := s.b3)
      (by omega) (by omega) (by omega) (by omega) hp2_nxt (by omega)
    set n0 := 1155 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3
    set s0 := 2304 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3
    have hb3_c' : 2304 * pA * s.pB * (s.pB + 2) * s.b3 ≤
        2 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155 := by
      calc 2304 * pA * s.pB * (s.pB + 2) * s.b3
          ≤ 2 * (pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1) * 1155 := hb3_c
        _ = 2 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155 := by ring
    have hfin : s0 * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155) <
        (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155) := by
      calc s0 * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155)
          = s0 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155 := by ring
        _ < n0 * (2304 * pA * s.pB * (s.pB + 2) * s.b3) := hlt
        _ ≤ n0 * (2 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155) :=
            Nat.mul_le_mul_left _ hb3_c'
        _ = (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 1155) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
    have hq2 : sigmaPE p2 a2 * (s.pB + 2 - 1) < p2 ^ a2 * (s.pB + 2) :=
      sigmaPE_mul_sub_lt_of_le (by omega) hp2_nxt a2
    have hq3 : sigmaPE p3 a3 * (s.pB + 2 - 1) < p3 ^ a3 * (s.pB + 2) :=
      sigmaPE_mul_sub_lt_of_le (by omega) (by omega) a3
    have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
    have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * ((s.pB + 2 - 1) * (s.pB + 2 - 1)) <
        (p2 ^ a2 * p3 ^ a3) * ((s.pB + 2) * (s.pB + 2)) := by
      calc (sigmaPE p2 a2 * sigmaPE p3 a3) * ((s.pB + 2 - 1) * (s.pB + 2 - 1))
          = (sigmaPE p2 a2 * (s.pB + 2 - 1)) * (sigmaPE p3 a3 * (s.pB + 2 - 1)) := by ring
        _ < (p2 ^ a2 * (s.pB + 2)) * (p3 ^ a3 * (s.pB + 2)) := hm
        _ = (p2 ^ a2 * p3 ^ a3) * ((s.pB + 2) * (s.pB + 2)) := by ring
    have hsq_c' : (s.pB + 2) * (s.pB + 2) ≤ 2 * ((s.pB + 2 - 1) * (s.pB + 2 - 1)) := by
      calc (s.pB + 2) * (s.pB + 2)
          ≤ 2 * (s.pB + 2 - 1) * (s.pB + 2 - 1) := hsq_c
        _ = 2 * ((s.pB + 2 - 1) * (s.pB + 2 - 1)) := by ring
    have h2 : (p2 ^ a2 * p3 ^ a3) * ((s.pB + 2) * (s.pB + 2)) ≤
        (2 * (p2 ^ a2 * p3 ^ a3)) * ((s.pB + 2 - 1) * (s.pB + 2 - 1)) := by
      calc (p2 ^ a2 * p3 ^ a3) * ((s.pB + 2) * (s.pB + 2))
          ≤ (p2 ^ a2 * p3 ^ a3) * (2 * ((s.pB + 2 - 1) * (s.pB + 2 - 1))) :=
            Nat.mul_le_mul_left _ hsq_c'
        _ = (2 * (p2 ^ a2 * p3 ^ a3)) * ((s.pB + 2 - 1) * (s.pB + 2 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : pA ≤ pA ^ e := by simpa using Nat.pow_le_pow_right (by omega : 0 < pA) he_lo
  have hB_le_pow : s.pB ≤ s.pB ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < s.pB) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : pA ^ 3 ≤ pA ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 1155 * pA ^ 3 * s.pB * (s.pB + 2) * (s.pB + 2 + 2) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_nxt hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : s.pB ^ 3 ≤ s.pB ^ a1 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 1155 * pA * s.pB ^ 3 * (s.pB + 2) * (s.pB + 2 + 2) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_nxt hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * pA ^ 2 * s.pB ^ 2 * (s.pB + 2) * (s.pB + 2 + 2) ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * pA ^ 2 * s.pB ^ 2))
        (le_trans hp2_nxt hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow hpA_odd)).mul
        (Odd.pow hpB_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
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
  have hck := List.all_eq_true.mp hpairs_b (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := properDivsBase pA e s.pB a1
  set S0 := L0.sum
  set d1 := 1155 * pA ^ e * s.pB ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hmid_all⟩, hsmall_all⟩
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
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE pA e * sigmaPE s.pB a1 := of_decide_eq_true hsig_b
  have hd1_ge : s.L_cut ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : s.S_min ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, s.L_cut ≤ t → t ≤ (∑ d ∈ A0, d) - s.L_cut → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ s.L_cut := of_decide_eq_true hcond.1
    have hhi : S0 - s.L_cut ≤ iv.2 := of_decide_eq_true hcond.2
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
  have hndvd_d1 : ∀ p, p.Prime → s.pB + 2 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_nxt
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : s.L_cut ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hp2L : p2 * s.L_cut ≤ s.b2 * s.L_cut := Nat.mul_le_mul_right s.L_cut (le_of_lt hp2_lt)
      have hstep2 : 2 * s.L_cut + p2 * s.L_cut ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym hLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : s.S_min ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hp3L : p3 * s.L_cut ≤ s.b3 * s.L_cut := Nat.mul_le_mul_right s.L_cut (le_of_lt hp3_lt)
      have hstep3 : 2 * s.L_cut + p3 * s.L_cut ≤ (∑ d ∈ A1, d) + 1 := by omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym hLpos (by omega) hndvd_A1_p3 hstep3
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
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - s.L_cut := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS, hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range s.N_range := List.mem_range.mpr (by clear * - hDel_big hDel_mod12 hL12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · obtain ⟨ex, hex_mem, hex_eq⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = ex.1 := of_decide_eq_true hex_eq
        have hex_ok := List.all_eq_true.mp hexcs_b ex hex_mem
        simp only [Bool.and_eq_true] at hex_ok
        have hex_b2 : s.b2 ≤ ex.1 := of_decide_eq_true hex_ok.1.1
        have hex_lo : ex.2.1 + (s.b2 - 1) ≤ ex.1 := of_decide_eq_true hex_ok.1.2
        have hex_hi : ex.1 ≤ ex.2.2 + (s.pB + 2) := of_decide_eq_true hex_ok.2
        have hmid_ex := List.all_eq_true.mp hmid_all ex hex_mem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_ex
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ ex.2.1 := of_decide_eq_true hcond.1
        have hhi : ex.2.2 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : ex.2.1 ≤ Δ - p2 := by omega
        have hrem_hi : Δ - p2 ≤ ex.2.2 := by omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have hd1_ge2 : 2 ≤ d1 := by
            have h1 : 1 ≤ pA ^ e := Nat.one_le_pow e pA (by omega)
            have h2 : 1 ≤ s.pB ^ a1 := Nat.one_le_pow a1 s.pB (by omega)
            have h3 : 1155 * 1 * 1 ≤ 1155 * pA ^ e * s.pB ^ a1 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h1) h2
            rw [hd1_def]; omega
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ hd1_ge2
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih


private lemma tail_close_gt (Q : ℕ) (hQ : 2 ≤ Q)
    (hQ_bound : 2304 * 1303 * Q * (Q + 2) * (Q + 4) ≤
      2 * (1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1) * 1155) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] Q 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n _hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_Q, _, hp1_p, _, ha1_pos, hp12, _, hp2_p, _, ha2_pos, hp23, _, hp3_p, _, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1303 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1303 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1303 e * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1303 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1303 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1303) e
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hA : sigmaPE 1303 e * (1303 - 1) < 1303 ^ e * 1303 :=
    sigmaPE_mul_sub_lt_of_le (by decide) le_rfl e
  have h1 : sigmaPE p1 a1 * (Q - 1) < p1 ^ a1 * Q :=
    sigmaPE_mul_sub_lt_of_le hQ hp1_Q a1
  have h2 : sigmaPE p2 a2 * (Q + 2 - 1) < p2 ^ a2 * (Q + 2) :=
    sigmaPE_mul_sub_lt_of_le (by omega) (by omega) a2
  have h3 : sigmaPE p3 a3 * (Q + 4 - 1) < p3 ^ a3 * (Q + 4) :=
    sigmaPE_mul_sub_lt_of_le (by omega) (by omega) a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA h1) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  set n0 := 1155 * 1303 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s0 := 2304 * sigmaPE 1303 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hlt : s0 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155) <
      n0 * (2304 * 1303 * Q * (Q + 2) * (Q + 4)) := by
    calc s0 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155)
        = (2304 * 1155) * ((((sigmaPE 1303 e * (1303 - 1)) * (sigmaPE p1 a1 * (Q - 1))) *
            (sigmaPE p2 a2 * (Q + 2 - 1))) * (sigmaPE p3 a3 * (Q + 4 - 1))) := by dsimp only [s0]; ring
      _ < (2304 * 1155) * ((((1303 ^ e * 1303) * (p1 ^ a1 * Q)) *
            (p2 ^ a2 * (Q + 2))) * (p3 ^ a3 * (Q + 4))) := hmul
      _ = n0 * (2304 * 1303 * Q * (Q + 2) * (Q + 4)) := by dsimp only [n0]; ring
  have hQ_bound' : 2304 * 1303 * Q * (Q + 2) * (Q + 4) ≤
      2 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155) := by
    calc 2304 * 1303 * Q * (Q + 2) * (Q + 4)
        ≤ 2 * (1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1) * 1155 := hQ_bound
      _ = 2 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155) := by ring
  have hfin : s0 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155) <
      (2 * n0) * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155) := by
    calc s0 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155)
        < n0 * (2304 * 1303 * Q * (Q + 2) * (Q + 4)) := hlt
      _ ≤ n0 * (2 * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155)) :=
          Nat.mul_le_mul_left _ hQ_bound'
      _ = (2 * n0) * (((1303 - 1) * (Q - 1) * (Q + 2 - 1) * (Q + 4 - 1)) * 1155) := by ring
  have hcontra := Nat.lt_of_mul_lt_mul_right hfin
  rw [hsig_eq, hn_eq] at hAb_div
  omega

private def specs0 : List BoxSpec := [
  ⟨1373, 1811, 2654, 3840, 320, 2061750639, []⟩,
  ⟨1381, 1804, 2596, 3852, 321, 2073746247, [(3834, 2031, 2451)]⟩,
  ⟨1399, 1789, 2477, 3864, 322, 2100736365, []⟩,
  ⟨1409, 1781, 2416, 3876, 323, 2115730875, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs0_ok : specs0.all (checkSpec 1303) = true := by
  decide +kernel

private def specs1 : List BoxSpec := [
  ⟨1423, 1770, 2337, 3888, 324, 2136723189, []⟩,
  ⟨1427, 1767, 2316, 3888, 324, 2142720993, [(3882, 2116, 2453)]⟩,
  ⟨1429, 1765, 2305, 3900, 325, 2145719895, [(3882, 2118, 2451)]⟩,
  ⟨1433, 1762, 2285, 3900, 325, 2151717699, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs1_ok : specs1.all (checkSpec 1303) = true := by
  decide +kernel

private def specs2 : List BoxSpec := [
  ⟨1439, 1758, 2255, 3900, 325, 2160714405, [(3894, 2137, 2453)]⟩,
  ⟨1447, 1752, 2217, 3912, 326, 2172710013, []⟩,
  ⟨1451, 1749, 2198, 3912, 326, 2178707817, [(3906, 2158, 2453)]⟩,
  ⟨1453, 1747, 2189, 3912, 326, 2181706719, [(3906, 2160, 2451)]⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs2_ok : specs2.all (checkSpec 1303) = true := by
  decide +kernel

private def specs3 : List BoxSpec := [
  ⟨1459, 1743, 2162, 1164, 97, 2190703425, []⟩,
  ⟨1471, 1735, 2111, 1164, 97, 2208696837, []⟩,
  ⟨1481, 1728, 2071, 1164, 97, 2223691347, []⟩,
  ⟨1483, 1726, 2063, 1164, 97, 2226690249, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs3_ok : specs3.all (checkSpec 1303) = true := by
  decide +kernel

private def specs4 : List BoxSpec := [
  ⟨1487, 1724, 2048, 1164, 97, 2232688053, []⟩,
  ⟨1489, 1722, 2041, 1164, 97, 2235686955, []⟩,
  ⟨1493, 1720, 2026, 1164, 97, 2241684759, []⟩,
  ⟨1499, 1716, 2004, 1164, 97, 2250681465, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs4_ok : specs4.all (checkSpec 1303) = true := by
  decide +kernel

private def specs5 : List BoxSpec := [
  ⟨1511, 1708, 1962, 1164, 97, 2268674877, []⟩,
  ⟨1523, 1700, 1923, 1164, 97, 2286668289, []⟩,
  ⟨1531, 1695, 1898, 1164, 97, 2298663897, []⟩,
  ⟨1543, 1688, 1862, 1164, 97, 2316657309, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs5_ok : specs5.all (checkSpec 1303) = true := by
  decide +kernel

private def specs6 : List BoxSpec := [
  ⟨1549, 1685, 1845, 1164, 97, 2325654015, []⟩,
  ⟨1553, 1682, 1834, 1164, 97, 2331651819, []⟩,
  ⟨1559, 1679, 1817, 1164, 97, 2340648525, []⟩,
  ⟨1567, 1674, 1796, 1164, 97, 2352644133, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs6_ok : specs6.all (checkSpec 1303) = true := by
  decide +kernel

private def specs7 : List BoxSpec := [
  ⟨1571, 1672, 1786, 1164, 97, 2358641937, []⟩,
  ⟨1579, 1667, 1765, 1164, 97, 2370637545, []⟩,
  ⟨1583, 1665, 1755, 1164, 97, 2376635349, []⟩,
  ⟨1597, 1657, 1722, 1164, 97, 2397627663, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs7_ok : specs7.all (checkSpec 1303) = true := by
  decide +kernel

private def specs8 : List BoxSpec := [
  ⟨1601, 1655, 1713, 1164, 97, 2403625467, []⟩,
  ⟨1607, 1652, 1699, 1164, 97, 2412622173, []⟩,
  ⟨1609, 1651, 1695, 1164, 97, 2415621075, []⟩,
  ⟨1613, 1649, 1686, 1164, 97, 2421618879, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs8_ok : specs8.all (checkSpec 1303) = true := by
  decide +kernel

private def specs9 : List BoxSpec := [
  ⟨1619, 1646, 1673, 1164, 97, 2430615585, []⟩,
  ⟨1621, 1645, 1669, 1164, 97, 2433614487, []⟩,
  ⟨1627, 1642, 1656, 1164, 97, 2442611193, []⟩
]

set_option maxHeartbeats 8000000 in
private lemma specs9_ok : specs9.all (checkSpec 1303) = true := by
  decide +kernel

private def specs : List BoxSpec := specs0 ++ specs1 ++ specs2 ++ specs3 ++ specs4 ++ specs5 ++ specs6 ++ specs7 ++ specs8 ++ specs9

private lemma all_specs_ok : specs.all (checkSpec 1303) = true := by
  simp only [specs, List.all_append, Bool.and_eq_true, specs0_ok, specs1_ok, specs2_ok, specs3_ok, specs4_ok, specs5_ok, specs6_ok, specs7_ok, specs8_ok, specs9_ok, and_self]

set_option maxHeartbeats 8000000 in
private lemma primes_covered :
    (List.range 134).all (fun k =>
      let q := 1369 + 2 * k
      !(decide (Nat.Prime q)) || specs.any (fun s => decide (s.pB = q))) = true := by
  decide +kernel

lemma close_tail : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] 1369 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest_ys⟩ := hys
  by_cases hbig : 1637 ≤ q
  · exact tail_close_gt 1637 (by decide) (by decide) xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest_ys⟩, rfl⟩ hpp
  obtain ⟨m, hm⟩ := hqodd
  set k := (q - 1369) / 2
  have hk_lt : k < 134 := by omega
  have hq_eq : 1369 + 2 * k = q := by omega
  have hcov := List.all_eq_true.mp primes_covered k (List.mem_range.mpr hk_lt)
  dsimp only at hcov
  rw [hq_eq] at hcov
  rcases Bool.or_eq_true_iff.mp hcov with hnp | hmem
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnp
    exact False.elim (hnp hqp)
  · obtain ⟨s, hs_mem, hs_eq⟩ := List.any_eq_true.mp hmem
    have hspB : s.pB = q := of_decide_eq_true hs_eq
    have hspec : checkSpec 1303 s = true := List.all_eq_true.mp all_specs_ok s hs_mem
    have hbox := box_generic hspec
    rw [hspB] at hbox
    have hR : (fun (sl : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ sl.1 = x.1 ∧ sl.2.1 ≤ x.2 ∧ (sl.2.2 = true → sl.2.1 = x.2)) (q, 1, false) (q, a) :=
      ⟨hqp, rfl, ha, by intro h; cases h⟩
    have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
        (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
      rw [List.append_assoc]; exact hpp
    have key := hbox (xs ++ [(q, a)]) [y2, y3] ⟨forall₂_snoc hxs hR, hrest_ys, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

end Erdos470Tail1303

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2.H2 :=
  Erdos470Tail1303.close_tail
