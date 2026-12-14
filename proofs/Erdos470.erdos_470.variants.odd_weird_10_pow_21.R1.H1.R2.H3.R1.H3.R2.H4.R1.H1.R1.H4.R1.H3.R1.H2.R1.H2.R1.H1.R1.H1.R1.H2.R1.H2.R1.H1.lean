import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Leaf Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1:
the link for prefix 3^2*5*7*337^a. The premises cover every case except first new prime 347 and second
prime 367, 373 or 379 (with 337^1, third prime below 993, 951, 915). Those cases are closed by a kernel-checked
search over the last primes (abundance and size caps, prune at a non-deficient proper divisor). The last prime is
handled symbolically: its abundance gap must be a subset sum of the smaller divisors, which is read off interval
lists carried from the prefix divisors (each new prime p adds p times the previous lists).
The divisor-sum lemmas, the subset-sum interval method and the complement lemma follow the box-method files of
`bdolan02` (PRs 235310 and 235023); the search engine and glue lemmas extend worker s165's engine.
-/

namespace Erdos470S169L337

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




/- ### Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_mul {N : ℕ} {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) {m : ℕ}
    (hm : m ≠ 0) : ValidIvs (N * m).divisors ivs := by
  by_cases hN0 : N = 0
  · rw [hN0, zero_mul]; rw [hN0] at hv; exact hv
  · exact validIvs_sub (Nat.divisors_subset_of_dvd (mul_ne_zero hN0 hm) (dvd_mul_right N m)) hv

/- ### Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ivs ws ws', g fs N S start U ivs ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ValidIvs N.divisors ivs → Ext fs start U k

private def leafG : Fn := fun fs N S _ _ _ ws => leafF fs N S ws

private lemma leaf_sound : Sound leafG 0 := by
  intro fs N S start U ivs ws ws' h hN hS hpos _ _ _ ys _ _ hlen hpr hpw hlt hW hD
  simp only [leafG] at h
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def shiftIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (iv2 : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ivs0.filter (fun iv => decide (iv.1 + p ≤ iv.2 + 1))).map (fun iv => (iv.1 + p * iv2.1, iv.2 + p * iv2.2))

private def minkIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (ivs2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ivs2.filter (fun iv2 => decide (iv2.1 ≤ iv2.2))).foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) ivs0

private lemma validIvs_mink_one {A B C : Finset ℕ} {p a1 b1 a2 b2 : ℕ} (hp : 0 < p) (hw : a1 + p ≤ b1 + 1)
    (hA : ∀ t, a1 ≤ t → t ≤ b1 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hB : ∀ t, a2 ≤ t → t ≤ b2 → ∃ T ⊆ B, ∑ d ∈ T, d = t) (hle : a2 ≤ b2)
    (hAC : A ⊆ C) (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) :
    ∀ t, a1 + p * a2 ≤ t → t ≤ b1 + p * b2 → ∃ T ⊆ C, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ : ∃ x y, t = x + p * y ∧ a1 ≤ x ∧ x ≤ b1 ∧ a2 ≤ y ∧ y ≤ b2 := by
    have hdm := Nat.div_add_mod (t - a1) p
    have hmod := Nat.mod_lt (t - a1) hp
    have hc2 : p * a2 = a2 * p := Nat.mul_comm _ _
    by_cases hc : (t - a1) / p ≤ b2
    · refine ⟨a1 + (t - a1) % p, (t - a1) / p, by omega, by omega, by omega, ?_, hc⟩
      rw [Nat.le_div_iff_mul_le hp]
      omega
    · have hc' : (b2 + 1) * p ≤ t - a1 := (Nat.le_div_iff_mul_le hp).mp (by omega)
      have hc3 : (b2 + 1) * p = p * b2 + p := by ring
      exact ⟨t - p * b2, b2, by omega, by omega, by omega, hle, le_rfl⟩
  obtain ⟨T1, hT1, hs1⟩ := hA x hx1 hx2
  obtain ⟨T2, hT2, hs2⟩ := hB y hy1 hy2
  refine ⟨T1 ∪ T2.image (fun d => p * d), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hAC (hT1 hz)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact hBC b (hT2 hb)
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, hs1, hs2]
    · exact hxy.symm
    · intro u _ v _ huv
      exact Nat.eq_of_mul_eq_mul_left hp huv
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz2
      exact hdisj z (hT1 hz1) b (hT2 hb) hbz.symm

private lemma validIvs_mink {A B C : Finset ℕ} {p : ℕ} (hp : 0 < p) (hAC : A ⊆ C)
    (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) {ivs0 ivs2 : List (ℕ × ℕ)}
    (hA : ValidIvs A ivs0) (hB : ValidIvs B ivs2) : ValidIvs C (minkIvs ivs0 p ivs2) := by
  unfold minkIvs
  have key : ∀ (l acc : List (ℕ × ℕ)), (∀ iv2 ∈ l, iv2.1 ≤ iv2.2 ∧ iv2 ∈ ivs2) → ValidIvs C acc →
      ValidIvs C (l.foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons iv2 l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply validIvs_mergeIvs hacc
      obtain ⟨hle, hmem⟩ := hl iv2 (by simp)
      intro j hj t ht1 ht2
      simp only [shiftIvs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨iv, ⟨hiv, hw⟩, rfl⟩ := hj
      exact validIvs_mink_one hp hw (hA iv hiv) (hB iv2 hmem) hle hAC hBC hdisj t ht1 ht2
  exact key _ ivs0 (fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩) (validIvs_sub hAC hA)

private lemma validIvs_step {N p e : ℕ} {ivs cur : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N)
    (hN0 : N ≠ 0) (hv : ValidIvs N.divisors ivs) (hc : ValidIvs (N * p ^ e).divisors cur) :
    ValidIvs (N * p ^ (e + 1)).divisors (minkIvs ivs p cur) := by
  have hne : N * p ^ (e + 1) ≠ 0 := mul_ne_zero hN0 (pow_ne_zero _ hpP.ne_zero)
  apply validIvs_mink hpP.pos _ _ _ hv hc
  · exact Nat.divisors_subset_of_dvd hne (dvd_mul_right N _)
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    have h1 : N * p ^ (e + 1) = p * (N * p ^ e) := by ring
    rw [h1]
    exact Nat.mul_dvd_mul_left p hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, e, cur, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => none
      | some ws' => loopE g fs N S k p ivs f (e + 1) (minkIvs ivs p cur) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f e cur ws ws', 1 ≤ e → (p.Prime → ¬ p ∣ N → ValidIvs (N * p ^ (e - 1)).divisors cur) →
    loopE g fs N S k p ivs f e cur ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e cur ws ws' _ _ h; simp [loopE] at h
  | succ f ih =>
    intro e cur ws ws' he hcur h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      have hpP : p.Prime := hpr (p, a) (by simp)
      obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
      have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
      have hN0 : N ≠ 0 := (hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)).ne'
      have hndvd : ¬ p ∣ N := by
        intro hd
        rw [hN] at hd
        unfold pp at hd
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpP)).mp hd
        obtain ⟨⟨q, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
        have hxp := hfpr (q, e2) hx
        have h1 := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp (hpP.dvd_of_dvd_pow hdz)
        have h2 := hcross (q, e2) hx (p, a) (by simp)
        simp only at h2 h1
        omega
      have hcur' : ValidIvs (N * p ^ e).divisors (minkIvs ivs p cur) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        exact validIvs_step hpP hndvd hN0 hv (by simpa using hcur hpP hndvd)
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega) hcur'
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) (minkIvs ivs p cur) ws'' ws' (by omega) (fun _ _ => by simpa using hcur') h a ys hlt' hF hlen hpr hpw hlt hW hD

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if hasDiv p p 3 then loopP g fs N S k U ivs f (p + 2) ws
    else match loopE g fs N S k p ivs 64 1 ivs ws with
      | none => none
      | some ws' => loopP g fs N S k U ivs f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U ivs f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hd : hasDiv p p 3 = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact hasDiv_spec hqp _ _ (by norm_num) hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p ivs 64 1 ivs ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

/- ### Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

private lemma stop_false {fs : List (ℕ × ℕ)} {N S U k p q a : ℕ} {ys : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hp3 : 3 ≤ p)
    (hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2) (hlen' : ys.length = k)
    (hU : U = 0 ∨ ∀ x ∈ ((q, a) :: ys).head?, x.1 < U)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ (q, a) :: ys) < 10 ^ 21) (hW : (pp (fs ++ (q, a) :: ys)).Weird)
    (hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
      10 ^ 21 ≤ N * p ^ (k + 1)) : False := by
  have hpq : p ≤ q := (hall (q, a) (by simp)).1
  have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
  rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
  · rcases hU with h0 | hU
    · exact hU0 h0
    · have h4 := hU (q, a) (by simp)
      simp only at h4
      omega
  · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
    have hab := two_lt_sigma hnpos hW
    rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
    have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
    rw [List.length_cons, hlen'] at hr
    have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
    have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
        2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
      calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
          = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
        _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
        _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
        _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
        _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
    have h5 := Nat.le_of_mul_le_mul_right h4 hpow
    omega
  · have h1 := tail_size ((q, a) :: ys) hall
    rw [List.length_cons, hlen'] at h1
    have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
    omega

private lemma prune_ext {fs : List (ℕ × ℕ)} {N S start U k : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (hNS : 2 * N ≤ S) : Ext fs start U (k + 1) := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨_, h2q, _, _, ha, _⟩ := hF0
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hyspos : 0 < pp ys := pp_pos ys (fun x hx => (hpr x (by simp [hx])).pos)
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hm : 2 ≤ q ^ a * pp ys := by
    have : q ^ a ≤ q ^ a * pp ys := Nat.le_mul_of_pos_right _ hyspos
    omega
  have hmem : N ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right N _, ?_⟩
    have : N * 2 ≤ N * (q ^ a * pp ys) := Nat.mul_le_mul_left _ hm
    omega
  have hdef : ∑ d ∈ N.properDivisors, d < N := hD N hmem
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hfpr hfpw
  have hsplit : ∑ d ∈ N.divisors, d = (∑ d ∈ N.properDivisors, d) + N := by
    rw [← Nat.insert_self_properDivisors hNpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private def findLo : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | iv :: rest, x => if iv.1 ≤ x ∧ x ≤ iv.2 then some iv.1 else findLo rest x

private lemma findLo_spec : ∀ {ivs : List (ℕ × ℕ)} {x a : ℕ}, findLo ivs x = some a →
    ∃ b, (a, b) ∈ ivs ∧ a ≤ x ∧ x ≤ b
  | [], _, _, h => by simp [findLo] at h
  | iv :: rest, x, a, h => by
    simp only [findLo] at h
    split_ifs at h with h1
    · obtain rfl := Option.some_inj.mp h
      exact ⟨iv.2, by simp, h1.1, h1.2⟩
    · obtain ⟨b, hb, h2⟩ := findLo_spec h
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private def walk (q S : ℕ) (ivs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, P, δ =>
    if 10 ^ 21 ≤ P * q then true
    else if q * δ ≤ S then covd ivs (S - q * δ)
    else walk q S ivs f (P * q) (q * δ - S)

private lemma lp_core {fs : List (ℕ × ℕ)} {N S q a : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hv : ValidIvs N.divisors ivs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ [(q, a)]) < 10 ^ 21) (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) :
    ∀ f P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P →
      walk q S ivs f P δ = true → False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hq2 := hqp.two_le
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∀ c, ∑ d ∈ (N * q ^ c).divisors, d = S * sigmaPE q c := by
    intro c
    have h1 := sigma_pp (fs ++ [(q, c)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one] at h1
    exact h1
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  rw [hn] at hlt hW hD
  have hnpos : 0 < N * q ^ a := Nat.mul_pos hNpos (pow_pos (by omega) a)
  have hab0 := two_lt_sigma hnpos hW
  have hab : 2 * (N * q ^ a) < S * sigmaPE q a := by rw [← hsig a]; exact hab0
  have hdef : ∀ c, c < a → S * sigmaPE q c < 2 * (N * q ^ c) := by
    intro c hc
    have hmem : N * q ^ c ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow q hc.le), ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq2 hc) hNpos
    have h1 : ∑ d ∈ (N * q ^ c).properDivisors, d < N * q ^ c := hD _ hmem
    have hcpos : 0 < N * q ^ c := Nat.mul_pos hNpos (pow_pos (by omega) c)
    have hsplit : ∑ d ∈ (N * q ^ c).divisors, d = (∑ d ∈ (N * q ^ c).properDivisors, d) + N * q ^ c := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig c] at hsplit
    omega
  have hcovF : ∀ x, (∃ T ⊆ N.divisors, ∑ d ∈ T, d = x) →
      S * sigmaPE q a = 2 * (N * q ^ a) + x → False := by
    intro x ⟨T, hT, hTs⟩ heq
    apply hW.2
    refine pseudoperfect_of_complement hnpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := Nat.mem_divisors.mp (hT hd)
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.dvd.mul_right hdN.1 _, ?_⟩
      have hle := Nat.le_of_dvd hNpos hdN.1
      have : N < N * q ^ a := lt_mul_of_one_lt_right hNpos (Nat.one_lt_pow ha.ne' (by omega))
      omega
    · rw [hsig a, hTs]; omega
  have hstep : ∀ P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P → q * δ ≤ S →
      (∃ T ⊆ N.divisors, ∑ d ∈ T, d = S - q * δ) → False := by
    intro P δ b hb hP hδ hle hc
    have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
    have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
    have hEq : S * sigmaPE q (b + 1) = 2 * (P * q) + (S - q * δ) := by rw [hs1]; omega
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    rw [hPq] at hEq
    rcases Nat.lt_or_ge (b + 1) a with hlt' | hge
    · have := hdef (b + 1) hlt'
      omega
    · have hb1 : b + 1 = a := by omega
      subst hb1
      exact hcovF _ hc hEq
  intro f
  induction f with
  | zero => intro P δ b _ _ _ h; simp [walk] at h
  | succ f ih =>
    intro P δ b hb hP hδ h
    simp only [walk] at h
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    split_ifs at h with h1 h2
    · have : N * q ^ (b + 1) ≤ N * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
      omega
    · exact hstep P δ b hb hP hδ h2 (covd_spec hv h)
    · have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
      have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
      have hb1 : b + 1 < a := by
        by_contra hc
        have hba : b + 1 = a := by omega
        subst hba
        rw [hs1] at hab
        rw [hPq] at hm
        omega
      refine ih (P * q) (q * δ - S) (b + 1) hb1 hPq ?_ h
      rw [hs1]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if hasDiv p p 3 then lpLoop fs N S U ivs f (p + 2) ws
        else match loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => none
          | some ws' => lpLoop fs N S U ivs f (p + 2) ws'

private lemma lpLoop_sound {fs : List (ℕ × ℕ)} {N S U : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hNS : S < 2 * N)
    (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → lpLoop fs N S U ivs f p ws = some ws' → Ext fs p U 1 := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [lpLoop] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = 0 := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    simp only [lpLoop] at h
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨
        10 ^ 21 ≤ N * p ^ (0 + 1)
    · exact stop_false hN hS hp3 hall hlen' hU hpr hpw hlt hW hstop
    rw [if_neg hstop] at h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen'
    try simp only at hpq h2q hqp hqodd ha
    have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    have hcore := lp_core hN hS hv ha hpr hpw hlt hW hD
    have hrec : ∀ p', p' % 2 = 1 → 3 ≤ p' → p' ≤ q → ∀ ws1 ws1',
        lpLoop fs N S U ivs f p' ws1 = some ws1' → False := by
      intro p' hp' hp3' hle ws1 ws1' h1
      exact ih p' ws1 ws1' hp' hp3' h1 [(q, a)] hU
        (by simp only [List.foldr_cons, List.foldr_nil, F]; exact ⟨hle, h2q, hqp, hqodd, ha, trivial⟩)
        hlen hpr hpw hlt hW hD
    have hD0 : 0 < 2 * N - S := by omega
    have hw0 : ∀ f', walk q S ivs f' N (2 * N - S) = true → False := fun f' hw =>
      hcore f' N (2 * N - S) 0 ha (by simp) (by simp only [sigmaPE]; omega) hw
    cases hfl : (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
    | some a0 =>
      rw [hfl] at h
      simp only at h
      by_cases hpD : p * (2 * N - S) ≤ S
      swap
      · rw [if_neg hpD] at hfl; simp at hfl
      rw [if_pos hpD] at hfl
      obtain ⟨b0, hmem, h1, h2⟩ := findLo_spec hfl
      have hmp : p ≤ (S - a0) / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr (by omega)
      by_cases hqm : q ≤ (S - a0) / (2 * N - S)
      · have hqD : q * (2 * N - S) ≤ S - a0 :=
          le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
        have hpq' : p * (2 * N - S) ≤ q * (2 * N - S) := Nat.mul_le_mul_right _ hpq
        have hcv : covd ivs (S - q * (2 * N - S)) = true := List.any_eq_true.mpr
          ⟨(a0, b0), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        apply hw0 1
        simp only [walk]
        split_ifs with h3 h4
        · rfl
        · exact hcv
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    | none =>
      rw [hfl] at h
      simp only at h
      by_cases hw : walk p S ivs 64 N (2 * N - S) = true
      · rw [if_pos hw] at h
        rcases hcase with rfl | h2
        · exact hw0 64 hw
        · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
      · rw [if_neg hw] at h
        by_cases hd : hasDiv p p 3 = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact hasDiv_spec hqp _ _ (by norm_num) hd
          · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
        · rw [if_neg hd] at h
          cases hres : loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => rw [hres] at h; simp at h
          | some ws'' =>
            rw [hres] at h
            simp only at h
            rcases hcase with rfl | h2
            · exact loopE_sound leaf_sound hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a [] ha trivial
                rfl hpr hpw hlt hW hD
            · exact hrec (p + 2) (by omega) (by omega) h2 ws'' ws' h

private def go : ℕ → Fn
  | 0 => leafG
  | 1 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws
  | k + 2 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (go (k + 1)) fs N S (k + 1) U ivs 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | 1 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h
  | k + 2 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (go_sound (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (go k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact go_sound k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

theorem ext_peel' {fs : List (ℕ × ℕ)} {s U k p : ℕ} (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → Ext (fs ++ [(p, e)]) (p + 2) 0 k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
    rw [e1] at hpr hpw hlt hW hD
    exact h3 a ha ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩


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
private lemma closes_ext {slots : List (ℕ × ℕ × Bool)} {next k : ℕ} {xs : List (ℕ × ℕ)}
    (H : Closes slots next k (10 ^ 21))
    (hxs : List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs) :
    Ext xs next 0 k := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  exact H xs ys ⟨hxs, hF, hlen⟩ ⟨hpr, hpw⟩ hlt hW hD

private def iv0 : PLift (subsetSumIvs [] = [(0, 0)]) := ⟨rfl⟩

private def Facts : Prop :=
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false)] 349 4 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (347, 1, false), (349, 1, false)] 351 2 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (347, 1, false), (353, 1, false)] 355 2 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (347, 1, false), (359, 1, false)] 361 2 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (347, 1, false)] 381 3 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (347, 1, false), (379, 1, false)] 915 2 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (347, 1, false), (373, 1, false)] 951 2 (10 ^ 21) ∧
  Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (347, 1, false), (367, 1, false)] 993 2 (10 ^ 21)

private def c_w0 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 1)] 13518733095 27010234368 369 993 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w0 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 1)] 369 993 2 :=
  run_sound c_w0.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w1 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 2)] 4961375045865 9912829410432 369 993 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w1 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 2)] 369 993 2 :=
  run_sound c_w1.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 3)] 1820824641832455 3638008467025920 369 993 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w2 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 3)] 369 993 2 :=
  run_sound c_w2.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 1)] 13739747805 27450618624 375 951 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w3 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 1)] 375 951 2 :=
  run_sound c_w3.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w4 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 2)] 5124925931265 10239154144128 375 951 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w4 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 2)] 375 951 2 :=
  run_sound c_w4.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w5 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 3)] 1911597372361845 3819204569157120 375 951 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w5 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 3)] 375 951 2 :=
  run_sound c_w5.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 1)] 13960762515 27891002880 381 915 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w6 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 1)] 381 915 2 :=
  run_sound c_w6.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 2)] 5291128993185 10570763488896 381 915 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w7 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 2)] 381 915 2 :=
  run_sound c_w7.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w8 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 3)] 2005337888417115 4006319435688960 381 915 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w8 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 3)] 381 915 2 :=
  run_sound c_w8.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w9 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w9 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 349 349 3 :=
  run_sound c_w9.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w10 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 351 353 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w10 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 351 353 3 :=
  run_sound c_w10.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w11 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 355 359 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w11 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 355 359 3 :=
  run_sound c_w11.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w12 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 361 367 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w12 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 361 367 3 :=
  run_sound c_w12.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w13 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 369 373 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w13 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 369 373 3 :=
  run_sound c_w13.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w14 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 375 379 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w14 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 375 379 3 :=
  run_sound c_w14.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w15 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 36835785 73397376 381 381 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w15 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 381 381 3 :=
  run_sound c_w15.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w16 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (367, 1)] 4691000383965 9372628941312 369 993 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w16 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (367, 1)] 369 993 2 :=
  run_sound c_w16.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w17 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (367, 2)] 1721597140915155 3439780290561888 369 993 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w17 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (367, 2)] 369 993 2 :=
  run_sound c_w17.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w18 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (373, 1)] 4767692488335 9525443543616 375 951 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w18 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (373, 1)] 375 951 2 :=
  run_sound c_w18.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w19 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (373, 2)] 1778349298148955 3553015910869152 375 951 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w19 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (373, 2)] 375 951 2 :=
  run_sound c_w19.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w20 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (379, 1)] 4844384592705 9678258145920 381 915 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w20 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (379, 1)] 381 915 2 :=
  run_sound c_w20.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w21 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (379, 2)] 1836021760635195 3668085306404064 381 915 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w21 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (379, 2)] 381 915 2 :=
  run_sound c_w21.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w22 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w22 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 349 349 3 :=
  run_sound c_w22.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w23 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 351 353 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w23 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 351 353 3 :=
  run_sound c_w23.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w24 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 355 359 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w24 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 355 359 3 :=
  run_sound c_w24.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w25 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 361 367 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w25 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 361 367 3 :=
  run_sound c_w25.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w26 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 369 373 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w26 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 369 373 3 :=
  run_sound c_w26.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w27 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 375 379 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w27 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 375 379 3 :=
  run_sound c_w27.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w28 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 12782017395 25469100384 381 381 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w28 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 381 381 3 :=
  run_sound c_w28.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w29 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (367, 1)] 1627777133235855 3252302320250880 369 993 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w29 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (367, 1)] 369 993 2 :=
  run_sound c_w29.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w30 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (373, 1)] 1654389293452245 3305328988515840 375 951 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w30 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (373, 1)] 375 951 2 :=
  run_sound c_w30.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w31 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (379, 1)] 1681001453668635 3358355656780800 381 915 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w31 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (379, 1)] 381 915 2 :=
  run_sound c_w31.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w32 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w32 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 349 349 3 :=
  run_sound c_w32.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w33 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 351 353 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w33 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 351 353 3 :=
  run_sound c_w33.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w34 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 355 359 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w34 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 355 359 3 :=
  run_sound c_w34.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w35 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 361 367 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w35 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 361 367 3 :=
  run_sound c_w35.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w36 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 369 373 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w36 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 369 373 3 :=
  run_sound c_w36.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w37 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 375 379 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w37 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 375 379 3 :=
  run_sound c_w37.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w38 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 4435360036065 8837778044160 381 381 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w38 : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 381 381 3 :=
  run_sound c_w38.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w39 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (337, 1)] 106155 210912 339 347 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w39 : Ext [(3, 2), (5, 1), (7, 1), (337, 1)] 339 347 4 :=
  run_sound c_w39.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w40 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (337, 1)] 106155 210912 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w40 : Ext [(3, 2), (5, 1), (7, 1), (337, 1)] 349 349 4 :=
  run_sound c_w40.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def iv_w41 : PLift (subsetSumIvs [4555813053015, 1518604351005, 911162610603, 650830436145, 506201450335, 303720870201, 216943478715, 130166087229, 101240290067, 72314492905, 43388695743, 14462898581, 13518733095, 13129144245, 12413659545, 4506244365, 4376381415, 4137886515, 2703746619, 2625828849, 2482731909, 1931247585, 1875592035, 1773379935, 1502081455, 1458793805, 1379295505, 901248873, 875276283, 827577303, 643749195, 625197345, 591126645, 386249517, 375118407, 354675987, 300416291, 291758761, 275859101, 214583065, 208399115, 197042215, 128749839, 125039469, 118225329, 42916613, 41679823, 40114935, 39408443, 38958885, 36835785, 35774235, 13371645, 12986295, 12278595, 11924745, 8022987, 7791777, 7367157, 7154847, 5730705, 5565555, 5262255, 5110605, 4457215, 4328765, 4092865, 3974915, 2674329, 2597259, 2455719, 2384949, 1910235, 1855185, 1754085, 1703535, 1146141, 1113111, 1052451, 1022121, 891443, 865753, 818573, 794983, 636745, 618395, 584695, 567845, 382047, 371037, 350817, 340707, 127349, 123679, 116939, 115605, 113569, 109305, 106155, 38535, 36435, 35385, 23121, 21861, 21231, 16515, 15615, 15165, 12845, 12145, 11795, 7707, 7287, 7077, 5505, 5205, 5055, 3303, 3123, 3033, 2569, 2429, 2359, 1835, 1735, 1685, 1101, 1041, 1011, 367, 347, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] = [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)]) := ⟨by decide +kernel⟩
private def c_w41_0 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 369 1001 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_0 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 369 1001 2 :=
  run_sound c_w41_0.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_1 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1001 1101 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_1 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1001 1101 2 :=
  run_sound c_w41_1.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1101 1201 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_2 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1101 1201 2 :=
  run_sound c_w41_2.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1201 1301 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_3 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1201 1301 2 :=
  run_sound c_w41_3.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_4 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1301 1401 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_4 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1301 1401 2 :=
  run_sound c_w41_4.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_5 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1401 1501 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_5 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1401 1501 2 :=
  run_sound c_w41_5.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1501 1601 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_6 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1501 1601 2 :=
  run_sound c_w41_6.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1601 1701 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_7 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1601 1701 2 :=
  run_sound c_w41_7.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_8 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1701 1801 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_8 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1701 1801 2 :=
  run_sound c_w41_8.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_9 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1801 1901 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_9 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1801 1901 2 :=
  run_sound c_w41_9.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_10 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 1901 2001 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_10 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 1901 2001 2 :=
  run_sound c_w41_10.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w41_11 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 4555813053015 9102528893952 2001 0 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4546715840619), (4546715840621, 4546715840622), (4546715840628, 4546715840629), (4546715840631, 4546715840934), (4546715840936, 4546715840937), (4555813053015, 4555813053016), (4555813053018, 4555813053321), (4555813053323, 4555813053324), (4555813053330, 4555813053331), (4555813053333, 9102528893634), (9102528893636, 9102528893637), (9102528893643, 9102528893644), (9102528893646, 9102528893949), (9102528893951, 9102528893952)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w41_11 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 2001 0 2 :=
  run_sound c_w41_11.down iv_w41.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private lemma w41 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 1)] 369 0 2 :=
  (ext_split w41_0 (ext_split w41_1 (ext_split w41_2 (ext_split w41_3 (ext_split w41_4 (ext_split w41_5 (ext_split w41_6 (ext_split w41_7 (ext_split w41_8 (ext_split w41_9 (ext_split w41_10 w41_11)))))))))))

private def c_w42 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 2)] 1671983390456505 3340652839213248 369 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w42 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (367, 2)] 369 0 2 :=
  run_sound c_w42.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def iv_w43 : PLift (subsetSumIvs [4630295010285, 1543431670095, 926059002057, 661470715755, 514477223365, 308686334019, 220490238585, 132294143151, 102895444673, 73496746195, 44098047717, 14699349239, 13739747805, 13343789655, 12413659545, 4579915935, 4447929885, 4137886515, 2747949561, 2668757931, 2482731909, 1962821115, 1906255665, 1773379935, 1526638645, 1482643295, 1379295505, 915983187, 889585977, 827577303, 654273705, 635418555, 591126645, 392564223, 381251133, 354675987, 305327729, 296528659, 275859101, 218091235, 211806185, 197042215, 130854741, 127083711, 118225329, 43618247, 42361237, 40770765, 39595815, 39408443, 36835785, 35774235, 13590255, 13198605, 12278595, 11924745, 8154153, 7919163, 7367157, 7154847, 5824395, 5656545, 5262255, 5110605, 4530085, 4399535, 4092865, 3974915, 2718051, 2639721, 2455719, 2384949, 1941465, 1885515, 1754085, 1703535, 1164879, 1131309, 1052451, 1022121, 906017, 879907, 818573, 794983, 647155, 628505, 584695, 567845, 388293, 377103, 350817, 340707, 129431, 125701, 117495, 116939, 113569, 109305, 106155, 39165, 36435, 35385, 23499, 21861, 21231, 16785, 15615, 15165, 13055, 12145, 11795, 7833, 7287, 7077, 5595, 5205, 5055, 3357, 3123, 3033, 2611, 2429, 2359, 1865, 1735, 1685, 1119, 1041, 1011, 373, 347, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] = [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)]) := ⟨by decide +kernel⟩
private def c_w43_0 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 375 1001 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_0 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 375 1001 2 :=
  run_sound c_w43_0.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_1 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1001 1101 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_1 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1001 1101 2 :=
  run_sound c_w43_1.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1101 1201 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_2 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1101 1201 2 :=
  run_sound c_w43_2.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1201 1301 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_3 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1201 1301 2 :=
  run_sound c_w43_3.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_4 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1301 1401 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_4 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1301 1401 2 :=
  run_sound c_w43_4.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_5 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1401 1501 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_5 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1401 1501 2 :=
  run_sound c_w43_5.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1501 1601 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_6 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1501 1601 2 :=
  run_sound c_w43_6.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1601 1701 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_7 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1601 1701 2 :=
  run_sound c_w43_7.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_8 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1701 1801 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_8 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1701 1801 2 :=
  run_sound c_w43_8.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_9 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1801 1901 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_9 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1801 1901 2 :=
  run_sound c_w43_9.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_10 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 1901 2001 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_10 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 1901 2001 2 :=
  run_sound c_w43_10.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w43_11 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 4630295010285 9250939691136 2001 0 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4620644680533), (4620644680535, 4620644680536), (4620644680542, 4620644680543), (4620644680545, 4620644680848), (4620644680850, 4620644680851), (4630295010285, 4630295010286), (4630295010288, 4630295010591), (4630295010593, 4630295010594), (4630295010600, 4630295010601), (4630295010603, 9250939690818), (9250939690820, 9250939690821), (9250939690827, 9250939690828), (9250939690830, 9250939691133), (9250939691135, 9250939691136)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w43_11 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 2001 0 2 :=
  run_sound c_w43_11.down iv_w43.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private lemma w43 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 1)] 375 0 2 :=
  (ext_split w43_0 (ext_split w43_1 (ext_split w43_2 (ext_split w43_3 (ext_split w43_4 (ext_split w43_5 (ext_split w43_6 (ext_split w43_7 (ext_split w43_8 (ext_split w43_9 (ext_split w43_10 w43_11)))))))))))

private def c_w44 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 2)] 1727100038836305 3450625239926592 375 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w44 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (373, 2)] 375 0 2 :=
  run_sound c_w44.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def iv_w45 : PLift (subsetSumIvs [4704776967555, 1568258989185, 940955393511, 672110995365, 522752996395, 313651797837, 224036998455, 134422199073, 104550599279, 74678999485, 44807399691, 14935799897, 13960762515, 13558435065, 12413659545, 4653587505, 4519478355, 4137886515, 2792152503, 2711687013, 2482731909, 1994394645, 1936919295, 1773379935, 1551195835, 1506492785, 1379295505, 930717501, 903895671, 827577303, 664798215, 645639765, 591126645, 398878929, 387383859, 354675987, 310239167, 301298557, 275859101, 221599405, 215213255, 197042215, 132959643, 129127953, 118225329, 44319881, 43042651, 41426595, 40232745, 39408443, 36835785, 35774235, 13808865, 13410915, 12278595, 11924745, 8285319, 8046549, 7367157, 7154847, 5918085, 5747535, 5262255, 5110605, 4602955, 4470305, 4092865, 3974915, 2761773, 2682183, 2455719, 2384949, 1972695, 1915845, 1754085, 1703535, 1183617, 1149507, 1052451, 1022121, 920591, 894061, 818573, 794983, 657565, 638615, 584695, 567845, 394539, 383169, 350817, 340707, 131513, 127723, 119385, 116939, 113569, 109305, 106155, 39795, 36435, 35385, 23877, 21861, 21231, 17055, 15615, 15165, 13265, 12145, 11795, 7959, 7287, 7077, 5685, 5205, 5055, 3411, 3123, 3033, 2653, 2429, 2359, 1895, 1735, 1685, 1137, 1041, 1011, 379, 347, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] = [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)]) := ⟨by decide +kernel⟩
private def c_w45_0 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 381 1001 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_0 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 381 1001 2 :=
  run_sound c_w45_0.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_1 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1001 1101 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_1 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1001 1101 2 :=
  run_sound c_w45_1.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1101 1201 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_2 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1101 1201 2 :=
  run_sound c_w45_2.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1201 1301 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_3 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1201 1301 2 :=
  run_sound c_w45_3.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_4 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1301 1401 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_4 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1301 1401 2 :=
  run_sound c_w45_4.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_5 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1401 1501 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_5 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1401 1501 2 :=
  run_sound c_w45_5.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1501 1601 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_6 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1501 1601 2 :=
  run_sound c_w45_6.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1601 1701 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_7 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1601 1701 2 :=
  run_sound c_w45_7.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_8 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1701 1801 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_8 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1701 1801 2 :=
  run_sound c_w45_8.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_9 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1801 1901 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_9 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1801 1901 2 :=
  run_sound c_w45_9.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_10 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 1901 2001 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_10 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 1901 2001 2 :=
  run_sound c_w45_10.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private def c_w45_11 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 4704776967555 9399350488320 2001 0 [(0, 1), (3, 306), (308, 309), (315, 316), (318, 4694573520447), (4694573520449, 4694573520450), (4694573520456, 4694573520457), (4694573520459, 4694573520762), (4694573520764, 4694573520765), (4704776967555, 4704776967556), (4704776967558, 4704776967861), (4704776967863, 4704776967864), (4704776967870, 4704776967871), (4704776967873, 9399350488002), (9399350488004, 9399350488005), (9399350488011, 9399350488012), (9399350488014, 9399350488317), (9399350488319, 9399350488320)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w45_11 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 2001 0 2 :=
  run_sound c_w45_11.down iv_w45.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
private lemma w45 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 1)] 381 0 2 :=
  (ext_split w45_0 (ext_split w45_1 (ext_split w45_2 (ext_split w45_3 (ext_split w45_4 (ext_split w45_5 (ext_split w45_6 (ext_split w45_7 (ext_split w45_8 (ext_split w45_9 (ext_split w45_10 w45_11)))))))))))

private def c_w46 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 2)] 1783110470703345 3562378570206144 381 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w46 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (379, 2)] 381 0 2 :=
  run_sound c_w46.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w47 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w47 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 349 349 3 :=
  run_sound c_w47.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w48 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 351 353 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w48 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 351 353 3 :=
  run_sound c_w48.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w49 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 355 359 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w49 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 355 359 3 :=
  run_sound c_w49.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w50 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 361 367 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w50 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 361 367 3 :=
  run_sound c_w50.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w51 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 369 373 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w51 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 369 373 3 :=
  run_sound c_w51.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w52 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 375 379 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w52 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 375 379 3 :=
  run_sound c_w52.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w53 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 12413659545 24735132864 381 381 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w53 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 381 381 3 :=
  run_sound c_w53.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w54 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (367, 1)] 1580867129396205 3158603682893568 369 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w54 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (367, 1)] 369 0 2 :=
  run_sound c_w54.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w55 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (373, 1)] 1606712368568895 3210102655984224 375 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w55 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (373, 1)] 375 0 2 :=
  run_sound c_w55.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w56 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (379, 1)] 1632557607741585 3261601629074880 381 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w56 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (379, 1)] 381 0 2 :=
  run_sound c_w56.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w57 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w57 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 349 349 3 :=
  run_sound c_w57.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w58 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 351 353 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w58 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 351 353 3 :=
  run_sound c_w58.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w59 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 355 359 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w59 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 355 359 3 :=
  run_sound c_w59.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w60 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 361 367 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w60 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 361 367 3 :=
  run_sound c_w60.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w61 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 369 373 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w61 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 369 373 3 :=
  run_sound c_w61.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w62 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 375 379 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w62 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 375 379 3 :=
  run_sound c_w62.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w63 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 4307539862115 8583162181776 381 381 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w63 : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 381 381 3 :=
  run_sound c_w63.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w64 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (337, 2)] 35774235 71077968 339 347 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w64 : Ext [(3, 2), (5, 1), (7, 1), (337, 2)] 339 347 4 :=
  run_sound c_w64.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w65 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (337, 2)] 35774235 71077968 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w65 : Ext [(3, 2), (5, 1), (7, 1), (337, 2)] 349 349 4 :=
  run_sound c_w65.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w66 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (367, 1)] 1535308998866055 3067552317173760 369 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w66 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (367, 1)] 369 0 2 :=
  run_sound c_w66.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w67 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (373, 1)] 1560409418466045 3117566757127680 375 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w67 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (373, 1)] 375 0 2 :=
  run_sound c_w67.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w68 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (379, 1)] 1585509838066035 3167581197081600 381 0 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w68 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (379, 1)] 381 0 2 :=
  run_sound c_w68.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w69 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w69 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 349 349 3 :=
  run_sound c_w69.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w70 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 351 353 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w70 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 351 353 3 :=
  run_sound c_w70.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w71 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 355 359 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w71 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 355 359 3 :=
  run_sound c_w71.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w72 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 361 367 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w72 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 361 367 3 :=
  run_sound c_w72.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w73 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 369 373 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w73 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 369 373 3 :=
  run_sound c_w73.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w74 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 375 379 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w74 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 375 379 3 :=
  run_sound c_w74.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w75 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 4183403266665 8335739992320 381 381 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w75 : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 381 381 3 :=
  run_sound c_w75.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w76 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (337, 3)] 12055917195 23953275840 339 347 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w76 : Ext [(3, 2), (5, 1), (7, 1), (337, 3)] 339 347 4 :=
  run_sound c_w76.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private def c_w77 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (337, 3)] 12055917195 23953275840 349 349 [(0, 0)] []).isSome = true) := ⟨by decide +kernel⟩
private lemma w77 : Ext [(3, 2), (5, 1), (7, 1), (337, 3)] 349 349 4 :=
  run_sound c_w77.down iv0.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)

private lemma B_1_1 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)] 349 0 3 :=
  ext_peel' (p := 349) (by decide) w9
    (ext_peel' (p := 353) (by decide) w10
      (ext_peel' (p := 359) (by decide) w11
        (ext_split
          (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) w12
            (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) w13
              (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) w14 w15
                (fun c hc0 hcE => by interval_cases c; exacts [ext_split w6 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 1)]) hf.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w7 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 2)]) hf.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w8 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (379, 3)]) hf.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
              (fun c hc0 hcE => by interval_cases c; exacts [ext_split w3 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 1)]) hf.2.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w4 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 2)]) hf.2.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w5 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (373, 3)]) hf.2.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
            (fun c hc0 hcE => by interval_cases c; exacts [ext_split w0 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 1)]) hf.2.2.2.2.2.2.2 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w1 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 2)]) hf.2.2.2.2.2.2.2 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w2 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (367, 3)]) hf.2.2.2.2.2.2.2 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
          (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1)]) hf.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))
        (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (359, c)]) hf.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
      (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (353, c)]) hf.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
    (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 1), (349, c)]) hf.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))))

private lemma B_1_2 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)] 349 0 3 :=
  ext_peel' (p := 349) (by decide) w22
    (ext_peel' (p := 353) (by decide) w23
      (ext_peel' (p := 359) (by decide) w24
        (ext_split
          (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) w25
            (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) w26
              (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) w27 w28
                (fun c hc0 hcE => by interval_cases c; exacts [ext_split w20 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (379, 1)]) hf.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w21 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (379, 2)]) hf.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
              (fun c hc0 hcE => by interval_cases c; exacts [ext_split w18 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (373, 1)]) hf.2.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w19 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (373, 2)]) hf.2.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
            (fun c hc0 hcE => by interval_cases c; exacts [ext_split w16 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (367, 1)]) hf.2.2.2.2.2.2.2 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))), ext_split w17 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (367, 2)]) hf.2.2.2.2.2.2.2 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
          (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2)]) hf.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))
        (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (359, c)]) hf.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
      (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (353, c)]) hf.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
    (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 2), (349, c)]) hf.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))))

private lemma B_1_3 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)] 349 0 3 :=
  ext_peel' (p := 349) (by decide) w32
    (ext_peel' (p := 353) (by decide) w33
      (ext_peel' (p := 359) (by decide) w34
        (ext_split
          (ext_peel (p := 367) (E := 1) (by norm_num) (by decide) w35
            (ext_peel (p := 373) (E := 1) (by norm_num) (by decide) w36
              (ext_peel (p := 379) (E := 1) (by norm_num) (by decide) w37 w38
                (fun c hc0 hcE => by interval_cases c; exacts [ext_split w31 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (379, 1)]) hf.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
              (fun c hc0 hcE => by interval_cases c; exacts [ext_split w30 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (373, 1)]) hf.2.2.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
            (fun c hc0 hcE => by interval_cases c; exacts [ext_split w29 (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (367, 1)]) hf.2.2.2.2.2.2.2 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))]) (by decide))
          (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3)]) hf.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))
        (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (359, c)]) hf.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
      (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (353, c)]) hf.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
    (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1), (347, 3), (349, c)]) hf.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))))

private lemma A_1 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 1)] 339 0 4 :=
  ext_split (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) w39 w40 (fun e he0 heE => by interval_cases e; exacts [B_1_1 hf, B_1_2 hf, B_1_3 hf]) (by decide))
    (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 1)]) hf.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))

private lemma B_2_1 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)] 349 0 3 :=
  ext_peel' (p := 349) (by decide) w47
    (ext_peel' (p := 353) (by decide) w48
      (ext_peel' (p := 359) (by decide) w49
        (ext_split
          (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) w50
            (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) w51
              (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) w52 w53
                (fun c hc0 hcE => by interval_cases c; exacts [w45, w46]) (by decide))
              (fun c hc0 hcE => by interval_cases c; exacts [w43, w44]) (by decide))
            (fun c hc0 hcE => by interval_cases c; exacts [w41, w42]) (by decide))
          (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1)]) hf.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))
        (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (359, c)]) hf.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
      (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (353, c)]) hf.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
    (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 1), (349, c)]) hf.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))))

private lemma B_2_2 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)] 349 0 3 :=
  ext_peel' (p := 349) (by decide) w57
    (ext_peel' (p := 353) (by decide) w58
      (ext_peel' (p := 359) (by decide) w59
        (ext_split
          (ext_peel (p := 367) (E := 1) (by norm_num) (by decide) w60
            (ext_peel (p := 373) (E := 1) (by norm_num) (by decide) w61
              (ext_peel (p := 379) (E := 1) (by norm_num) (by decide) w62 w63
                (fun c hc0 hcE => by interval_cases c; exacts [w56]) (by decide))
              (fun c hc0 hcE => by interval_cases c; exacts [w55]) (by decide))
            (fun c hc0 hcE => by interval_cases c; exacts [w54]) (by decide))
          (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2)]) hf.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))
        (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (359, c)]) hf.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
      (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (353, c)]) hf.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
    (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2), (347, 2), (349, c)]) hf.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))))

private lemma A_2 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 2)] 339 0 4 :=
  ext_split (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) w64 w65 (fun e he0 heE => by interval_cases e; exacts [B_2_1 hf, B_2_2 hf]) (by decide))
    (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 2)]) hf.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))

private lemma B_3_1 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)] 349 0 3 :=
  ext_peel' (p := 349) (by decide) w69
    (ext_peel' (p := 353) (by decide) w70
      (ext_peel' (p := 359) (by decide) w71
        (ext_split
          (ext_peel (p := 367) (E := 1) (by norm_num) (by decide) w72
            (ext_peel (p := 373) (E := 1) (by norm_num) (by decide) w73
              (ext_peel (p := 379) (E := 1) (by norm_num) (by decide) w74 w75
                (fun c hc0 hcE => by interval_cases c; exacts [w68]) (by decide))
              (fun c hc0 hcE => by interval_cases c; exacts [w67]) (by decide))
            (fun c hc0 hcE => by interval_cases c; exacts [w66]) (by decide))
          (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1)]) hf.2.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))
        (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (359, c)]) hf.2.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
      (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (353, c)]) hf.2.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))))))
    (fun c hc => (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 3), (347, 1), (349, c)]) hf.2.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by show 1 ≤ c; omega), (fun h => absurd h (by decide))⟩ List.Forall₂.nil))))))))

private lemma A_3 (hf : Facts) : Ext [(3, 2), (5, 1), (7, 1), (337, 3)] 339 0 4 :=
  ext_split (ext_peel (p := 347) (E := 1) (by norm_num) (by decide) w76 w77 (fun e he0 heE => by interval_cases e; exacts [B_3_1 hf]) (by decide))
    (closes_ext (xs := [(3, 2), (5, 1), (7, 1), (337, 3)]) hf.1 (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun _ => rfl)⟩ (List.Forall₂.cons ⟨(by norm_num), rfl, (by norm_num), (fun h => absurd h (by decide))⟩ List.Forall₂.nil)))))

private lemma mainAll (hf : Facts) : ∀ e, 0 < e → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(337, e)]) 339 0 4 :=
  ext_all_e (E := 3) (by norm_num) (by decide) (fun e he0 heE => by interval_cases e; exacts [A_1 hf, A_2 hf, A_3 hf])

private lemma link : Facts → Closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false)] 339 4 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  exact mainAll hf e3 ha3 ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S169L337

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := Erdos470S169L337.link
