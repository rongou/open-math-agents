import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1: the parent link for prefix 3^2*7^a*19^b*23^c*43^d with five more primes from 45.
The three premises (first new prime from 49; 7^2 with first new prime 47; 7^1 with new primes 47 and 53) are used
inside the search: when the search reaches a prefix that a premise covers, it stops at the premise's start.
What is left (first new prime 47, then the cases the premises miss) is closed by a kernel-checked search over the
remaining primes with abundance and size caps; the last prime is handled through subset-sum interval lists, and the
search is cut into small checks joined by window-split and peel lemmas. Exponents too large for the 10^21 bound are
closed by a size lemma. The divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of
`bdolan02` (PRs 235310, 235023); the search engine extends workers s165, s169 and s173; the premise covers are by s175. -/

namespace Erdos470S175A


/- Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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




/- Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

/- Part 2: products over factor lists, the search and its soundness (s165) -/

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

private def gcdL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def gcdM : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

private lemma gcdL_prod : gcdL.prod = gcdM := by decide +kernel

private lemma gcdL_le : ∀ l ∈ gcdL, 0 < l ∧ l ≤ 1000 := by decide +kernel

/-- composite test: trial division up to 1000, a gcd with the product of the odd primes below 1000 above -/
private def isComp (p : ℕ) : Bool := if 1000 < p then decide (1 < Nat.gcd gcdM p) else hasDiv p p 3

private lemma isComp_spec {p : ℕ} (hp : p.Prime) (h : isComp p = true) : False := by
  unfold isComp at h
  split_ifs at h with h1
  · have h2 : 1 < Nat.gcd gcdM p := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right gcdM p) with h4 | h4
    · omega
    · have h5 : p ∣ gcdM := by
        have h6 := Nat.gcd_dvd_left gcdM p
        rwa [h4] at h6
      rw [← gcdL_prod] at h5
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp h5
      have h6 := gcdL_le z hz
      have h7 := Nat.le_of_dvd h6.1 hdz
      omega
  · exact hasDiv_spec hp _ _ (by norm_num) h

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private lemma ndvd_pp {fs : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime) (hfpr : ∀ x ∈ fs, x.1.Prime)
    (hlt : ∀ x ∈ fs, x.1 < q) : ¬ q ∣ pp fs := by
  intro hd
  unfold pp at hd
  obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  obtain ⟨⟨r, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
  have h1 := (Nat.prime_dvd_prime_iff_eq hq (hfpr (r, e2) hx)).mp (hq.dvd_of_dvd_pow hdz)
  have h2 := hlt (r, e2) hx
  simp only at h1 h2
  omega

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

private lemma cut_core {fs ys : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (ha : 0 < a) (hys : 2 ≤ pp ys)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hD : ∀ d ∈ (pp (fs ++ (q, a) :: ys)).properDivisors, d.Deficient)
    (hNS : S < 2 * N) (hqD : q * (2 * N - S) ≤ S) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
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
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hqa : q ≤ q ^ a := Nat.le_self_pow ha.ne' q
  have hmem : N * q ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨Nat.mul_dvd_mul_left N (Dvd.dvd.mul_right (dvd_pow_self q ha.ne') _), ?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ hNpos
    have h3 : q ^ a * 2 ≤ q ^ a * pp ys := Nat.mul_le_mul_left _ hys
    omega
  have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
    rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  rw [hsig, hs1] at hsplit
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  omega

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S then
      loopP g fs N S k U ivs f (nextOdd (S / (2 * N - S))) ws
    else if isComp p then loopP g fs N S k U ivs f (p + 2) ws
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
      by_cases hcut : 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S
      · rw [if_pos hcut] at h
        obtain ⟨hk, hNS, hpD⟩ := hcut
        have hD0 : 0 < 2 * N - S := by omega
        have hmp : p ≤ S / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr hpD
        by_cases hqm : q ≤ S / (2 * N - S)
        · have hqD : q * (2 * N - S) ≤ S :=
            le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
          have hys : 2 ≤ pp ys := by
            have h1 := tail_size ys (fun y hy => foldr_all ys (q + 2) hF' y hy)
            rw [hlen'] at h1
            have h2 : q + 2 ≤ (q + 2) ^ k := Nat.le_self_pow hk.ne' _
            omega
          exact cut_core hN hS ha hys hpr hpw hD hNS hqD
        · have hle : nextOdd (S / (2 * N - S)) ≤ q := by
            unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega
          exact ih _ ws ws' (by unfold nextOdd; omega) (by unfold nextOdd; omega) h ((q, a) :: ys) hU
            (by simp only [List.foldr_cons, F]; exact ⟨hle, h2q, hqp, hqodd, ha, hF'⟩) hlen hpr hpw hlt hW hD
      rw [if_neg hcut] at h
      by_cases hd : isComp p = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact isComp_spec hqp hd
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

/- Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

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

/-- the r-range closed by a pair of intervals: N r is pseudoperfect when S - r (2N - S) = t1 + r t2 -/
private def pairHi (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  if iv2.1 ≤ iv2.2 ∧ iv1.1 + p ≤ iv1.2 + 1 ∧ p * (2 * N - S + iv2.1) + iv1.1 ≤ S ∧
      S ≤ iv1.2 + p * (2 * N - S + iv2.2) then
    min ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1)
  else 0

private def pairHiB (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  bif Nat.ble (iv1.1 + p) (iv1.2 + 1) && Nat.ble iv2.1 iv2.2 && Nat.ble (p * (2 * N - S + iv2.1) + iv1.1) S &&
      Nat.ble S (iv1.2 + p * (2 * N - S + iv2.2)) then
    (bif Nat.ble ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1) then (S - iv1.1) / (2 * N - S + iv2.1) else iv1.2 + 1 - iv1.1)
  else 0

private lemma pairHiB_eq (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : pairHiB N S p iv1 iv2 = pairHi N S p iv1 iv2 := by
  unfold pairHiB pairHi
  by_cases h1 : iv1.1 + p ≤ iv1.2 + 1 <;> by_cases h2 : iv2.1 ≤ iv2.2 <;>
    by_cases h3 : p * (2 * N - S + iv2.1) + iv1.1 ≤ S <;> by_cases h4 : S ≤ iv1.2 + p * (2 * N - S + iv2.2) <;>
    simp [h1, h2, h3, h4, Nat.ble_eq, Nat.min_def, Bool.cond_eq_ite]

private def maxOver (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => maxOver f xs (bif Nat.ble acc (f x) then f x else acc)

private lemma maxOver_spec (f : ℕ × ℕ → ℕ) :
    ∀ l acc, maxOver f l acc = acc ∨ ∃ x ∈ l, maxOver f l acc = f x
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    rcases maxOver_spec f xs (bif Nat.ble acc (f x) then f x else acc) with h | ⟨y, hy, h⟩
    · simp only [maxOver]
      rw [h]
      cases Nat.ble acc (f x)
      · left; rfl
      · right; exact ⟨x, by simp, rfl⟩
    · right
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp only [maxOver]; exact h⟩

private def bestHi (N S p : ℕ) (ivs : List (ℕ × ℕ)) : ℕ :=
  maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0

private lemma bestHi_spec {N S p : ℕ} {ivs : List (ℕ × ℕ)} (h : 0 < bestHi N S p ivs) :
    ∃ iv1 ∈ ivs, ∃ iv2 ∈ ivs, pairHi N S p iv1 iv2 = bestHi N S p ivs := by
  unfold bestHi at h ⊢
  rcases maxOver_spec (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 with h1 | ⟨iv1, h1m', h1⟩
  · rw [h1] at h; omega
  have h1m : iv1 ∈ ivs := (List.mem_filter.mp h1m').1
  have h1' : maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 =
      maxOver (pairHiB N S p iv1) ivs 0 := h1
  rw [h1'] at h ⊢
  rcases maxOver_spec (pairHiB N S p iv1) ivs 0 with h2 | ⟨iv2, h2m, h2⟩
  · rw [h2] at h; omega
  exact ⟨iv1, h1m, iv2, h2m, by rw [h2, pairHiB_eq]⟩

private lemma pair_T {N q x : ℕ} {ivs : List (ℕ × ℕ)} {iv1 iv2 : ℕ × ℕ} (hv : ValidIvs N.divisors ivs)
    (h1 : iv1 ∈ ivs) (h2 : iv2 ∈ ivs) (hqP : q.Prime) (hndvd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hw : iv1.1 + q ≤ iv1.2 + 1) (hle : iv2.1 ≤ iv2.2) (hx1 : iv1.1 + q * iv2.1 ≤ x)
    (hx2 : x ≤ iv1.2 + q * iv2.2) : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = x := by
  have hne : N * q ≠ 0 := mul_ne_zero hN0 hqP.ne_zero
  refine validIvs_mink_one hqP.pos hw (hv iv1 h1) (hv iv2 h2) hle
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right N q)) ?_ ?_ x hx1 hx2
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    rw [mul_comm N q]
    exact Nat.mul_dvd_mul_left q hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private lemma pair_close {fs : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) (hNS : S < 2 * N)
    (hqD : q * (2 * N - S) ≤ S)
    (hT : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = S - q * (2 * N - S)) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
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
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  have e3 : N * 2 ≤ N * q := Nat.mul_le_mul_left N hq2
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  rw [hn] at hW hD
  rcases Nat.lt_or_ge 1 a with ha2 | ha1
  · have hmem : N * q ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (dvd_pow_self q ha.ne'), ?_⟩
      apply Nat.mul_lt_mul_of_pos_left _ hNpos
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ a := Nat.pow_lt_pow_right hq2 ha2
    have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
    have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig, hs1] at hsplit
    omega
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hW hD
    obtain ⟨T, hT, hTs⟩ := hT
    have hab0 := two_lt_sigma hcpos hW
    apply hW.2
    refine pseudoperfect_of_complement hcpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := hT hd
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.dvd_of_mem_divisors hdN, ?_⟩
      have hle := Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hdN)
      rcases Nat.lt_or_ge d (N * q) with h5 | h5
      · exact h5
      · have h6 : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
        omega
    · rw [hsig, hs1, hTs]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else if p ≤ bestHi N S p ivs then lpLoop fs N S U ivs f (nextOdd (bestHi N S p ivs)) ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if isComp p then lpLoop fs N S U ivs f (p + 2) ws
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
    by_cases hbh : p ≤ bestHi N S p ivs
    · rw [if_pos hbh] at h
      obtain ⟨iv1, h1m, iv2, h2m, heq⟩ := bestHi_spec (N := N) (S := S) (p := p) (ivs := ivs) (by omega)
      by_cases hqh : q ≤ bestHi N S p ivs
      · rw [← heq] at hqh hbh
        unfold pairHi at hqh hbh
        split_ifs at hqh hbh with hc
        · obtain ⟨hle2, _, _, hhi⟩ := hc
          have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
          have hqP : q.Prime := hpr (q, a) (by simp)
          have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
          have hndvd : ¬ q ∣ N := by
            rw [hN]
            apply ndvd_pp hqP hfpr
            intro x hx
            exact (List.pairwise_append.mp hpw).2.2 x hx (q, a) (by simp)
          have hm1 : q ≤ (S - iv1.1) / (2 * N - S + iv2.1) := le_trans hqh (min_le_left _ _)
          have hm2 : q ≤ iv1.2 + 1 - iv1.1 := le_trans hqh (min_le_right _ _)
          have hA : q * (2 * N - S + iv2.1) ≤ S - iv1.1 := (Nat.le_div_iff_mul_le (by omega)).mp hm1
          have hB : p * (2 * N - S + iv2.2) ≤ q * (2 * N - S + iv2.2) := Nat.mul_le_mul_right _ hpq
          have hexp1 : q * (2 * N - S + iv2.1) = q * (2 * N - S) + q * iv2.1 := by ring
          have hexp2 : q * (2 * N - S + iv2.2) = q * (2 * N - S) + q * iv2.2 := by ring
          have hqD : q * (2 * N - S) ≤ S := by omega
          have hTx := pair_T (x := S - q * (2 * N - S)) hv h1m h2m hqP hndvd hNpos.ne' (by omega) hle2
            (by omega) (by omega)
          exact pair_close hN hS ha hpr hpw hW hD hNS hqD hTx
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    rw [if_neg hbh] at h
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
        by_cases hd : isComp p = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact isComp_spec hqp hd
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


/- Part 4 (worker s175): premise covers inside the search.
A cover pattern (slots, next, rem) is a premise of the link. When the search reaches a prefix that
matches the slots with rem primes left, the premise closes every case from next on, so the search
only runs below next. -/

def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem ext_empty {fs : List (ℕ × ℕ)} {p k : ℕ} (hp : 0 < p) : Ext fs p p (k + 1) := by
  intro ys hU hF hlen _ _ _ _ _
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  simp only [List.foldr_cons, F] at hF
  obtain ⟨hpq, _⟩ := hF
  rcases hU with h | h
  · omega
  · have h2 := h (q, a) (by simp)
    simp only at h2
    omega

private def matchS : List (ℕ × ℕ × Bool) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | s :: ss, x :: xs => (Nat.beq s.1 x.1 && Nat.ble s.2.1 x.2 && (!s.2.2 || Nat.beq s.2.1 x.2)) && matchS ss xs
  | _, _ => false

private lemma matchS_spec : ∀ (ss : List (ℕ × ℕ × Bool)) (xs : List (ℕ × ℕ)), matchS ss xs = true →
    (∀ x ∈ xs, x.1.Prime) →
    List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) ss xs
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp [matchS] at h
  | _ :: _, [], h, _ => by simp [matchS] at h
  | s :: ss, x :: xs, h, hp => by
    simp only [matchS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine List.Forall₂.cons ⟨hp x (by simp), h1, h2, fun hx => ?_⟩
      (matchS_spec ss xs h4 (fun y hy => hp y (by simp [hy])))
    rcases h3 with h3 | h3
    · rw [hx] at h3; cases h3
    · exact h3

private def covN (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (fs : List (ℕ × ℕ)) (k : ℕ) : Option ℕ :=
  (pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs)).map (fun P => P.2.1)

private def PatsOK (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : Prop :=
  ∀ P ∈ pats, Closes P.1 P.2.1 P.2.2 (10 ^ 21)

private lemma covN_ext {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {fs : List (ℕ × ℕ)} {k nx : ℕ}
    (hP : PatsOK pats) (h : covN pats fs k = some nx) : Ext fs nx 0 k := by
  unfold covN at h
  rcases hf : pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs) with _ | P
  · rw [hf] at h; cases h
  rw [hf] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hmem := List.mem_of_find?_eq_some hf
  have hpr := List.find?_some hf
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpr
  obtain ⟨hk, hm⟩ := hpr
  intro ys _ hF hlen hpr' hpw hlt hW hD
  exact hP P hmem fs ys ⟨matchS_spec P.1 fs hm (fun x hx => hpr' x (List.mem_append_left _ hx)), hF,
    hlen.trans hk.symm⟩ ⟨hpr', hpw⟩ hlt hW hD

private lemma foldr_mono : ∀ (ys : List (ℕ × ℕ)) {s t : ℕ}, s ≤ t →
    ys.foldr F (fun _ => True) t → ys.foldr F (fun _ => True) s
  | [], _, _, _, h => h
  | y :: ys, s, t, hst, h => by
    simp only [List.foldr_cons, F] at h ⊢
    exact ⟨le_trans hst h.1, h.2⟩

private lemma ext_up {fs : List (ℕ × ℕ)} {s t U k : ℕ} (h : Ext fs s 0 k) (hst : s ≤ t) : Ext fs t U k := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  exact h ys (Or.inl rfl) (foldr_mono ys hst hF) hlen hpr hpw hlt hW hD

private def wrap (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (k : ℕ) (g : Fn) : Fn :=
  fun fs N S start U ivs ws =>
    match covN pats fs k with
    | none => g fs N S start U ivs ws
    | some nx => if nx ≤ start then some ws else
        if U ≠ 0 ∧ U ≤ nx then g fs N S start U ivs ws else g fs N S start nx ivs ws

private lemma wrap_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {k : ℕ} {g : Fn}
    (hP : PatsOK pats) (hg : Sound g k) : Sound (wrap pats k g) k := by
  intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
  unfold wrap at h
  rcases hc : covN pats fs k with _ | nx
  · rw [hc] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
  · rw [hc] at h
    simp only at h
    have hcov := covN_ext hP hc
    by_cases h1 : nx ≤ start
    · exact ext_up hcov h1
    · rw [if_neg h1] at h
      by_cases h2 : U ≠ 0 ∧ U ≤ nx
      · rw [if_pos h2] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
      · rw [if_neg h2] at h
        exact ext_split (hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv) (ext_up hcov le_rfl)

private def goW (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : ℕ → Fn
  | 0 => wrap pats 0 leafG
  | 1 => wrap pats 1 (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws)
  | k + 2 => wrap pats (k + 2) (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (goW pats (k + 1)) fs N S (k + 1) U ivs 100000 start ws)

private lemma goW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) :
    ∀ k, Sound (goW pats k) k
  | 0 => wrap_sound hP leaf_sound
  | 1 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h)
  | k + 2 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (goW_sound hP (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h)

private lemma runW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (goW pats k fs N S start U ivs ws).isSome = true)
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
  exact goW_sound hP k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

private def divL : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: t => (List.range (e + 1)).flatMap (fun a => (divL t).map (fun d => p ^ a * d))

private lemma pp_le_of {l1 l2 : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2) : pp l1 ≤ pp l2 := by
  induction h with
  | nil => exact le_rfl
  | @cons x y t1 t2 hxy _ ih =>
    obtain ⟨h1, h2, h3⟩ := hxy
    rcases x with ⟨p, e⟩
    rcases y with ⟨q, f⟩
    simp only at h1 h2 h3
    subst h1
    rw [pp_cons, pp_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right h3 h2) ih

private lemma ext_kill {l1 l2 : List (ℕ × ℕ)} {s U k : ℕ}
    (hle : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2)
    (hk : 10 ^ 21 ≤ pp l1 * s ^ k) : Ext l2 s U k := by
  intro ys _ hF hlen _ _ hlt _ _
  have h5 := tail_size ys (foldr_all ys _ hF)
  rw [hlen] at h5
  rw [pp_append] at hlt
  have := Nat.mul_le_mul (pp_le_of hle) h5
  omega

/- Cheaper root check: divisors built already sorted (descending) by merging, nodup read off strict order. -/
private def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys => bif Nat.ble y x then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

private def powsMerge (p : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | e + 1 => mergeF (acc.length * (e + 2)) (acc.map (fun d => d * p ^ (e + 1))) (powsMerge p acc e)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ :=
  fs.foldr (fun pe acc => powsMerge pe.1 acc pe.2) [1]

private def sdec : List ℕ → Bool
  | x :: y :: t => Nat.blt y x && sdec (y :: t)
  | _ => true

private lemma sdec_pw : ∀ l : List ℕ, sdec l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    simp only [sdec, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := sdec_pw (y :: t) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp ih).1 z hz) h.1

private lemma sdec_nodup {l : List ℕ} (h : sdec l = true) : l.Nodup :=
  (sdec_pw l h).imp (fun hab => ne_of_gt hab)

private def RootS (fs gs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsS gs) = ivs) && sdec (divsS gs) &&
    (divsS gs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runS {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs gs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootS fs gs ivs = true) (h : (goW pats k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootS, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs (pp fs).divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs (pp fs) (ps fs) s u _ ws ws' h' rfl rfl
    (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hv

private def PATS : List (List (ℕ × ℕ × Bool) × ℕ × ℕ) :=
  [([(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (43, 1, false)], 49, 5),
   ([(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false)], 53, 4),
   ([(3, 2, true), (7, 1, true), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false), (53, 1, false)], 55, 3)]

private def Facts : Prop :=
  Closes [(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (43, 1, false)] 49 5 (10 ^ 21) ∧
  Closes [(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false)] 53 4 (10 ^ 21) ∧
  Closes [(3, 2, true), (7, 1, true), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false), (53, 1, false)] 55 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hf.1
  · exact hf.2.1
  · exact hf.2.2

private def F_r0 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1)]
private def I_r0 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1012628), (1012630, 1012631), (1012634, 1012640), (1012643, 1012644), (1012646, 1012647), (1183833, 1183834), (1183836, 1183837), (1183840, 1183846), (1183849, 1183850), (1183852, 2196461), (2196463, 2196464), (2196467, 2196473), (2196476, 2196477), (2196479, 2196480)]
private def V_r0 : PLift (RootS F_r0 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1)] I_r0 = true) := ⟨by decide +kernel⟩
private def c_w0 : PLift ((goW PATS 5 F_r0 (pp F_r0) (ps F_r0) 45 47 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r1 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1)]
private def I_r1 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 49790870), (49790872, 49790873), (49790876, 49790882), (49790885, 49790886), (49790888, 49790889), (55640151, 55640152), (55640154, 55640155), (55640158, 55640164), (55640167, 55640168), (55640170, 105431021), (105431023, 105431024), (105431027, 105431033), (105431036, 105431037), (105431039, 105431040)]
private def V_r1 : PLift (RootS F_r1 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1)] I_r1 = true) := ⟨by decide +kernel⟩
private def c_w1 : PLift ((goW PATS 4 F_r1 (pp F_r1) (ps F_r1) 49 59 I_r1 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r2 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 1)]
private def I_r2 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3043093472), (3043093474, 3043093475), (3043093478, 3043093484), (3043093487, 3043093488), (3043093490, 3043093491), (3282768909, 3282768910), (3282768912, 3282768913), (3282768916, 3282768922), (3282768925, 3282768926), (3282768928, 6325862381), (6325862383, 6325862384), (6325862387, 6325862393), (6325862396, 6325862397), (6325862399, 6325862400)]
private def V_r2 : PLift (RootS F_r2 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 1)] I_r2 = true) := ⟨by decide +kernel⟩
private def c_w2 : PLift ((goW PATS 3 F_r2 (pp F_r2) (ps F_r2) 61 0 I_r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r2 61 0 3 :=
  (runS hP V_r2.down c_w2.down (by decide) (by decide))

private def F_r3 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 2)]
private def I_r3 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 179647946990), (179647946992, 179647946993), (179647946996, 179647947002), (179647947005, 179647947006), (179647947008, 179647947009), (193683365631, 193683365632), (193683365634, 193683365635), (193683365638, 193683365644), (193683365647, 193683365648), (193683365650, 373331312621), (373331312623, 373331312624), (373331312627, 373331312633), (373331312636, 373331312637), (373331312639, 373331312640)]
private def V_r3 : PLift (RootS F_r3 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 2)] I_r3 = true) := ⟨by decide +kernel⟩
private def c_w3 : PLift ((goW PATS 3 F_r3 (pp F_r3) (ps F_r3) 61 0 I_r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r3 61 0 3 :=
  (runS hP V_r3.down c_w3.down (by decide) (by decide))

private def F_r4 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 3)]
private def I_r4 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 10599334304552), (10599334304554, 10599334304555), (10599334304558, 10599334304564), (10599334304567, 10599334304568), (10599334304570, 10599334304571), (11427318572229, 11427318572230), (11427318572232, 11427318572233), (11427318572236, 11427318572242), (11427318572245, 11427318572246), (11427318572248, 22026652876781), (22026652876783, 22026652876784), (22026652876787, 22026652876793), (22026652876796, 22026652876797), (22026652876799, 22026652876800)]
private def V_r4 : PLift (RootS F_r4 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 3)] I_r4 = true) := ⟨by decide +kernel⟩
private def c_w4 : PLift ((goW PATS 3 F_r4 (pp F_r4) (ps F_r4) 61 0 I_r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r4 61 0 3 :=
  (runS hP V_r4.down c_w4.down (by decide) (by decide))

private def F_r5 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 4)]
private def I_r5 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 10599334304552), (10599334304554, 10599334304555), (10599334304558, 10599334304564), (10599334304567, 10599334304568), (10599334304570, 10599334304571), (11427318572229, 11427318572230), (11427318572232, 11427318572233), (11427318572236, 11427318572242), (11427318572245, 11427318572246), (11427318572248, 22026652876781), (22026652876783, 22026652876784), (22026652876787, 22026652876793), (22026652876796, 22026652876797), (22026652876799, 22026652876800)]
private def V_r5 : PLift (RootS F_r5 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (59, 3)] I_r5 = true) := ⟨by decide +kernel⟩
private def c_w5 : PLift ((goW PATS 3 F_r5 (pp F_r5) (ps F_r5) 61 0 I_r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r5 61 0 3 :=
  (runS hP V_r5.down c_w5.down (by decide) (by decide))

private def F_r6 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 1)]
private def I_r6 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3142675250), (3142675252, 3142675253), (3142675256, 3142675262), (3142675265, 3142675266), (3142675268, 3142675269), (3394049211, 3394049212), (3394049214, 3394049215), (3394049218, 3394049224), (3394049227, 3394049228), (3394049230, 6536724461), (6536724463, 6536724464), (6536724467, 6536724473), (6536724476, 6536724477), (6536724479, 6536724480)]
private def V_r6 : PLift (RootS F_r6 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 1)] I_r6 = true) := ⟨by decide +kernel⟩
private def c_w6 : PLift ((goW PATS 3 F_r6 (pp F_r6) (ps F_r6) 63 0 I_r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r6 63 0 3 :=
  (runS hP V_r6.down c_w6.down (by decide) (by decide))

private def F_r7 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 2)]
private def I_r7 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 191808622430), (191808622432, 191808622433), (191808622436, 191808622442), (191808622445, 191808622446), (191808622448, 191808622449), (207037001871, 207037001872), (207037001874, 207037001875), (207037001878, 207037001884), (207037001887, 207037001888), (207037001890, 398845624301), (398845624303, 398845624304), (398845624307, 398845624313), (398845624316, 398845624317), (398845624319, 398845624320)]
private def V_r7 : PLift (RootS F_r7 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 2)] I_r7 = true) := ⟨by decide +kernel⟩
private def c_w7 : PLift ((goW PATS 3 F_r7 (pp F_r7) (ps F_r7) 63 0 I_r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r7 63 0 3 :=
  (runS hP V_r7.down c_w7.down (by decide) (by decide))

private def F_r8 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 3)]
private def I_r8 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 11700431400410), (11700431400412, 11700431400413), (11700431400416, 11700431400422), (11700431400425, 11700431400426), (11700431400428, 11700431400429), (12629257114131, 12629257114132), (12629257114134, 12629257114135), (12629257114138, 12629257114144), (12629257114147, 12629257114148), (12629257114150, 24329688514541), (24329688514543, 24329688514544), (24329688514547, 24329688514553), (24329688514556, 24329688514557), (24329688514559, 24329688514560)]
private def V_r8 : PLift (RootS F_r8 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 3)] I_r8 = true) := ⟨by decide +kernel⟩
private def c_w8 : PLift ((goW PATS 3 F_r8 (pp F_r8) (ps F_r8) 63 0 I_r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r8 63 0 3 :=
  (runS hP V_r8.down c_w8.down (by decide) (by decide))

private def F_r9 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 4)]
private def I_r9 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 11700431400410), (11700431400412, 11700431400413), (11700431400416, 11700431400422), (11700431400425, 11700431400426), (11700431400428, 11700431400429), (12629257114131, 12629257114132), (12629257114134, 12629257114135), (12629257114138, 12629257114144), (12629257114147, 12629257114148), (12629257114150, 24329688514541), (24329688514543, 24329688514544), (24329688514547, 24329688514553), (24329688514556, 24329688514557), (24329688514559, 24329688514560)]
private def V_r9 : PLift (RootS F_r9 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 1), (61, 3)] I_r9 = true) := ⟨by decide +kernel⟩
private def c_w9 : PLift ((goW PATS 3 F_r9 (pp F_r9) (ps F_r9) 63 0 I_r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r9 63 0 3 :=
  (runS hP V_r9.down c_w9.down (by decide) (by decide))

private def c_w10 : PLift ((goW PATS 4 F_r1 (pp F_r1) (ps F_r1) 63 0 I_r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r1 49 0 4 :=
  (ext_split (ext_split (runS hP V_r1.down c_w1.down (by decide) (by decide)) (ext_peel (fs := F_r1) (p := 59) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r1) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n0 hP, n1 hP, n2 hP, n3 hP]) (by decide))) (ext_split (ext_peel (fs := F_r1) (p := 61) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r1) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n4 hP, n5 hP, n6 hP, n7 hP]) (by decide)) (runS hP V_r1.down c_w10.down (by decide) (by decide))))

private def F_r10 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2)]
private def I_r10 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2342368244), (2342368246, 2342368247), (2342368250, 2342368256), (2342368259, 2342368260), (2342368262, 2342368263), (2615087097, 2615087098), (2615087100, 2615087101), (2615087104, 2615087110), (2615087113, 2615087114), (2615087116, 4957455341), (4957455343, 4957455344), (4957455347, 4957455353), (4957455356, 4957455357), (4957455359, 4957455360)]
private def V_r10 : PLift (RootS F_r10 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2)] I_r10 = true) := ⟨by decide +kernel⟩
private def c_w11 : PLift ((goW PATS 4 F_r10 (pp F_r10) (ps F_r10) 49 59 I_r10 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r11 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2), (59, 1)]
private def I_r11 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 143157182858), (143157182860, 143157182861), (143157182864, 143157182870), (143157182873, 143157182874), (143157182876, 143157182877), (154290138723, 154290138724), (154290138726, 154290138727), (154290138730, 154290138736), (154290138739, 154290138740), (154290138742, 297447321581), (297447321583, 297447321584), (297447321587, 297447321593), (297447321596, 297447321597), (297447321599, 297447321600)]
private def V_r11 : PLift (RootS F_r11 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2), (59, 1)] I_r11 = true) := ⟨by decide +kernel⟩
private def c_w12 : PLift ((goW PATS 3 F_r11 (pp F_r11) (ps F_r11) 61 0 I_r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r11 61 0 3 :=
  (runS hP V_r11.down c_w12.down (by decide) (by decide))

private def F_r12 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2), (59, 2)]
private def I_r12 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 8451231245084), (8451231245086, 8451231245087), (8451231245090, 8451231245096), (8451231245099, 8451231245100), (8451231245102, 8451231245103), (9103118184657, 9103118184658), (9103118184660, 9103118184661), (9103118184664, 9103118184670), (9103118184673, 9103118184674), (9103118184676, 17554349429741), (17554349429743, 17554349429744), (17554349429747, 17554349429753), (17554349429756, 17554349429757), (17554349429759, 17554349429760)]
private def V_r12 : PLift (RootS F_r12 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2), (59, 2)] I_r12 = true) := ⟨by decide +kernel⟩
private def c_w13 : PLift ((goW PATS 3 F_r12 (pp F_r12) (ps F_r12) 61 0 I_r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r12 61 0 3 :=
  (runS hP V_r12.down c_w13.down (by decide) (by decide))

private def F_r13 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2), (59, 3)]
private def I_r13 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 8451231245084), (8451231245086, 8451231245087), (8451231245090, 8451231245096), (8451231245099, 8451231245100), (8451231245102, 8451231245103), (9103118184657, 9103118184658), (9103118184660, 9103118184661), (9103118184664, 9103118184670), (9103118184673, 9103118184674), (9103118184676, 17554349429741), (17554349429743, 17554349429744), (17554349429747, 17554349429753), (17554349429756, 17554349429757), (17554349429759, 17554349429760)]
private def V_r13 : PLift (RootS F_r13 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 2), (59, 2)] I_r13 = true) := ⟨by decide +kernel⟩
private def c_w14 : PLift ((goW PATS 3 F_r13 (pp F_r13) (ps F_r13) 61 0 I_r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r13 61 0 3 :=
  (runS hP V_r13.down c_w14.down (by decide) (by decide))

private def c_w15 : PLift ((goW PATS 4 F_r10 (pp F_r10) (ps F_r10) 61 67 I_r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w16 : PLift ((goW PATS 4 F_r10 (pp F_r10) (ps F_r10) 67 0 I_r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r10 49 0 4 :=
  (ext_split (ext_split (runS hP V_r10.down c_w11.down (by decide) (by decide)) (ext_peel (fs := F_r10) (p := 59) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r10) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n9 hP, n10 hP, n11 hP]) (by decide))) (ext_split (runS hP V_r10.down c_w15.down (by decide) (by decide)) (runS hP V_r10.down c_w16.down (by decide) (by decide))))

private def F_r14 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 3)]
private def I_r14 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 110093504822), (110093504824, 110093504825), (110093504828, 110093504834), (110093504837, 110093504838), (110093504840, 110093504841), (122909093559, 122909093560), (122909093562, 122909093563), (122909093566, 122909093572), (122909093575, 122909093576), (122909093578, 233002598381), (233002598383, 233002598384), (233002598387, 233002598393), (233002598396, 233002598397), (233002598399, 233002598400)]
private def V_r14 : PLift (RootS F_r14 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 3)] I_r14 = true) := ⟨by decide +kernel⟩
private def c_w17 : PLift ((goW PATS 4 F_r14 (pp F_r14) (ps F_r14) 49 61 I_r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w18 : PLift ((goW PATS 4 F_r14 (pp F_r14) (ps F_r14) 61 0 I_r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r14 49 0 4 :=
  (ext_split (runS hP V_r14.down c_w17.down (by decide) (by decide)) (runS hP V_r14.down c_w18.down (by decide) (by decide)))

private def F_r15 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 4)]
private def I_r15 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 5174396923988), (5174396923990, 5174396923991), (5174396923994, 5174396924000), (5174396924003, 5174396924004), (5174396924006, 5174396924007), (5776727397273, 5776727397274), (5776727397276, 5776727397277), (5776727397280, 5776727397286), (5776727397289, 5776727397290), (5776727397292, 10951124321261), (10951124321263, 10951124321264), (10951124321267, 10951124321273), (10951124321276, 10951124321277), (10951124321279, 10951124321280)]
private def V_r15 : PLift (RootS F_r15 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 1), (47, 4)] I_r15 = true) := ⟨by decide +kernel⟩
private def c_w19 : PLift ((goW PATS 4 F_r15 (pp F_r15) (ps F_r15) 49 0 I_r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r15 49 0 4 :=
  (runS hP V_r15.down c_w19.down (by decide) (by decide))

private def c_w20 : PLift ((goW PATS 5 F_r0 (pp F_r0) (ps F_r0) 49 0 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r0 45 0 5 :=
  (ext_split (runS hP V_r0.down c_w0.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r0) (p := 47) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r0) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n8 hP, n12 hP, n13 hP, n14 hP]) (by decide)) (runS hP V_r0.down c_w20.down (by decide) (by decide))))

private def F_r16 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2)]
private def I_r16 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 43593722), (43593724, 43593725), (43593728, 43593734), (43593737, 43593738), (43593740, 43593741), (50904819, 50904820), (50904822, 50904823), (50904826, 50904832), (50904835, 50904836), (50904838, 94498541), (94498543, 94498544), (94498547, 94498553), (94498556, 94498557), (94498559, 94498560)]
private def V_r16 : PLift (RootS F_r16 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2)] I_r16 = true) := ⟨by decide +kernel⟩
private def c_w21 : PLift ((goW PATS 5 F_r16 (pp F_r16) (ps F_r16) 45 47 I_r16 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r17 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1)]
private def I_r17 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2143404368), (2143404370, 2143404371), (2143404374, 2143404380), (2143404383, 2143404384), (2143404386, 2143404387), (2392526493, 2392526494), (2392526496, 2392526497), (2392526500, 2392526506), (2392526509, 2392526510), (2392526512, 4535930861), (4535930863, 4535930864), (4535930867, 4535930873), (4535930876, 4535930877), (4535930879, 4535930880)]
private def V_r17 : PLift (RootS F_r17 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1)] I_r17 = true) := ⟨by decide +kernel⟩
private def c_w22 : PLift ((goW PATS 4 F_r17 (pp F_r17) (ps F_r17) 49 59 I_r17 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r18 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1), (59, 1)]
private def I_r18 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 130996789694), (130996789696, 130996789697), (130996789700, 130996789706), (130996789709, 130996789710), (130996789712, 130996789713), (141159063087, 141159063088), (141159063090, 141159063091), (141159063094, 141159063100), (141159063103, 141159063104), (141159063106, 272155852781), (272155852783, 272155852784), (272155852787, 272155852793), (272155852796, 272155852797), (272155852799, 272155852800)]
private def V_r18 : PLift (RootS F_r18 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1), (59, 1)] I_r18 = true) := ⟨by decide +kernel⟩
private def c_w23 : PLift ((goW PATS 3 F_r18 (pp F_r18) (ps F_r18) 61 0 I_r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r18 61 0 3 :=
  (runS hP V_r18.down c_w23.down (by decide) (by decide))

private def F_r19 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1), (59, 2)]
private def I_r19 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 7733346523928), (7733346523930, 7733346523931), (7733346523934, 7733346523940), (7733346523943, 7733346523944), (7733346523946, 7733346523947), (8328384722133, 8328384722134), (8328384722136, 8328384722137), (8328384722140, 8328384722146), (8328384722149, 8328384722150), (8328384722152, 16061731246061), (16061731246063, 16061731246064), (16061731246067, 16061731246073), (16061731246076, 16061731246077), (16061731246079, 16061731246080)]
private def V_r19 : PLift (RootS F_r19 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1), (59, 2)] I_r19 = true) := ⟨by decide +kernel⟩
private def c_w24 : PLift ((goW PATS 3 F_r19 (pp F_r19) (ps F_r19) 61 0 I_r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r19 61 0 3 :=
  (runS hP V_r19.down c_w24.down (by decide) (by decide))

private def F_r20 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1), (59, 3)]
private def I_r20 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 7733346523928), (7733346523930, 7733346523931), (7733346523934, 7733346523940), (7733346523943, 7733346523944), (7733346523946, 7733346523947), (8328384722133, 8328384722134), (8328384722136, 8328384722137), (8328384722140, 8328384722146), (8328384722149, 8328384722150), (8328384722152, 16061731246061), (16061731246063, 16061731246064), (16061731246067, 16061731246073), (16061731246076, 16061731246077), (16061731246079, 16061731246080)]
private def V_r20 : PLift (RootS F_r20 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 1), (59, 2)] I_r20 = true) := ⟨by decide +kernel⟩
private def c_w25 : PLift ((goW PATS 3 F_r20 (pp F_r20) (ps F_r20) 61 0 I_r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r20 61 0 3 :=
  (runS hP V_r20.down c_w25.down (by decide) (by decide))

private def c_w26 : PLift ((goW PATS 4 F_r17 (pp F_r17) (ps F_r17) 61 67 I_r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w27 : PLift ((goW PATS 4 F_r17 (pp F_r17) (ps F_r17) 67 0 I_r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r17 49 0 4 :=
  (ext_split (ext_split (runS hP V_r17.down c_w22.down (by decide) (by decide)) (ext_peel (fs := F_r17) (p := 59) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r17) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n16 hP, n17 hP, n18 hP]) (by decide))) (ext_split (runS hP V_r17.down c_w26.down (by decide) (by decide)) (runS hP V_r17.down c_w27.down (by decide) (by decide))))

private def F_r21 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 2)]
private def I_r21 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 100834504730), (100834504732, 100834504733), (100834504736, 100834504742), (100834504745, 100834504746), (100834504748, 100834504749), (112448745171, 112448745172), (112448745174, 112448745175), (112448745178, 112448745184), (112448745187, 112448745188), (112448745190, 213283249901), (213283249903, 213283249904), (213283249907, 213283249913), (213283249916, 213283249917), (213283249919, 213283249920)]
private def V_r21 : PLift (RootS F_r21 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 2)] I_r21 = true) := ⟨by decide +kernel⟩
private def c_w28 : PLift ((goW PATS 4 F_r21 (pp F_r21) (ps F_r21) 49 61 I_r21 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w29 : PLift ((goW PATS 4 F_r21 (pp F_r21) (ps F_r21) 61 0 I_r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r21 49 0 4 :=
  (ext_split (runS hP V_r21.down c_w28.down (by decide) (by decide)) (runS hP V_r21.down c_w29.down (by decide) (by decide)))

private def F_r22 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 3)]
private def I_r22 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4739316221744), (4739316221746, 4739316221747), (4739316221750, 4739316221756), (4739316221759, 4739316221760), (4739316221762, 4739316221763), (5285091023037, 5285091023038), (5285091023040, 5285091023041), (5285091023044, 5285091023050), (5285091023053, 5285091023054), (5285091023056, 10024407244781), (10024407244783, 10024407244784), (10024407244787, 10024407244793), (10024407244796, 10024407244797), (10024407244799, 10024407244800)]
private def V_r22 : PLift (RootS F_r22 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 2), (47, 3)] I_r22 = true) := ⟨by decide +kernel⟩
private def c_w30 : PLift ((goW PATS 4 F_r22 (pp F_r22) (ps F_r22) 49 0 I_r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r22 49 0 4 :=
  (runS hP V_r22.down c_w30.down (by decide) (by decide))

private def c_w31 : PLift ((goW PATS 5 F_r16 (pp F_r16) (ps F_r16) 49 0 I_r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r16 45 0 5 :=
  (ext_split (runS hP V_r16.down c_w21.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r16) (p := 47) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r16) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19 hP, n20 hP, n21 hP]) (by decide)) (runS hP V_r16.down c_w31.down (by decide) (by decide))))

private def F_r23 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 3)]
private def I_r23 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1874580764), (1874580766, 1874580767), (1874580770, 1874580776), (1874580779, 1874580780), (1874580782, 1874580783), (2188907217, 2188907218), (2188907220, 2188907221), (2188907224, 2188907230), (2188907233, 2188907234), (2188907236, 4063487981), (4063487983, 4063487984), (4063487987, 4063487993), (4063487996, 4063487997), (4063487999, 4063488000)]
private def V_r23 : PLift (RootS F_r23 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 3)] I_r23 = true) := ⟨by decide +kernel⟩
private def c_w32 : PLift ((goW PATS 5 F_r23 (pp F_r23) (ps F_r23) 45 47 I_r23 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r24 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 3), (47, 1)]
private def I_r24 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 92168784782), (92168784784, 92168784785), (92168784788, 92168784794), (92168784797, 92168784798), (92168784800, 92168784801), (102878639199, 102878639200), (102878639202, 102878639203), (102878639206, 102878639212), (102878639215, 102878639216), (102878639218, 195047423981), (195047423983, 195047423984), (195047423987, 195047423993), (195047423996, 195047423997), (195047423999, 195047424000)]
private def V_r24 : PLift (RootS F_r24 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 3), (47, 1)] I_r24 = true) := ⟨by decide +kernel⟩
private def c_w33 : PLift ((goW PATS 4 F_r24 (pp F_r24) (ps F_r24) 49 61 I_r24 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w34 : PLift ((goW PATS 4 F_r24 (pp F_r24) (ps F_r24) 61 0 I_r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r24 49 0 4 :=
  (ext_split (runS hP V_r24.down c_w33.down (by decide) (by decide)) (runS hP V_r24.down c_w34.down (by decide) (by decide)))

private def F_r25 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 3), (47, 2)]
private def I_r25 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4335996373628), (4335996373630, 4335996373631), (4335996373634, 4335996373640), (4335996373643, 4335996373644), (4335996373646, 4335996373647), (4835296042353, 4835296042354), (4835296042356, 4835296042357), (4835296042360, 4835296042366), (4835296042369, 4835296042370), (4835296042372, 9171292415981), (9171292415983, 9171292415984), (9171292415987, 9171292415993), (9171292415996, 9171292415997), (9171292415999, 9171292416000)]
private def V_r25 : PLift (RootS F_r25 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 3), (47, 2)] I_r25 = true) := ⟨by decide +kernel⟩
private def c_w35 : PLift ((goW PATS 4 F_r25 (pp F_r25) (ps F_r25) 49 0 I_r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r25 49 0 4 :=
  (runS hP V_r25.down c_w35.down (by decide) (by decide))

private def c_w36 : PLift ((goW PATS 5 F_r23 (pp F_r23) (ps F_r23) 49 0 I_r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r23 45 0 5 :=
  (ext_split (runS hP V_r23.down c_w32.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r23) (p := 47) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r23) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n23 hP, n24 hP]) (by decide)) (runS hP V_r23.down c_w36.down (by decide) (by decide))))

private def F_r26 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 4)]
private def I_r26 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 80607023570), (80607023572, 80607023573), (80607023576, 80607023582), (80607023585, 80607023586), (80607023588, 80607023589), (94123010331, 94123010332), (94123010334, 94123010335), (94123010338, 94123010344), (94123010347, 94123010348), (94123010350, 174730033901), (174730033903, 174730033904), (174730033907, 174730033913), (174730033916, 174730033917), (174730033919, 174730033920)]
private def V_r26 : PLift (RootS F_r26 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 4)] I_r26 = true) := ⟨by decide +kernel⟩
private def c_w37 : PLift ((goW PATS 5 F_r26 (pp F_r26) (ps F_r26) 45 0 I_r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r26 45 0 5 :=
  (runS hP V_r26.down c_w37.down (by decide) (by decide))

private def F_r27 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 5)]
private def I_r27 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3466102064228), (3466102064230, 3466102064231), (3466102064234, 3466102064240), (3466102064243, 3466102064244), (3466102064246, 3466102064247), (4047289444233, 4047289444234), (4047289444236, 4047289444237), (4047289444240, 4047289444246), (4047289444249, 4047289444250), (4047289444252, 7513391508461), (7513391508463, 7513391508464), (7513391508467, 7513391508473), (7513391508476, 7513391508477), (7513391508479, 7513391508480)]
private def V_r27 : PLift (RootS F_r27 [(3, 2), (7, 1), (19, 1), (23, 1), (43, 5)] I_r27 = true) := ⟨by decide +kernel⟩
private def c_w38 : PLift ((goW PATS 5 F_r27 (pp F_r27) (ps F_r27) 45 0 I_r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r27 45 0 5 :=
  (runS hP V_r27.down c_w38.down (by decide) (by decide))

private def F_r28 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1)]
private def I_r28 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 23382382), (23382384, 23382385), (23382388, 23382394), (23382397, 23382398), (23382400, 23382401), (27228159, 27228160), (27228162, 27228163), (27228166, 27228172), (27228175, 27228176), (27228178, 50610541), (50610543, 50610544), (50610547, 50610553), (50610556, 50610557), (50610559, 50610560)]
private def V_r28 : PLift (RootS F_r28 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1)] I_r28 = true) := ⟨by decide +kernel⟩
private def c_w39 : PLift ((goW PATS 5 F_r28 (pp F_r28) (ps F_r28) 45 47 I_r28 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r29 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1)]
private def I_r29 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1149583388), (1149583390, 1149583391), (1149583394, 1149583400), (1149583403, 1149583404), (1149583406, 1149583407), (1279723473, 1279723474), (1279723476, 1279723477), (1279723480, 1279723486), (1279723489, 1279723490), (1279723492, 2429306861), (2429306863, 2429306864), (2429306867, 2429306873), (2429306876, 2429306877), (2429306879, 2429306880)]
private def V_r29 : PLift (RootS F_r29 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1)] I_r29 = true) := ⟨by decide +kernel⟩
private def c_w40 : PLift ((goW PATS 4 F_r29 (pp F_r29) (ps F_r29) 49 59 I_r29 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r30 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (59, 1)]
private def I_r30 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 70254727874), (70254727876, 70254727877), (70254727880, 70254727886), (70254727889, 70254727890), (70254727892, 70254727893), (75503684907, 75503684908), (75503684910, 75503684911), (75503684914, 75503684920), (75503684923, 75503684924), (75503684926, 145758412781), (145758412783, 145758412784), (145758412787, 145758412793), (145758412796, 145758412797), (145758412799, 145758412800)]
private def V_r30 : PLift (RootS F_r30 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (59, 1)] I_r30 = true) := ⟨by decide +kernel⟩
private def c_w41 : PLift ((goW PATS 3 F_r30 (pp F_r30) (ps F_r30) 61 0 I_r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r30 61 0 3 :=
  (runS hP V_r30.down c_w41.down (by decide) (by decide))

private def F_r31 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (59, 2)]
private def I_r31 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4147458252548), (4147458252550, 4147458252551), (4147458252554, 4147458252560), (4147458252563, 4147458252564), (4147458252566, 4147458252567), (4454717409513, 4454717409514), (4454717409516, 4454717409517), (4454717409520, 4454717409526), (4454717409529, 4454717409530), (4454717409532, 8602175662061), (8602175662063, 8602175662064), (8602175662067, 8602175662073), (8602175662076, 8602175662077), (8602175662079, 8602175662080)]
private def V_r31 : PLift (RootS F_r31 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (59, 2)] I_r31 = true) := ⟨by decide +kernel⟩
private def c_w42 : PLift ((goW PATS 3 F_r31 (pp F_r31) (ps F_r31) 61 0 I_r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r31 61 0 3 :=
  (runS hP V_r31.down c_w42.down (by decide) (by decide))

private def F_r32 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (59, 3)]
private def I_r32 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4147458252548), (4147458252550, 4147458252551), (4147458252554, 4147458252560), (4147458252563, 4147458252564), (4147458252566, 4147458252567), (4454717409513, 4454717409514), (4454717409516, 4454717409517), (4454717409520, 4454717409526), (4454717409529, 4454717409530), (4454717409532, 8602175662061), (8602175662063, 8602175662064), (8602175662067, 8602175662073), (8602175662076, 8602175662077), (8602175662079, 8602175662080)]
private def V_r32 : PLift (RootS F_r32 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (59, 2)] I_r32 = true) := ⟨by decide +kernel⟩
private def c_w43 : PLift ((goW PATS 3 F_r32 (pp F_r32) (ps F_r32) 61 0 I_r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r32 61 0 3 :=
  (runS hP V_r32.down c_w43.down (by decide) (by decide))

private def F_r33 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (61, 1)]
private def I_r33 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 72553894688), (72553894690, 72553894691), (72553894694, 72553894700), (72553894703, 72553894704), (72553894706, 72553894707), (78063131853, 78063131854), (78063131856, 78063131857), (78063131860, 78063131866), (78063131869, 78063131870), (78063131872, 150617026541), (150617026543, 150617026544), (150617026547, 150617026553), (150617026556, 150617026557), (150617026559, 150617026560)]
private def V_r33 : PLift (RootS F_r33 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (61, 1)] I_r33 = true) := ⟨by decide +kernel⟩
private def c_w44 : PLift ((goW PATS 3 F_r33 (pp F_r33) (ps F_r33) 63 0 I_r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r33 63 0 3 :=
  (runS hP V_r33.down c_w44.down (by decide) (by decide))

private def F_r34 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (61, 2)]
private def I_r34 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4428216883988), (4428216883990, 4428216883991), (4428216883994, 4428216884000), (4428216884003, 4428216884004), (4428216884006, 4428216884007), (4761851043033, 4761851043034), (4761851043036, 4761851043037), (4761851043040, 4761851043046), (4761851043049, 4761851043050), (4761851043052, 9190067927021), (9190067927023, 9190067927024), (9190067927027, 9190067927033), (9190067927036, 9190067927037), (9190067927039, 9190067927040)]
private def V_r34 : PLift (RootS F_r34 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (61, 2)] I_r34 = true) := ⟨by decide +kernel⟩
private def c_w45 : PLift ((goW PATS 3 F_r34 (pp F_r34) (ps F_r34) 63 0 I_r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r34 63 0 3 :=
  (runS hP V_r34.down c_w45.down (by decide) (by decide))

private def F_r35 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (61, 3)]
private def I_r35 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4428216883988), (4428216883990, 4428216883991), (4428216883994, 4428216884000), (4428216884003, 4428216884004), (4428216884006, 4428216884007), (4761851043033, 4761851043034), (4761851043036, 4761851043037), (4761851043040, 4761851043046), (4761851043049, 4761851043050), (4761851043052, 9190067927021), (9190067927023, 9190067927024), (9190067927027, 9190067927033), (9190067927036, 9190067927037), (9190067927039, 9190067927040)]
private def V_r35 : PLift (RootS F_r35 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 1), (61, 2)] I_r35 = true) := ⟨by decide +kernel⟩
private def c_w46 : PLift ((goW PATS 3 F_r35 (pp F_r35) (ps F_r35) 63 0 I_r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r35 63 0 3 :=
  (runS hP V_r35.down c_w46.down (by decide) (by decide))

private def c_w47 : PLift ((goW PATS 4 F_r29 (pp F_r29) (ps F_r29) 63 0 I_r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r29 49 0 4 :=
  (ext_split (ext_split (runS hP V_r29.down c_w40.down (by decide) (by decide)) (ext_peel (fs := F_r29) (p := 59) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r29) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n28 hP, n29 hP, n30 hP]) (by decide))) (ext_split (ext_peel (fs := F_r29) (p := 61) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r29) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n31 hP, n32 hP, n33 hP]) (by decide)) (runS hP V_r29.down c_w47.down (by decide) (by decide))))

private def F_r36 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 2)]
private def I_r36 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 54081030670), (54081030672, 54081030673), (54081030676, 54081030682), (54081030685, 54081030686), (54081030688, 54081030689), (60147003231, 60147003232), (60147003234, 60147003235), (60147003238, 60147003244), (60147003247, 60147003248), (60147003250, 114228033901), (114228033903, 114228033904), (114228033907, 114228033913), (114228033916, 114228033917), (114228033919, 114228033920)]
private def V_r36 : PLift (RootS F_r36 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 2)] I_r36 = true) := ⟨by decide +kernel⟩
private def c_w48 : PLift ((goW PATS 4 F_r36 (pp F_r36) (ps F_r36) 49 61 I_r36 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w49 : PLift ((goW PATS 4 F_r36 (pp F_r36) (ps F_r36) 61 0 I_r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r36 49 0 4 :=
  (ext_split (runS hP V_r36.down c_w48.down (by decide) (by decide)) (runS hP V_r36.down c_w49.down (by decide) (by decide)))

private def F_r37 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 3)]
private def I_r37 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2541859052924), (2541859052926, 2541859052927), (2541859052930, 2541859052936), (2541859052939, 2541859052940), (2541859052942, 2541859052943), (2826909151857, 2826909151858), (2826909151860, 2826909151861), (2826909151864, 2826909151870), (2826909151873, 2826909151874), (2826909151876, 5368768204781), (5368768204783, 5368768204784), (5368768204787, 5368768204793), (5368768204796, 5368768204797), (5368768204799, 5368768204800)]
private def V_r37 : PLift (RootS F_r37 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 3)] I_r37 = true) := ⟨by decide +kernel⟩
private def c_w50 : PLift ((goW PATS 4 F_r37 (pp F_r37) (ps F_r37) 49 0 I_r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r37 49 0 4 :=
  (runS hP V_r37.down c_w50.down (by decide) (by decide))

private def F_r38 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 4)]
private def I_r38 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 119467426098862), (119467426098864, 119467426098865), (119467426098868, 119467426098874), (119467426098877, 119467426098878), (119467426098880, 119467426098881), (132864730137279, 132864730137280), (132864730137282, 132864730137283), (132864730137286, 132864730137292), (132864730137295, 132864730137296), (132864730137298, 252332156236141), (252332156236143, 252332156236144), (252332156236147, 252332156236153), (252332156236156, 252332156236157), (252332156236159, 252332156236160)]
private def V_r38 : PLift (RootS F_r38 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 1), (47, 4)] I_r38 = true) := ⟨by decide +kernel⟩
private def c_w51 : PLift ((goW PATS 4 F_r38 (pp F_r38) (ps F_r38) 49 0 I_r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r38 49 0 4 :=
  (runS hP V_r38.down c_w51.down (by decide) (by decide))

private def c_w52 : PLift ((goW PATS 5 F_r28 (pp F_r28) (ps F_r28) 49 0 I_r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r28 45 0 5 :=
  (ext_split (runS hP V_r28.down c_w39.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r28) (p := 47) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r28) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n34 hP, n35 hP, n36 hP, n37 hP]) (by decide)) (runS hP V_r28.down c_w52.down (by decide) (by decide))))

private def F_r39 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2)]
private def I_r39 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1006593464), (1006593466, 1006593467), (1006593470, 1006593476), (1006593479, 1006593480), (1006593482, 1006593483), (1170810837, 1170810838), (1170810840, 1170810841), (1170810844, 1170810850), (1170810853, 1170810854), (1170810856, 2177404301), (2177404303, 2177404304), (2177404307, 2177404313), (2177404316, 2177404317), (2177404319, 2177404320)]
private def V_r39 : PLift (RootS F_r39 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2)] I_r39 = true) := ⟨by decide +kernel⟩
private def c_w53 : PLift ((goW PATS 5 F_r39 (pp F_r39) (ps F_r39) 45 47 I_r39 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r40 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2), (47, 1)]
private def I_r40 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 49487298002), (49487298004, 49487298005), (49487298008, 49487298014), (49487298017, 49487298018), (49487298020, 49487298021), (55028109339, 55028109340), (55028109342, 55028109343), (55028109346, 55028109352), (55028109355, 55028109356), (55028109358, 104515407341), (104515407343, 104515407344), (104515407347, 104515407353), (104515407356, 104515407357), (104515407359, 104515407360)]
private def V_r40 : PLift (RootS F_r40 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2), (47, 1)] I_r40 = true) := ⟨by decide +kernel⟩
private def c_w54 : PLift ((goW PATS 4 F_r40 (pp F_r40) (ps F_r40) 49 61 I_r40 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w55 : PLift ((goW PATS 4 F_r40 (pp F_r40) (ps F_r40) 61 0 I_r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r40 49 0 4 :=
  (ext_split (runS hP V_r40.down c_w54.down (by decide) (by decide)) (runS hP V_r40.down c_w55.down (by decide) (by decide)))

private def F_r41 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2), (47, 2)]
private def I_r41 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2328080411288), (2328080411290, 2328080411291), (2328080411294, 2328080411300), (2328080411303, 2328080411304), (2328080411306, 2328080411307), (2586321138933, 2586321138934), (2586321138936, 2586321138937), (2586321138940, 2586321138946), (2586321138949, 2586321138950), (2586321138952, 4914401550221), (4914401550223, 4914401550224), (4914401550227, 4914401550233), (4914401550236, 4914401550237), (4914401550239, 4914401550240)]
private def V_r41 : PLift (RootS F_r41 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2), (47, 2)] I_r41 = true) := ⟨by decide +kernel⟩
private def c_w56 : PLift ((goW PATS 4 F_r41 (pp F_r41) (ps F_r41) 49 0 I_r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r41 49 0 4 :=
  (runS hP V_r41.down c_w56.down (by decide) (by decide))

private def F_r42 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2), (47, 3)]
private def I_r42 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 109421956735730), (109421956735732, 109421956735733), (109421956735736, 109421956735742), (109421956735745, 109421956735746), (109421956735748, 109421956735749), (121557093529851, 121557093529852), (121557093529854, 121557093529855), (121557093529858, 121557093529864), (121557093529867, 121557093529868), (121557093529870, 230979050265581), (230979050265583, 230979050265584), (230979050265587, 230979050265593), (230979050265596, 230979050265597), (230979050265599, 230979050265600)]
private def V_r42 : PLift (RootS F_r42 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 2), (47, 3)] I_r42 = true) := ⟨by decide +kernel⟩
private def c_w57 : PLift ((goW PATS 4 F_r42 (pp F_r42) (ps F_r42) 49 0 I_r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r42 49 0 4 :=
  (runS hP V_r42.down c_w57.down (by decide) (by decide))

private def c_w58 : PLift ((goW PATS 5 F_r39 (pp F_r39) (ps F_r39) 49 0 I_r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r39 45 0 5 :=
  (ext_split (runS hP V_r39.down c_w53.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r39) (p := 47) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r39) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n39 hP, n40 hP, n41 hP]) (by decide)) (runS hP V_r39.down c_w58.down (by decide) (by decide))))

private def F_r43 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 3)]
private def I_r43 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 43284669990), (43284669992, 43284669993), (43284669996, 43284670002), (43284670005, 43284670006), (43284670008, 43284670009), (50344865991, 50344865992), (50344865994, 50344865995), (50344865998, 50344866004), (50344866007, 50344866008), (50344866010, 93629535981), (93629535983, 93629535984), (93629535987, 93629535993), (93629535996, 93629535997), (93629535999, 93629536000)]
private def V_r43 : PLift (RootS F_r43 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 3)] I_r43 = true) := ⟨by decide +kernel⟩
private def c_w59 : PLift ((goW PATS 5 F_r43 (pp F_r43) (ps F_r43) 45 0 I_r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r43 45 0 5 :=
  (runS hP V_r43.down c_w59.down (by decide) (by decide))

private def F_r44 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 4)]
private def I_r44 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1861241960608), (1861241960610, 1861241960611), (1861241960614, 1861241960620), (1861241960623, 1861241960624), (1861241960626, 1861241960627), (2164829237613, 2164829237614), (2164829237616, 2164829237617), (2164829237620, 2164829237626), (2164829237629, 2164829237630), (2164829237632, 4026071198221), (4026071198223, 4026071198224), (4026071198227, 4026071198233), (4026071198236, 4026071198237), (4026071198239, 4026071198240)]
private def V_r44 : PLift (RootS F_r44 [(3, 2), (7, 1), (19, 1), (23, 2), (43, 4)] I_r44 = true) := ⟨by decide +kernel⟩
private def c_w60 : PLift ((goW PATS 5 F_r44 (pp F_r44) (ps F_r44) 45 0 I_r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r44 45 0 5 :=
  (runS hP V_r44.down c_w60.down (by decide) (by decide))

private def F_r45 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1)]
private def I_r45 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 537886724), (537886726, 537886727), (537886730, 537886736), (537886739, 537886740), (537886742, 537886743), (626247657, 626247658), (626247660, 626247661), (626247664, 626247670), (626247673, 626247674), (626247676, 1164134381), (1164134383, 1164134384), (1164134387, 1164134393), (1164134396, 1164134397), (1164134399, 1164134400)]
private def V_r45 : PLift (RootS F_r45 [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1)] I_r45 = true) := ⟨by decide +kernel⟩
private def c_w61 : PLift ((goW PATS 5 F_r45 (pp F_r45) (ps F_r45) 45 47 I_r45 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r46 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1), (47, 1)]
private def I_r46 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 26444811302), (26444811304, 26444811305), (26444811308, 26444811314), (26444811317, 26444811318), (26444811320, 26444811321), (29433639879, 29433639880), (29433639882, 29433639883), (29433639886, 29433639892), (29433639895, 29433639896), (29433639898, 55878451181), (55878451183, 55878451184), (55878451187, 55878451193), (55878451196, 55878451197), (55878451199, 55878451200)]
private def V_r46 : PLift (RootS F_r46 [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1), (47, 1)] I_r46 = true) := ⟨by decide +kernel⟩
private def c_w62 : PLift ((goW PATS 4 F_r46 (pp F_r46) (ps F_r46) 49 61 I_r46 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w63 : PLift ((goW PATS 4 F_r46 (pp F_r46) (ps F_r46) 61 0 I_r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r46 49 0 4 :=
  (ext_split (runS hP V_r46.down c_w62.down (by decide) (by decide)) (runS hP V_r46.down c_w63.down (by decide) (by decide)))

private def F_r47 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1), (47, 2)]
private def I_r47 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1244070266468), (1244070266470, 1244070266471), (1244070266474, 1244070266480), (1244070266483, 1244070266484), (1244070266486, 1244070266487), (1383381074313, 1383381074314), (1383381074316, 1383381074317), (1383381074320, 1383381074326), (1383381074329, 1383381074330), (1383381074332, 2627451340781), (2627451340783, 2627451340784), (2627451340787, 2627451340793), (2627451340796, 2627451340797), (2627451340799, 2627451340800)]
private def V_r47 : PLift (RootS F_r47 [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1), (47, 2)] I_r47 = true) := ⟨by decide +kernel⟩
private def c_w64 : PLift ((goW PATS 4 F_r47 (pp F_r47) (ps F_r47) 49 0 I_r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r47 49 0 4 :=
  (runS hP V_r47.down c_w64.down (by decide) (by decide))

private def F_r48 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1), (47, 3)]
private def I_r48 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 58472466659270), (58472466659272, 58472466659273), (58472466659276, 58472466659282), (58472466659285, 58472466659286), (58472466659288, 58472466659289), (65018910492711, 65018910492712), (65018910492714, 65018910492715), (65018910492718, 65018910492724), (65018910492727, 65018910492728), (65018910492730, 123491377151981), (123491377151983, 123491377151984), (123491377151987, 123491377151993), (123491377151996, 123491377151997), (123491377151999, 123491377152000)]
private def V_r48 : PLift (RootS F_r48 [(3, 2), (7, 1), (19, 1), (23, 3), (43, 1), (47, 3)] I_r48 = true) := ⟨by decide +kernel⟩
private def c_w65 : PLift ((goW PATS 4 F_r48 (pp F_r48) (ps F_r48) 49 0 I_r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r48 49 0 4 :=
  (runS hP V_r48.down c_w65.down (by decide) (by decide))

private def c_w66 : PLift ((goW PATS 5 F_r45 (pp F_r45) (ps F_r45) 49 0 I_r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r45 45 0 5 :=
  (ext_split (runS hP V_r45.down c_w61.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r45) (p := 47) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r45) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n45 hP, n46 hP, n47 hP]) (by decide)) (runS hP V_r45.down c_w66.down (by decide) (by decide))))

private def F_r49 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 2)]
private def I_r49 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 23155587530), (23155587532, 23155587533), (23155587536, 23155587542), (23155587545, 23155587546), (23155587548, 23155587549), (26928649251, 26928649252), (26928649254, 26928649255), (26928649258, 26928649264), (26928649267, 26928649268), (26928649270, 50084236781), (50084236783, 50084236784), (50084236787, 50084236793), (50084236796, 50084236797), (50084236799, 50084236800)]
private def V_r49 : PLift (RootS F_r49 [(3, 2), (7, 1), (19, 1), (23, 3), (43, 2)] I_r49 = true) := ⟨by decide +kernel⟩
private def c_w67 : PLift ((goW PATS 5 F_r49 (pp F_r49) (ps F_r49) 45 0 I_r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r49 45 0 5 :=
  (runS hP V_r49.down c_w67.down (by decide) (by decide))

private def F_r50 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 3)]
private def I_r50 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 995716722188), (995716722190, 995716722191), (995716722194, 995716722200), (995716722203, 995716722204), (995716722206, 995716722207), (1157931917793, 1157931917794), (1157931917796, 1157931917797), (1157931917800, 1157931917806), (1157931917809, 1157931917810), (1157931917812, 2153648639981), (2153648639983, 2153648639984), (2153648639987, 2153648639993), (2153648639996, 2153648639997), (2153648639999, 2153648640000)]
private def V_r50 : PLift (RootS F_r50 [(3, 2), (7, 1), (19, 1), (23, 3), (43, 3)] I_r50 = true) := ⟨by decide +kernel⟩
private def c_w68 : PLift ((goW PATS 5 F_r50 (pp F_r50) (ps F_r50) 45 0 I_r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r50 45 0 5 :=
  (runS hP V_r50.down c_w68.down (by decide) (by decide))

private def F_r51 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 4), (43, 1)]
private def I_r51 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 12371486590), (12371486592, 12371486593), (12371486596, 12371486602), (12371486605, 12371486606), (12371486608, 12371486609), (14403696111, 14403696112), (14403696114, 14403696115), (14403696118, 14403696124), (14403696127, 14403696128), (14403696130, 26775182701), (26775182703, 26775182704), (26775182707, 26775182713), (26775182716, 26775182717), (26775182719, 26775182720)]
private def V_r51 : PLift (RootS F_r51 [(3, 2), (7, 1), (19, 1), (23, 4), (43, 1)] I_r51 = true) := ⟨by decide +kernel⟩
private def c_w69 : PLift ((goW PATS 5 F_r51 (pp F_r51) (ps F_r51) 45 47 I_r51 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r52 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 4), (43, 1), (47, 1)]
private def I_r52 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 608235053324), (608235053326, 608235053327), (608235053330, 608235053336), (608235053339, 608235053340), (608235053342, 608235053343), (676973717217, 676973717218), (676973717220, 676973717221), (676973717224, 676973717230), (676973717233, 676973717234), (676973717236, 1285208770541), (1285208770543, 1285208770544), (1285208770547, 1285208770553), (1285208770556, 1285208770557), (1285208770559, 1285208770560)]
private def V_r52 : PLift (RootS F_r52 [(3, 2), (7, 1), (19, 1), (23, 4), (43, 1), (47, 1)] I_r52 = true) := ⟨by decide +kernel⟩
private def c_w70 : PLift ((goW PATS 4 F_r52 (pp F_r52) (ps F_r52) 49 0 I_r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r52 49 0 4 :=
  (runS hP V_r52.down c_w70.down (by decide) (by decide))

private def F_r53 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 4), (43, 1), (47, 2)]
private def I_r53 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 28613822689822), (28613822689824, 28613822689825), (28613822689828, 28613822689834), (28613822689837, 28613822689838), (28613822689840, 28613822689841), (31817764709199, 31817764709200), (31817764709202, 31817764709203), (31817764709206, 31817764709212), (31817764709215, 31817764709216), (31817764709218, 60431587399021), (60431587399023, 60431587399024), (60431587399027, 60431587399033), (60431587399036, 60431587399037), (60431587399039, 60431587399040)]
private def V_r53 : PLift (RootS F_r53 [(3, 2), (7, 1), (19, 1), (23, 4), (43, 1), (47, 2)] I_r53 = true) := ⟨by decide +kernel⟩
private def c_w71 : PLift ((goW PATS 4 F_r53 (pp F_r53) (ps F_r53) 49 0 I_r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r53 49 0 4 :=
  (runS hP V_r53.down c_w71.down (by decide) (by decide))

private def c_w72 : PLift ((goW PATS 5 F_r51 (pp F_r51) (ps F_r51) 49 0 I_r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r51 45 0 5 :=
  (ext_split (runS hP V_r51.down c_w69.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r51) (p := 47) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r51) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n51 hP, n52 hP]) (by decide)) (runS hP V_r51.down c_w72.down (by decide) (by decide))))

private def F_r54 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 4), (43, 2)]
private def I_r54 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 532582451048), (532582451050, 532582451051), (532582451054, 532582451060), (532582451063, 532582451064), (532582451066, 532582451067), (619358932773, 619358932774), (619358932776, 619358932777), (619358932780, 619358932786), (619358932789, 619358932790), (619358932792, 1151941383821), (1151941383823, 1151941383824), (1151941383827, 1151941383833), (1151941383836, 1151941383837), (1151941383839, 1151941383840)]
private def V_r54 : PLift (RootS F_r54 [(3, 2), (7, 1), (19, 1), (23, 4), (43, 2)] I_r54 = true) := ⟨by decide +kernel⟩
private def c_w73 : PLift ((goW PATS 5 F_r54 (pp F_r54) (ps F_r54) 45 0 I_r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r54 45 0 5 :=
  (runS hP V_r54.down c_w73.down (by decide) (by decide))

private def F_r55 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 1), (23, 5), (43, 1)]
private def I_r55 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 284544283508), (284544283510, 284544283511), (284544283514, 284544283520), (284544283523, 284544283524), (284544283526, 284544283527), (331285010553, 331285010554), (331285010556, 331285010557), (331285010560, 331285010566), (331285010569, 331285010570), (331285010572, 615829294061), (615829294063, 615829294064), (615829294067, 615829294073), (615829294076, 615829294077), (615829294079, 615829294080)]
private def V_r55 : PLift (RootS F_r55 [(3, 2), (7, 1), (19, 1), (23, 5), (43, 1)] I_r55 = true) := ⟨by decide +kernel⟩
private def c_w74 : PLift ((goW PATS 5 F_r55 (pp F_r55) (ps F_r55) 45 0 I_r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r55 45 0 5 :=
  (runS hP V_r55.down c_w74.down (by decide) (by decide))

private def F_r56 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1)]
private def I_r56 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 19350098), (19350100, 19350101), (19350104, 19350110), (19350113, 19350114), (19350116, 19350117), (22492827, 22492828), (22492830, 22492831), (22492834, 22492840), (22492843, 22492844), (22492846, 41842925), (41842927, 41842928), (41842931, 41842937), (41842940, 41842941), (41842943, 41842944)]
private def V_r56 : PLift (RootS F_r56 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1)] I_r56 = true) := ⟨by decide +kernel⟩
private def c_w75 : PLift ((goW PATS 5 F_r56 (pp F_r56) (ps F_r56) 45 47 I_r56 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r57 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1)]
private def I_r57 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 951298424), (951298426, 951298427), (951298430, 951298436), (951298439, 951298440), (951298442, 951298443), (1057162869, 1057162870), (1057162872, 1057162873), (1057162876, 1057162882), (1057162885, 1057162886), (1057162888, 2008461293), (2008461295, 2008461296), (2008461299, 2008461305), (2008461308, 2008461309), (2008461311, 2008461312)]
private def V_r57 : PLift (RootS F_r57 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1)] I_r57 = true) := ⟨by decide +kernel⟩
private def c_w76 : PLift ((goW PATS 4 F_r57 (pp F_r57) (ps F_r57) 49 59 I_r57 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r58 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 1)]
private def I_r58 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 58135069430), (58135069432, 58135069433), (58135069436, 58135069442), (58135069445, 58135069446), (58135069448, 58135069449), (62372609271, 62372609272), (62372609274, 62372609275), (62372609278, 62372609284), (62372609287, 62372609288), (62372609290, 120507678701), (120507678703, 120507678704), (120507678707, 120507678713), (120507678716, 120507678717), (120507678719, 120507678720)]
private def V_r58 : PLift (RootS F_r58 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 1)] I_r58 = true) := ⟨by decide +kernel⟩
private def c_w77 : PLift ((goW PATS 3 F_r58 (pp F_r58) (ps F_r58) 61 79 I_r58 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w78 : PLift ((goW PATS 3 F_r58 (pp F_r58) (ps F_r58) 79 0 I_r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r58 61 0 3 :=
  (ext_split (runS hP V_r58.down c_w77.down (by decide) (by decide)) (runS hP V_r58.down c_w78.down (by decide) (by decide)))

private def F_r59 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 2)]
private def I_r59 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3431977558784), (3431977558786, 3431977558787), (3431977558790, 3431977558796), (3431977558799, 3431977558800), (3431977558802, 3431977558803), (3679983946989, 3679983946990), (3679983946992, 3679983946993), (3679983946996, 3679983947002), (3679983947005, 3679983947006), (3679983947008, 7111961505773), (7111961505775, 7111961505776), (7111961505779, 7111961505785), (7111961505788, 7111961505789), (7111961505791, 7111961505792)]
private def V_r59 : PLift (RootS F_r59 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 2)] I_r59 = true) := ⟨by decide +kernel⟩
private def c_w79 : PLift ((goW PATS 3 F_r59 (pp F_r59) (ps F_r59) 61 0 I_r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r59 61 0 3 :=
  (runS hP V_r59.down c_w79.down (by decide) (by decide))

private def F_r60 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 3)]
private def I_r60 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3431977558784), (3431977558786, 3431977558787), (3431977558790, 3431977558796), (3431977558799, 3431977558800), (3431977558802, 3431977558803), (3679983946989, 3679983946990), (3679983946992, 3679983946993), (3679983946996, 3679983947002), (3679983947005, 3679983947006), (3679983947008, 7111961505773), (7111961505775, 7111961505776), (7111961505779, 7111961505785), (7111961505788, 7111961505789), (7111961505791, 7111961505792)]
private def V_r60 : PLift (RootS F_r60 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 2)] I_r60 = true) := ⟨by decide +kernel⟩
private def c_w80 : PLift ((goW PATS 3 F_r60 (pp F_r60) (ps F_r60) 61 0 I_r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r60 61 0 3 :=
  (runS hP V_r60.down c_w80.down (by decide) (by decide))

private def F_r61 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (61, 1)]
private def I_r61 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 60037666316), (60037666318, 60037666319), (60037666322, 60037666328), (60037666331, 60037666332), (60037666334, 60037666335), (64486935009, 64486935010), (64486935012, 64486935013), (64486935016, 64486935022), (64486935025, 64486935026), (64486935028, 124524601325), (124524601327, 124524601328), (124524601331, 124524601337), (124524601340, 124524601341), (124524601343, 124524601344)]
private def V_r61 : PLift (RootS F_r61 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (61, 1)] I_r61 = true) := ⟨by decide +kernel⟩
private def c_w81 : PLift ((goW PATS 3 F_r61 (pp F_r61) (ps F_r61) 63 0 I_r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r61 63 0 3 :=
  (runS hP V_r61.down c_w81.down (by decide) (by decide))

private def F_r62 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (61, 2)]
private def I_r62 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3664306107728), (3664306107730, 3664306107731), (3664306107734, 3664306107740), (3664306107743, 3664306107744), (3664306107746, 3664306107747), (3933703035549, 3933703035550), (3933703035552, 3933703035553), (3933703035556, 3933703035562), (3933703035565, 3933703035566), (3933703035568, 7598009143277), (7598009143279, 7598009143280), (7598009143283, 7598009143289), (7598009143292, 7598009143293), (7598009143295, 7598009143296)]
private def V_r62 : PLift (RootS F_r62 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (61, 2)] I_r62 = true) := ⟨by decide +kernel⟩
private def c_w82 : PLift ((goW PATS 3 F_r62 (pp F_r62) (ps F_r62) 63 0 I_r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r62 63 0 3 :=
  (runS hP V_r62.down c_w82.down (by decide) (by decide))

private def F_r63 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (61, 3)]
private def I_r63 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3664306107728), (3664306107730, 3664306107731), (3664306107734, 3664306107740), (3664306107743, 3664306107744), (3664306107746, 3664306107747), (3933703035549, 3933703035550), (3933703035552, 3933703035553), (3933703035556, 3933703035562), (3933703035565, 3933703035566), (3933703035568, 7598009143277), (7598009143279, 7598009143280), (7598009143283, 7598009143289), (7598009143292, 7598009143293), (7598009143295, 7598009143296)]
private def V_r63 : PLift (RootS F_r63 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (61, 2)] I_r63 = true) := ⟨by decide +kernel⟩
private def c_w83 : PLift ((goW PATS 3 F_r63 (pp F_r63) (ps F_r63) 63 0 I_r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r63 63 0 3 :=
  (runS hP V_r63.down c_w83.down (by decide) (by decide))

private def c_w84 : PLift ((goW PATS 4 F_r57 (pp F_r57) (ps F_r57) 63 0 I_r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r57 49 0 4 :=
  (ext_split (ext_split (runS hP V_r57.down c_w76.down (by decide) (by decide)) (ext_peel (fs := F_r57) (p := 59) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r57) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n56 hP, n57 hP, n58 hP]) (by decide))) (ext_split (ext_peel (fs := F_r57) (p := 61) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r57) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n59 hP, n60 hP, n61 hP]) (by decide)) (runS hP V_r57.down c_w84.down (by decide) (by decide))))

private def F_r64 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 2)]
private def I_r64 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 44752869746), (44752869748, 44752869749), (44752869752, 44752869758), (44752869761, 44752869762), (44752869764, 44752869765), (49686654843, 49686654844), (49686654846, 49686654847), (49686654850, 49686654856), (49686654859, 49686654860), (49686654862, 94439524589), (94439524591, 94439524592), (94439524595, 94439524601), (94439524604, 94439524605), (94439524607, 94439524608)]
private def V_r64 : PLift (RootS F_r64 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 2)] I_r64 = true) := ⟨by decide +kernel⟩
private def c_w85 : PLift ((goW PATS 4 F_r64 (pp F_r64) (ps F_r64) 49 59 I_r64 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r65 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 2), (59, 1)]
private def I_r65 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2734858840724), (2734858840726, 2734858840727), (2734858840730, 2734858840736), (2734858840739, 2734858840740), (2734858840742, 2734858840743), (2931512635737, 2931512635738), (2931512635740, 2931512635741), (2931512635744, 2931512635750), (2931512635753, 2931512635754), (2931512635756, 5666371476461), (5666371476463, 5666371476464), (5666371476467, 5666371476473), (5666371476476, 5666371476477), (5666371476479, 5666371476480)]
private def V_r65 : PLift (RootS F_r65 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 2), (59, 1)] I_r65 = true) := ⟨by decide +kernel⟩
private def c_w86 : PLift ((goW PATS 3 F_r65 (pp F_r65) (ps F_r65) 61 0 I_r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r65 61 0 3 :=
  (runS hP V_r65.down c_w86.down (by decide) (by decide))

private def F_r66 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 2), (59, 2)]
private def I_r66 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2734858840724), (2734858840726, 2734858840727), (2734858840730, 2734858840736), (2734858840739, 2734858840740), (2734858840742, 2734858840743), (2931512635737, 2931512635738), (2931512635740, 2931512635741), (2931512635744, 2931512635750), (2931512635753, 2931512635754), (2931512635756, 5666371476461), (5666371476463, 5666371476464), (5666371476467, 5666371476473), (5666371476476, 5666371476477), (5666371476479, 5666371476480)]
private def V_r66 : PLift (RootS F_r66 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 2), (59, 1)] I_r66 = true) := ⟨by decide +kernel⟩
private def c_w87 : PLift ((goW PATS 3 F_r66 (pp F_r66) (ps F_r66) 61 0 I_r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r66 61 0 3 :=
  (runS hP V_r66.down c_w87.down (by decide) (by decide))

private def c_w88 : PLift ((goW PATS 4 F_r64 (pp F_r64) (ps F_r64) 61 71 I_r64 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w89 : PLift ((goW PATS 4 F_r64 (pp F_r64) (ps F_r64) 71 0 I_r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r64 49 0 4 :=
  (ext_split (ext_split (runS hP V_r64.down c_w85.down (by decide) (by decide)) (ext_peel (fs := F_r64) (p := 59) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r64) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n63 hP, n64 hP]) (by decide))) (ext_split (runS hP V_r64.down c_w88.down (by decide) (by decide)) (runS hP V_r64.down c_w89.down (by decide) (by decide))))

private def F_r67 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 3)]
private def I_r67 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2103426721880), (2103426721882, 2103426721883), (2103426721886, 2103426721892), (2103426721895, 2103426721896), (2103426721898, 2103426721899), (2335272777621, 2335272777622), (2335272777624, 2335272777625), (2335272777628, 2335272777634), (2335272777637, 2335272777638), (2335272777640, 4438699499501), (4438699499503, 4438699499504), (4438699499507, 4438699499513), (4438699499516, 4438699499517), (4438699499519, 4438699499520)]
private def V_r67 : PLift (RootS F_r67 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 3)] I_r67 = true) := ⟨by decide +kernel⟩
private def c_w90 : PLift ((goW PATS 4 F_r67 (pp F_r67) (ps F_r67) 49 0 I_r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r67 49 0 4 :=
  (runS hP V_r67.down c_w90.down (by decide) (by decide))

private def F_r68 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 4)]
private def I_r68 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 98861097772178), (98861097772180, 98861097772181), (98861097772184, 98861097772190), (98861097772193, 98861097772194), (98861097772196, 98861097772197), (109757820548187, 109757820548188), (109757820548190, 109757820548191), (109757820548194, 109757820548200), (109757820548203, 109757820548204), (109757820548206, 208618918320365), (208618918320367, 208618918320368), (208618918320371, 208618918320377), (208618918320380, 208618918320381), (208618918320383, 208618918320384)]
private def V_r68 : PLift (RootS F_r68 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 4)] I_r68 = true) := ⟨by decide +kernel⟩
private def c_w91 : PLift ((goW PATS 4 F_r68 (pp F_r68) (ps F_r68) 49 0 I_r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r68 49 0 4 :=
  (runS hP V_r68.down c_w91.down (by decide) (by decide))

private def c_w92 : PLift ((goW PATS 5 F_r56 (pp F_r56) (ps F_r56) 49 0 I_r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r56 45 0 5 :=
  (ext_split (runS hP V_r56.down c_w75.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r56) (p := 47) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r56) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n62 hP, n65 hP, n66 hP, n67 hP]) (by decide)) (runS hP V_r56.down c_w92.down (by decide) (by decide))))

private def F_r69 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2)]
private def I_r69 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 833005988), (833005990, 833005991), (833005994, 833006000), (833006003, 833006004), (833006006, 833006007), (967191561, 967191562), (967191564, 967191565), (967191568, 967191574), (967191577, 967191578), (967191580, 1800197549), (1800197551, 1800197552), (1800197555, 1800197561), (1800197564, 1800197565), (1800197567, 1800197568)]
private def V_r69 : PLift (RootS F_r69 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2)] I_r69 = true) := ⟨by decide +kernel⟩
private def c_w93 : PLift ((goW PATS 5 F_r69 (pp F_r69) (ps F_r69) 45 47 I_r69 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r70 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 1)]
private def I_r70 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 40951479878), (40951479880, 40951479881), (40951479884, 40951479890), (40951479893, 40951479894), (40951479896, 40951479897), (45458003367, 45458003368), (45458003370, 45458003371), (45458003374, 45458003380), (45458003383, 45458003384), (45458003386, 86409483245), (86409483247, 86409483248), (86409483251, 86409483257), (86409483260, 86409483261), (86409483263, 86409483264)]
private def V_r70 : PLift (RootS F_r70 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 1)] I_r70 = true) := ⟨by decide +kernel⟩
private def c_w94 : PLift ((goW PATS 4 F_r70 (pp F_r70) (ps F_r70) 49 59 I_r70 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r71 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 1), (59, 1)]
private def I_r71 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2502546797168), (2502546797170, 2502546797171), (2502546797174, 2502546797180), (2502546797183, 2502546797184), (2502546797186, 2502546797187), (2682022198653, 2682022198654), (2682022198656, 2682022198657), (2682022198660, 2682022198666), (2682022198669, 2682022198670), (2682022198672, 5184568995821), (5184568995823, 5184568995824), (5184568995827, 5184568995833), (5184568995836, 5184568995837), (5184568995839, 5184568995840)]
private def V_r71 : PLift (RootS F_r71 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 1), (59, 1)] I_r71 = true) := ⟨by decide +kernel⟩
private def c_w95 : PLift ((goW PATS 3 F_r71 (pp F_r71) (ps F_r71) 61 0 I_r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r71 61 0 3 :=
  (runS hP V_r71.down c_w95.down (by decide) (by decide))

private def F_r72 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 1), (59, 2)]
private def I_r72 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2502546797168), (2502546797170, 2502546797171), (2502546797174, 2502546797180), (2502546797183, 2502546797184), (2502546797186, 2502546797187), (2682022198653, 2682022198654), (2682022198656, 2682022198657), (2682022198660, 2682022198666), (2682022198669, 2682022198670), (2682022198672, 5184568995821), (5184568995823, 5184568995824), (5184568995827, 5184568995833), (5184568995836, 5184568995837), (5184568995839, 5184568995840)]
private def V_r72 : PLift (RootS F_r72 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 1), (59, 1)] I_r72 = true) := ⟨by decide +kernel⟩
private def c_w96 : PLift ((goW PATS 3 F_r72 (pp F_r72) (ps F_r72) 61 0 I_r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r72 61 0 3 :=
  (runS hP V_r72.down c_w96.down (by decide) (by decide))

private def c_w97 : PLift ((goW PATS 4 F_r70 (pp F_r70) (ps F_r70) 61 71 I_r70 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w98 : PLift ((goW PATS 4 F_r70 (pp F_r70) (ps F_r70) 71 0 I_r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r70 49 0 4 :=
  (ext_split (ext_split (runS hP V_r70.down c_w94.down (by decide) (by decide)) (ext_peel (fs := F_r70) (p := 59) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r70) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n69 hP, n70 hP]) (by decide))) (ext_split (runS hP V_r70.down c_w97.down (by decide) (by decide)) (runS hP V_r70.down c_w98.down (by decide) (by decide))))

private def F_r73 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 2)]
private def I_r73 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1926519752708), (1926519752710, 1926519752711), (1926519752714, 1926519752720), (1926519752723, 1926519752724), (1926519752726, 1926519752727), (2136526158249, 2136526158250), (2136526158252, 2136526158253), (2136526158256, 2136526158262), (2136526158265, 2136526158266), (2136526158268, 4063045910957), (4063045910959, 4063045910960), (4063045910963, 4063045910969), (4063045910972, 4063045910973), (4063045910975, 4063045910976)]
private def V_r73 : PLift (RootS F_r73 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 2)] I_r73 = true) := ⟨by decide +kernel⟩
private def c_w99 : PLift ((goW PATS 4 F_r73 (pp F_r73) (ps F_r73) 49 0 I_r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r73 49 0 4 :=
  (runS hP V_r73.down c_w99.down (by decide) (by decide))

private def F_r74 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 3)]
private def I_r74 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 90548228575718), (90548228575720, 90548228575721), (90548228575724, 90548228575730), (90548228575733, 90548228575734), (90548228575736, 90548228575737), (100416729437703, 100416729437704), (100416729437706, 100416729437707), (100416729437710, 100416729437716), (100416729437719, 100416729437720), (100416729437722, 190964958013421), (190964958013423, 190964958013424), (190964958013427, 190964958013433), (190964958013436, 190964958013437), (190964958013439, 190964958013440)]
private def V_r74 : PLift (RootS F_r74 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 2), (47, 3)] I_r74 = true) := ⟨by decide +kernel⟩
private def c_w100 : PLift ((goW PATS 4 F_r74 (pp F_r74) (ps F_r74) 49 0 I_r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r74 49 0 4 :=
  (runS hP V_r74.down c_w100.down (by decide) (by decide))

private def c_w101 : PLift ((goW PATS 5 F_r69 (pp F_r69) (ps F_r69) 49 0 I_r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r69 45 0 5 :=
  (ext_split (runS hP V_r69.down c_w93.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r69) (p := 47) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r69) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n71 hP, n72 hP, n73 hP]) (by decide)) (runS hP V_r69.down c_w101.down (by decide) (by decide))))

private def F_r75 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 3)]
private def I_r75 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 35820209258), (35820209260, 35820209261), (35820209264, 35820209270), (35820209273, 35820209274), (35820209276, 35820209277), (41589237123, 41589237124), (41589237126, 41589237127), (41589237130, 41589237136), (41589237139, 41589237140), (41589237142, 77409446381), (77409446383, 77409446384), (77409446387, 77409446393), (77409446396, 77409446397), (77409446399, 77409446400)]
private def V_r75 : PLift (RootS F_r75 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 3)] I_r75 = true) := ⟨by decide +kernel⟩
private def c_w102 : PLift ((goW PATS 5 F_r75 (pp F_r75) (ps F_r75) 45 0 I_r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r75 45 0 5 :=
  (runS hP V_r75.down c_w102.down (by decide) (by decide))

private def F_r76 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 4)]
private def I_r76 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1540269949868), (1540269949870, 1540269949871), (1540269949874, 1540269949880), (1540269949883, 1540269949884), (1540269949886, 1540269949887), (1788337196289, 1788337196290), (1788337196292, 1788337196293), (1788337196296, 1788337196302), (1788337196305, 1788337196306), (1788337196308, 3328607146157), (3328607146159, 3328607146160), (3328607146163, 3328607146169), (3328607146172, 3328607146173), (3328607146175, 3328607146176)]
private def V_r76 : PLift (RootS F_r76 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 4)] I_r76 = true) := ⟨by decide +kernel⟩
private def c_w103 : PLift ((goW PATS 5 F_r76 (pp F_r76) (ps F_r76) 45 0 I_r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r76 45 0 5 :=
  (runS hP V_r76.down c_w103.down (by decide) (by decide))

private def F_r77 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1)]
private def I_r77 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 446796128), (446796130, 446796131), (446796134, 446796140), (446796143, 446796144), (446796146, 446796147), (517335021, 517335022), (517335024, 517335025), (517335028, 517335034), (517335037, 517335038), (517335040, 964131149), (964131151, 964131152), (964131155, 964131161), (964131164, 964131165), (964131167, 964131168)]
private def V_r77 : PLift (RootS F_r77 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1)] I_r77 = true) := ⟨by decide +kernel⟩
private def c_w104 : PLift ((goW PATS 5 F_r77 (pp F_r77) (ps F_r77) 45 47 I_r77 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r78 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 1)]
private def I_r78 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 21963550058), (21963550060, 21963550061), (21963550064, 21963550070), (21963550073, 21963550074), (21963550076, 21963550077), (24314745987, 24314745988), (24314745990, 24314745991), (24314745994, 24314746000), (24314746003, 24314746004), (24314746006, 46278296045), (46278296047, 46278296048), (46278296051, 46278296057), (46278296060, 46278296061), (46278296063, 46278296064)]
private def V_r78 : PLift (RootS F_r78 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 1)] I_r78 = true) := ⟨by decide +kernel⟩
private def c_w105 : PLift ((goW PATS 4 F_r78 (pp F_r78) (ps F_r78) 49 59 I_r78 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r79 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 1), (59, 1)]
private def I_r79 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1342127750588), (1342127750590, 1342127750591), (1342127750594, 1342127750600), (1342127750603, 1342127750604), (1342127750606, 1342127750607), (1434570013233, 1434570013234), (1434570013236, 1434570013237), (1434570013240, 1434570013246), (1434570013249, 1434570013250), (1434570013252, 2776697763821), (2776697763823, 2776697763824), (2776697763827, 2776697763833), (2776697763836, 2776697763837), (2776697763839, 2776697763840)]
private def V_r79 : PLift (RootS F_r79 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 1), (59, 1)] I_r79 = true) := ⟨by decide +kernel⟩
private def c_w106 : PLift ((goW PATS 3 F_r79 (pp F_r79) (ps F_r79) 61 0 I_r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r79 61 0 3 :=
  (runS hP V_r79.down c_w106.down (by decide) (by decide))

private def F_r80 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 1), (59, 2)]
private def I_r80 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1342127750588), (1342127750590, 1342127750591), (1342127750594, 1342127750600), (1342127750603, 1342127750604), (1342127750606, 1342127750607), (1434570013233, 1434570013234), (1434570013236, 1434570013237), (1434570013240, 1434570013246), (1434570013249, 1434570013250), (1434570013252, 2776697763821), (2776697763823, 2776697763824), (2776697763827, 2776697763833), (2776697763836, 2776697763837), (2776697763839, 2776697763840)]
private def V_r80 : PLift (RootS F_r80 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 1), (59, 1)] I_r80 = true) := ⟨by decide +kernel⟩
private def c_w107 : PLift ((goW PATS 3 F_r80 (pp F_r80) (ps F_r80) 61 0 I_r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r80 61 0 3 :=
  (runS hP V_r80.down c_w107.down (by decide) (by decide))

private def c_w108 : PLift ((goW PATS 4 F_r78 (pp F_r78) (ps F_r78) 61 67 I_r78 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w109 : PLift ((goW PATS 4 F_r78 (pp F_r78) (ps F_r78) 67 0 I_r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r78 49 0 4 :=
  (ext_split (ext_split (runS hP V_r78.down c_w105.down (by decide) (by decide)) (ext_peel (fs := F_r78) (p := 59) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r78) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n77 hP, n78 hP]) (by decide))) (ext_split (runS hP V_r78.down c_w108.down (by decide) (by decide)) (runS hP V_r78.down c_w109.down (by decide) (by decide))))

private def F_r81 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 2)]
private def I_r81 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1033250984768), (1033250984770, 1033250984771), (1033250984774, 1033250984780), (1033250984783, 1033250984784), (1033250984786, 1033250984787), (1142793061389, 1142793061390), (1142793061392, 1142793061393), (1142793061396, 1142793061402), (1142793061405, 1142793061406), (1142793061408, 2176044046157), (2176044046159, 2176044046160), (2176044046163, 2176044046169), (2176044046172, 2176044046173), (2176044046175, 2176044046176)]
private def V_r81 : PLift (RootS F_r81 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 2)] I_r81 = true) := ⟨by decide +kernel⟩
private def c_w110 : PLift ((goW PATS 4 F_r81 (pp F_r81) (ps F_r81) 49 71 I_r81 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w111 : PLift ((goW PATS 4 F_r81 (pp F_r81) (ps F_r81) 71 0 I_r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r81 49 0 4 :=
  (ext_split (runS hP V_r81.down c_w110.down (by decide) (by decide)) (runS hP V_r81.down c_w111.down (by decide) (by decide)))

private def F_r82 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 3)]
private def I_r82 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 48563760416138), (48563760416140, 48563760416141), (48563760416144, 48563760416150), (48563760416153, 48563760416154), (48563760416156, 48563760416157), (53711273885283, 53711273885284), (53711273885286, 53711273885287), (53711273885290, 53711273885296), (53711273885299, 53711273885300), (53711273885302, 102275034301421), (102275034301423, 102275034301424), (102275034301427, 102275034301433), (102275034301436, 102275034301437), (102275034301439, 102275034301440)]
private def V_r82 : PLift (RootS F_r82 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 1), (47, 3)] I_r82 = true) := ⟨by decide +kernel⟩
private def c_w112 : PLift ((goW PATS 4 F_r82 (pp F_r82) (ps F_r82) 49 0 I_r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r82 49 0 4 :=
  (runS hP V_r82.down c_w112.down (by decide) (by decide))

private def c_w113 : PLift ((goW PATS 5 F_r77 (pp F_r77) (ps F_r77) 49 0 I_r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r77 45 0 5 :=
  (ext_split (runS hP V_r77.down c_w104.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r77) (p := 47) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r77) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n79 hP, n80 hP, n81 hP]) (by decide)) (runS hP V_r77.down c_w113.down (by decide) (by decide))))

private def F_r83 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 2)]
private def I_r83 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 19234146374), (19234146376, 19234146377), (19234146380, 19234146386), (19234146389, 19234146390), (19234146392, 19234146393), (22245405903, 22245405904), (22245405906, 22245405907), (22245405910, 22245405916), (22245405919, 22245405920), (22245405922, 41479552277), (41479552279, 41479552280), (41479552283, 41479552289), (41479552292, 41479552293), (41479552295, 41479552296)]
private def V_r83 : PLift (RootS F_r83 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 2)] I_r83 = true) := ⟨by decide +kernel⟩
private def c_w114 : PLift ((goW PATS 5 F_r83 (pp F_r83) (ps F_r83) 45 47 I_r83 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r84 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 2), (47, 1)]
private def I_r84 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 945484432748), (945484432750, 945484432751), (945484432754, 945484432760), (945484432763, 945484432764), (945484432766, 945484432767), (1045534077441, 1045534077442), (1045534077444, 1045534077445), (1045534077448, 1045534077454), (1045534077457, 1045534077458), (1045534077460, 1991018510189), (1991018510191, 1991018510192), (1991018510195, 1991018510201), (1991018510204, 1991018510205), (1991018510207, 1991018510208)]
private def V_r84 : PLift (RootS F_r84 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 2), (47, 1)] I_r84 = true) := ⟨by decide +kernel⟩
private def c_w115 : PLift ((goW PATS 4 F_r84 (pp F_r84) (ps F_r84) 49 71 I_r84 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w116 : PLift ((goW PATS 4 F_r84 (pp F_r84) (ps F_r84) 71 0 I_r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r84 49 0 4 :=
  (ext_split (runS hP V_r84.down c_w115.down (by decide) (by decide)) (runS hP V_r84.down c_w116.down (by decide) (by decide)))

private def F_r85 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 2), (47, 2)]
private def I_r85 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 945484432748), (945484432750, 945484432751), (945484432754, 945484432760), (945484432763, 945484432764), (945484432766, 945484432767), (1045534077441, 1045534077442), (1045534077444, 1045534077445), (1045534077448, 1045534077454), (1045534077457, 1045534077458), (1045534077460, 1991018510189), (1991018510191, 1991018510192), (1991018510195, 1991018510201), (1991018510204, 1991018510205), (1991018510207, 1991018510208)]
private def V_r85 : PLift (RootS F_r85 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 2), (47, 1)] I_r85 = true) := ⟨by decide +kernel⟩
private def c_w117 : PLift ((goW PATS 4 F_r85 (pp F_r85) (ps F_r85) 49 0 I_r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r85 49 0 4 :=
  (runS hP V_r85.down c_w117.down (by decide) (by decide))

private def c_w118 : PLift ((goW PATS 5 F_r83 (pp F_r83) (ps F_r83) 49 0 I_r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r83 45 0 5 :=
  (ext_split (runS hP V_r83.down c_w114.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r83) (p := 47) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r83) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n83 hP, n84 hP]) (by decide)) (runS hP V_r83.down c_w118.down (by decide) (by decide))))

private def F_r86 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 3)]
private def I_r86 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 827090206952), (827090206954, 827090206955), (827090206958, 827090206964), (827090206967, 827090206968), (827090206970, 827090206971), (956552453829, 956552453830), (956552453832, 956552453833), (956552453836, 956552453842), (956552453845, 956552453846), (956552453848, 1783642660781), (1783642660783, 1783642660784), (1783642660787, 1783642660793), (1783642660796, 1783642660797), (1783642660799, 1783642660800)]
private def V_r86 : PLift (RootS F_r86 [(3, 2), (7, 1), (19, 2), (23, 2), (43, 3)] I_r86 = true) := ⟨by decide +kernel⟩
private def c_w119 : PLift ((goW PATS 5 F_r86 (pp F_r86) (ps F_r86) 45 0 I_r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r86 45 0 5 :=
  (runS hP V_r86.down c_w119.down (by decide) (by decide))

private def F_r87 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 3), (43, 1)]
private def I_r87 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 10278054818), (10278054820, 10278054821), (10278054824, 10278054830), (10278054833, 10278054834), (10278054836, 10278054837), (11898705483, 11898705484), (11898705486, 11898705487), (11898705490, 11898705496), (11898705499, 11898705500), (11898705502, 22176760301), (22176760303, 22176760304), (22176760307, 22176760313), (22176760316, 22176760317), (22176760319, 22176760320)]
private def V_r87 : PLift (RootS F_r87 [(3, 2), (7, 1), (19, 2), (23, 3), (43, 1)] I_r87 = true) := ⟨by decide +kernel⟩
private def c_w120 : PLift ((goW PATS 5 F_r87 (pp F_r87) (ps F_r87) 45 47 I_r87 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r88 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 3), (43, 1), (47, 1)]
private def I_r88 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 505245337640), (505245337642, 505245337643), (505245337646, 505245337652), (505245337655, 505245337656), (505245337658, 505245337659), (559239157701, 559239157702), (559239157704, 559239157705), (559239157708, 559239157714), (559239157717, 559239157718), (559239157720, 1064484495341), (1064484495343, 1064484495344), (1064484495347, 1064484495353), (1064484495356, 1064484495357), (1064484495359, 1064484495360)]
private def V_r88 : PLift (RootS F_r88 [(3, 2), (7, 1), (19, 2), (23, 3), (43, 1), (47, 1)] I_r88 = true) := ⟨by decide +kernel⟩
private def c_w121 : PLift ((goW PATS 4 F_r88 (pp F_r88) (ps F_r88) 49 61 I_r88 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w122 : PLift ((goW PATS 4 F_r88 (pp F_r88) (ps F_r88) 61 0 I_r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r88 49 0 4 :=
  (ext_split (runS hP V_r88.down c_w121.down (by decide) (by decide)) (runS hP V_r88.down c_w122.down (by decide) (by decide)))

private def F_r89 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 3), (43, 1), (47, 2)]
private def I_r89 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 23768707630274), (23768707630276, 23768707630277), (23768707630280, 23768707630286), (23768707630289, 23768707630290), (23768707630292, 23768707630293), (26284240411947, 26284240411948), (26284240411950, 26284240411951), (26284240411954, 26284240411960), (26284240411963, 26284240411964), (26284240411966, 50052948042221), (50052948042223, 50052948042224), (50052948042227, 50052948042233), (50052948042236, 50052948042237), (50052948042239, 50052948042240)]
private def V_r89 : PLift (RootS F_r89 [(3, 2), (7, 1), (19, 2), (23, 3), (43, 1), (47, 2)] I_r89 = true) := ⟨by decide +kernel⟩
private def c_w123 : PLift ((goW PATS 4 F_r89 (pp F_r89) (ps F_r89) 49 0 I_r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r89 49 0 4 :=
  (runS hP V_r89.down c_w123.down (by decide) (by decide))

private def c_w124 : PLift ((goW PATS 5 F_r87 (pp F_r87) (ps F_r87) 49 0 I_r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r87 45 0 5 :=
  (ext_split (runS hP V_r87.down c_w120.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r87) (p := 47) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r87) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n87 hP, n88 hP]) (by decide)) (runS hP V_r87.down c_w124.down (by decide) (by decide))))

private def F_r90 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 3), (43, 2)]
private def I_r90 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 442460375252), (442460375254, 442460375255), (442460375258, 442460375264), (442460375267, 442460375268), (442460375270, 442460375271), (511644335769, 511644335770), (511644335772, 511644335773), (511644335776, 511644335782), (511644335785, 511644335786), (511644335788, 954104711021), (954104711023, 954104711024), (954104711027, 954104711033), (954104711036, 954104711037), (954104711039, 954104711040)]
private def V_r90 : PLift (RootS F_r90 [(3, 2), (7, 1), (19, 2), (23, 3), (43, 2)] I_r90 = true) := ⟨by decide +kernel⟩
private def c_w125 : PLift ((goW PATS 5 F_r90 (pp F_r90) (ps F_r90) 45 0 I_r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r90 45 0 5 :=
  (runS hP V_r90.down c_w125.down (by decide) (by decide))

private def F_r91 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 4), (43, 1)]
private def I_r91 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 236397004688), (236397004690, 236397004691), (236397004694, 236397004700), (236397004703, 236397004704), (236397004706, 236397004707), (273670226109, 273670226110), (273670226112, 273670226113), (273670226116, 273670226122), (273670226125, 273670226126), (273670226128, 510067230797), (510067230799, 510067230800), (510067230803, 510067230809), (510067230812, 510067230813), (510067230815, 510067230816)]
private def V_r91 : PLift (RootS F_r91 [(3, 2), (7, 1), (19, 2), (23, 4), (43, 1)] I_r91 = true) := ⟨by decide +kernel⟩
private def c_w126 : PLift ((goW PATS 5 F_r91 (pp F_r91) (ps F_r91) 45 47 I_r91 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r92 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 2), (23, 4), (43, 1), (47, 1)]
private def I_r92 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 11620726452026), (11620726452028, 11620726452029), (11620726452032, 11620726452038), (11620726452041, 11620726452042), (11620726452044, 11620726452045), (12862500627123, 12862500627124), (12862500627126, 12862500627127), (12862500627130, 12862500627136), (12862500627139, 12862500627140), (12862500627142, 24483227079149), (24483227079151, 24483227079152), (24483227079155, 24483227079161), (24483227079164, 24483227079165), (24483227079167, 24483227079168)]
private def V_r92 : PLift (RootS F_r92 [(3, 2), (7, 1), (19, 2), (23, 4), (43, 1), (47, 1)] I_r92 = true) := ⟨by decide +kernel⟩
private def c_w127 : PLift ((goW PATS 4 F_r92 (pp F_r92) (ps F_r92) 49 73 I_r92 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w128 : PLift ((goW PATS 4 F_r92 (pp F_r92) (ps F_r92) 73 0 I_r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r92 49 0 4 :=
  (ext_split (runS hP V_r92.down c_w127.down (by decide) (by decide)) (runS hP V_r92.down c_w128.down (by decide) (by decide)))

private def c_w129 : PLift ((goW PATS 5 F_r91 (pp F_r91) (ps F_r91) 49 0 I_r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r91 45 0 5 :=
  (ext_split (runS hP V_r91.down c_w126.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r91) (p := 47) (E := 1) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r91) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n91 hP]) (by decide)) (runS hP V_r91.down c_w129.down (by decide) (by decide))))

private def F_r93 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1)]
private def I_r93 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 367762028), (367762030, 367762031), (367762034, 367762040), (367762043, 367762044), (367762046, 367762047), (427363713, 427363714), (427363716, 427363717), (427363720, 427363726), (427363729, 427363730), (427363732, 795125741), (795125743, 795125744), (795125747, 795125753), (795125756, 795125757), (795125759, 795125760)]
private def V_r93 : PLift (RootS F_r93 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1)] I_r93 = true) := ⟨by decide +kernel⟩
private def c_w130 : PLift ((goW PATS 5 F_r93 (pp F_r93) (ps F_r93) 45 47 I_r93 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r94 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 1)]
private def I_r94 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 18079941950), (18079941952, 18079941953), (18079941956, 18079941962), (18079941965, 18079941966), (18079941968, 18079941969), (20086094511, 20086094512), (20086094514, 20086094515), (20086094518, 20086094524), (20086094527, 20086094528), (20086094530, 38166036461), (38166036463, 38166036464), (38166036467, 38166036473), (38166036476, 38166036477), (38166036479, 38166036480)]
private def V_r94 : PLift (RootS F_r94 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 1)] I_r94 = true) := ⟨by decide +kernel⟩
private def c_w131 : PLift ((goW PATS 4 F_r94 (pp F_r94) (ps F_r94) 49 59 I_r94 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r95 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 1), (59, 1)]
private def I_r95 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1104882612632), (1104882612634, 1104882612635), (1104882612638, 1104882612644), (1104882612647, 1104882612648), (1104882612650, 1104882612651), (1185079576149, 1185079576150), (1185079576152, 1185079576153), (1185079576156, 1185079576162), (1185079576165, 1185079576166), (1185079576168, 2289962188781), (2289962188783, 2289962188784), (2289962188787, 2289962188793), (2289962188796, 2289962188797), (2289962188799, 2289962188800)]
private def V_r95 : PLift (RootS F_r95 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 1), (59, 1)] I_r95 = true) := ⟨by decide +kernel⟩
private def c_w132 : PLift ((goW PATS 3 F_r95 (pp F_r95) (ps F_r95) 61 0 I_r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r95 61 0 3 :=
  (runS hP V_r95.down c_w132.down (by decide) (by decide))

private def F_r96 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 1), (59, 2)]
private def I_r96 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3431977558784), (3431977558786, 3431977558787), (3431977558790, 3431977558796), (3431977558799, 3431977558800), (3431977558802, 3431977558803), (3679983946989, 3679983946990), (3679983946992, 3679983946993), (3679983946996, 3679983947002), (3679983947005, 3679983947006), (3679983947008, 7111961505773), (7111961505775, 7111961505776), (7111961505779, 7111961505785), (7111961505788, 7111961505789), (7111961505791, 7111961505792)]
private def V_r96 : PLift (RootS F_r96 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 2)] I_r96 = true) := ⟨by decide +kernel⟩
private def c_w133 : PLift ((goW PATS 3 F_r96 (pp F_r96) (ps F_r96) 61 0 I_r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r96 61 0 3 :=
  (runS hP V_r96.down c_w133.down (by decide) (by decide))

private def F_r97 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 1), (59, 3)]
private def I_r97 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3431977558784), (3431977558786, 3431977558787), (3431977558790, 3431977558796), (3431977558799, 3431977558800), (3431977558802, 3431977558803), (3679983946989, 3679983946990), (3679983946992, 3679983946993), (3679983946996, 3679983947002), (3679983947005, 3679983947006), (3679983947008, 7111961505773), (7111961505775, 7111961505776), (7111961505779, 7111961505785), (7111961505788, 7111961505789), (7111961505791, 7111961505792)]
private def V_r97 : PLift (RootS F_r97 [(3, 2), (7, 1), (19, 2), (23, 1), (43, 1), (47, 1), (59, 2)] I_r97 = true) := ⟨by decide +kernel⟩
private def c_w134 : PLift ((goW PATS 3 F_r97 (pp F_r97) (ps F_r97) 61 0 I_r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r97 61 0 3 :=
  (runS hP V_r97.down c_w134.down (by decide) (by decide))

private def c_w135 : PLift ((goW PATS 4 F_r94 (pp F_r94) (ps F_r94) 61 73 I_r94 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w136 : PLift ((goW PATS 4 F_r94 (pp F_r94) (ps F_r94) 73 0 I_r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r94 49 0 4 :=
  (ext_split (ext_split (runS hP V_r94.down c_w131.down (by decide) (by decide)) (ext_peel (fs := F_r94) (p := 59) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r94) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n93 hP, n94 hP, n95 hP]) (by decide))) (ext_split (runS hP V_r94.down c_w135.down (by decide) (by decide)) (runS hP V_r94.down c_w136.down (by decide) (by decide))))

private def F_r98 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 2)]
private def I_r98 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 850552398284), (850552398286, 850552398287), (850552398290, 850552398296), (850552398299, 850552398300), (850552398302, 850552398303), (944046442017, 944046442018), (944046442020, 944046442021), (944046442024, 944046442030), (944046442033, 944046442034), (944046442036, 1794598840301), (1794598840303, 1794598840304), (1794598840307, 1794598840313), (1794598840316, 1794598840317), (1794598840319, 1794598840320)]
private def V_r98 : PLift (RootS F_r98 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 2)] I_r98 = true) := ⟨by decide +kernel⟩
private def c_w137 : PLift ((goW PATS 4 F_r98 (pp F_r98) (ps F_r98) 49 0 I_r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r98 49 0 4 :=
  (runS hP V_r98.down c_w137.down (by decide) (by decide))

private def F_r99 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 3)]
private def I_r99 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 39976757845982), (39976757845984, 39976757845985), (39976757845988, 39976757845994), (39976757845997, 39976757845998), (39976757846000, 39976757846001), (44370182774799, 44370182774800), (44370182774802, 44370182774803), (44370182774806, 44370182774812), (44370182774815, 44370182774816), (44370182774818, 84346940620781), (84346940620783, 84346940620784), (84346940620787, 84346940620793), (84346940620796, 84346940620797), (84346940620799, 84346940620800)]
private def V_r99 : PLift (RootS F_r99 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 1), (47, 3)] I_r99 = true) := ⟨by decide +kernel⟩
private def c_w138 : PLift ((goW PATS 4 F_r99 (pp F_r99) (ps F_r99) 49 0 I_r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r99 49 0 4 :=
  (runS hP V_r99.down c_w138.down (by decide) (by decide))

private def c_w139 : PLift ((goW PATS 5 F_r93 (pp F_r93) (ps F_r93) 49 0 I_r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r93 45 0 5 :=
  (ext_split (runS hP V_r93.down c_w130.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r93) (p := 47) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r93) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n96 hP, n97 hP, n98 hP]) (by decide)) (runS hP V_r93.down c_w139.down (by decide) (by decide))))

private def F_r100 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 2)]
private def I_r100 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 15831839042), (15831839044, 15831839045), (15831839048, 15831839054), (15831839057, 15831839058), (15831839060, 15831839061), (18376639659, 18376639660), (18376639662, 18376639663), (18376639666, 18376639672), (18376639675, 18376639676), (18376639678, 34208478701), (34208478703, 34208478704), (34208478707, 34208478713), (34208478716, 34208478717), (34208478719, 34208478720)]
private def V_r100 : PLift (RootS F_r100 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 2)] I_r100 = true) := ⟨by decide +kernel⟩
private def c_w140 : PLift ((goW PATS 5 F_r100 (pp F_r100) (ps F_r100) 45 47 I_r100 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w141 : PLift ((goW PATS 5 F_r100 (pp F_r100) (ps F_r100) 47 49 I_r100 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w142 : PLift ((goW PATS 5 F_r100 (pp F_r100) (ps F_r100) 49 0 I_r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r100 45 0 5 :=
  (ext_split (runS hP V_r100.down c_w140.down (by decide) (by decide)) (ext_split (runS hP V_r100.down c_w141.down (by decide) (by decide)) (runS hP V_r100.down c_w142.down (by decide) (by decide))))

private def F_r101 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 3)]
private def I_r101 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 680787150644), (680787150646, 680787150647), (680787150650, 680787150656), (680787150659, 680787150660), (680787150662, 680787150663), (790195505337, 790195505338), (790195505340, 790195505341), (790195505344, 790195505350), (790195505353, 790195505354), (790195505356, 1470982655981), (1470982655983, 1470982655984), (1470982655987, 1470982655993), (1470982655996, 1470982655997), (1470982655999, 1470982656000)]
private def V_r101 : PLift (RootS F_r101 [(3, 2), (7, 1), (19, 3), (23, 1), (43, 3)] I_r101 = true) := ⟨by decide +kernel⟩
private def c_w143 : PLift ((goW PATS 5 F_r101 (pp F_r101) (ps F_r101) 45 0 I_r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r101 45 0 5 :=
  (runS hP V_r101.down c_w143.down (by decide) (by decide))

private def F_r102 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 2), (43, 1)]
private def I_r102 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 8491657302), (8491657304, 8491657305), (8491657308, 8491657314), (8491657317, 8491657318), (8491657320, 8491657321), (9829365399, 9829365400), (9829365402, 9829365403), (9829365406, 9829365412), (9829365415, 9829365416), (9829365418, 18321022701), (18321022703, 18321022704), (18321022707, 18321022713), (18321022716, 18321022717), (18321022719, 18321022720)]
private def V_r102 : PLift (RootS F_r102 [(3, 2), (7, 1), (19, 3), (23, 2), (43, 1)] I_r102 = true) := ⟨by decide +kernel⟩
private def c_w144 : PLift ((goW PATS 5 F_r102 (pp F_r102) (ps F_r102) 45 47 I_r102 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r103 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 2), (43, 1), (47, 1)]
private def I_r103 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 417428916788), (417428916790, 417428916791), (417428916794, 417428916800), (417428916803, 417428916804), (417428916806, 417428916807), (461980173753, 461980173754), (461980173756, 461980173757), (461980173760, 461980173766), (461980173769, 461980173770), (461980173772, 879409090541), (879409090543, 879409090544), (879409090547, 879409090553), (879409090556, 879409090557), (879409090559, 879409090560)]
private def V_r103 : PLift (RootS F_r103 [(3, 2), (7, 1), (19, 3), (23, 2), (43, 1), (47, 1)] I_r103 = true) := ⟨by decide +kernel⟩
private def c_w145 : PLift ((goW PATS 4 F_r103 (pp F_r103) (ps F_r103) 49 61 I_r103 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w146 : PLift ((goW PATS 4 F_r103 (pp F_r103) (ps F_r103) 61 0 I_r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r103 49 0 4 :=
  (ext_split (runS hP V_r103.down c_w145.down (by decide) (by decide)) (runS hP V_r103.down c_w146.down (by decide) (by decide)))

private def F_r104 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 2), (43, 1), (47, 2)]
private def I_r104 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 19637480112630), (19637480112632, 19637480112633), (19637480112636, 19637480112642), (19637480112645, 19637480112646), (19637480112648, 19637480112649), (21713068166391, 21713068166392), (21713068166394, 21713068166395), (21713068166398, 21713068166404), (21713068166407, 21713068166408), (21713068166410, 41350548279021), (41350548279023, 41350548279024), (41350548279027, 41350548279033), (41350548279036, 41350548279037), (41350548279039, 41350548279040)]
private def V_r104 : PLift (RootS F_r104 [(3, 2), (7, 1), (19, 3), (23, 2), (43, 1), (47, 2)] I_r104 = true) := ⟨by decide +kernel⟩
private def c_w147 : PLift ((goW PATS 4 F_r104 (pp F_r104) (ps F_r104) 49 0 I_r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r104 49 0 4 :=
  (runS hP V_r104.down c_w147.down (by decide) (by decide))

private def c_w148 : PLift ((goW PATS 5 F_r102 (pp F_r102) (ps F_r102) 49 0 I_r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r102 45 0 5 :=
  (ext_split (runS hP V_r102.down c_w144.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r102) (p := 47) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r102) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n102 hP, n103 hP]) (by decide)) (runS hP V_r102.down c_w148.down (by decide) (by decide))))

private def F_r105 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 2), (43, 2)]
private def I_r105 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 365557651664), (365557651666, 365557651667), (365557651670, 365557651676), (365557651679, 365557651680), (365557651682, 365557651683), (422662712157, 422662712158), (422662712160, 422662712161), (422662712164, 422662712170), (422662712173, 422662712174), (422662712176, 788220363821), (788220363823, 788220363824), (788220363827, 788220363833), (788220363836, 788220363837), (788220363839, 788220363840)]
private def V_r105 : PLift (RootS F_r105 [(3, 2), (7, 1), (19, 3), (23, 2), (43, 2)] I_r105 = true) := ⟨by decide +kernel⟩
private def c_w149 : PLift ((goW PATS 5 F_r105 (pp F_r105) (ps F_r105) 45 47 I_r105 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r106 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 2), (43, 2), (47, 1)]
private def I_r106 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 17969429992922), (17969429992924, 17969429992925), (17969429992928, 17969429992934), (17969429992937, 17969429992938), (17969429992940, 17969429992941), (19865147471379, 19865147471380), (19865147471382, 19865147471383), (19865147471386, 19865147471392), (19865147471395, 19865147471396), (19865147471398, 37834577464301), (37834577464303, 37834577464304), (37834577464307, 37834577464313), (37834577464316, 37834577464317), (37834577464319, 37834577464320)]
private def V_r106 : PLift (RootS F_r106 [(3, 2), (7, 1), (19, 3), (23, 2), (43, 2), (47, 1)] I_r106 = true) := ⟨by decide +kernel⟩
private def c_w150 : PLift ((goW PATS 4 F_r106 (pp F_r106) (ps F_r106) 49 71 I_r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w151 : PLift ((goW PATS 4 F_r106 (pp F_r106) (ps F_r106) 71 0 I_r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r106 49 0 4 :=
  (ext_split (runS hP V_r106.down c_w150.down (by decide) (by decide)) (runS hP V_r106.down c_w151.down (by decide) (by decide)))

private def c_w152 : PLift ((goW PATS 5 F_r105 (pp F_r105) (ps F_r105) 49 0 I_r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r105 45 0 5 :=
  (ext_split (runS hP V_r105.down c_w149.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r105) (p := 47) (E := 1) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r105) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n105 hP]) (by decide)) (runS hP V_r105.down c_w152.down (by decide) (by decide))))

private def F_r107 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 3), (43, 1)]
private def I_r107 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 195341248604), (195341248606, 195341248607), (195341248610, 195341248616), (195341248619, 195341248620), (195341248622, 195341248623), (226075404177, 226075404178), (226075404180, 226075404181), (226075404184, 226075404190), (226075404193, 226075404194), (226075404196, 421416652781), (421416652783, 421416652784), (421416652787, 421416652793), (421416652796, 421416652797), (421416652799, 421416652800)]
private def V_r107 : PLift (RootS F_r107 [(3, 2), (7, 1), (19, 3), (23, 3), (43, 1)] I_r107 = true) := ⟨by decide +kernel⟩
private def c_w153 : PLift ((goW PATS 5 F_r107 (pp F_r107) (ps F_r107) 45 47 I_r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r108 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 3), (43, 1), (47, 1)]
private def I_r108 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 9602455338062), (9602455338064, 9602455338065), (9602455338068, 9602455338074), (9602455338077, 9602455338078), (9602455338080, 9602455338081), (10625543996319, 10625543996320), (10625543996322, 10625543996323), (10625543996326, 10625543996332), (10625543996335, 10625543996336), (10625543996338, 20227999334381), (20227999334383, 20227999334384), (20227999334387, 20227999334393), (20227999334396, 20227999334397), (20227999334399, 20227999334400)]
private def V_r108 : PLift (RootS F_r108 [(3, 2), (7, 1), (19, 3), (23, 3), (43, 1), (47, 1)] I_r108 = true) := ⟨by decide +kernel⟩
private def c_w154 : PLift ((goW PATS 4 F_r108 (pp F_r108) (ps F_r108) 49 73 I_r108 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w155 : PLift ((goW PATS 4 F_r108 (pp F_r108) (ps F_r108) 73 0 I_r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r108 49 0 4 :=
  (ext_split (runS hP V_r108.down c_w154.down (by decide) (by decide)) (runS hP V_r108.down c_w155.down (by decide) (by decide)))

private def c_w156 : PLift ((goW PATS 5 F_r107 (pp F_r107) (ps F_r107) 49 0 I_r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r107 45 0 5 :=
  (ext_split (runS hP V_r107.down c_w153.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r107) (p := 47) (E := 1) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r107) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n107 hP]) (by decide)) (runS hP V_r107.down c_w156.down (by decide) (by decide))))

private def F_r109 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 3), (23, 4), (43, 1)]
private def I_r109 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4492881848550), (4492881848552, 4492881848553), (4492881848556, 4492881848562), (4492881848565, 4492881848566), (4492881848568, 4492881848569), (5199734296071, 5199734296072), (5199734296074, 5199734296075), (5199734296078, 5199734296084), (5199734296087, 5199734296088), (5199734296090, 9692616144621), (9692616144623, 9692616144624), (9692616144627, 9692616144633), (9692616144636, 9692616144637), (9692616144639, 9692616144640)]
private def V_r109 : PLift (RootS F_r109 [(3, 2), (7, 1), (19, 3), (23, 4), (43, 1)] I_r109 = true) := ⟨by decide +kernel⟩
private def c_w157 : PLift ((goW PATS 5 F_r109 (pp F_r109) (ps F_r109) 45 0 I_r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r109 45 0 5 :=
  (runS hP V_r109.down c_w157.down (by decide) (by decide))

private def F_r110 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 1), (43, 1)]
private def I_r110 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 6987588698), (6987588700, 6987588701), (6987588704, 6987588710), (6987588713, 6987588714), (6987588716, 6987588717), (8119910547, 8119910548), (8119910550, 8119910551), (8119910554, 8119910560), (8119910563, 8119910564), (8119910566, 15107499245), (15107499247, 15107499248), (15107499251, 15107499257), (15107499260, 15107499261), (15107499263, 15107499264)]
private def V_r110 : PLift (RootS F_r110 [(3, 2), (7, 1), (19, 4), (23, 1), (43, 1)] I_r110 = true) := ⟨by decide +kernel⟩
private def c_w158 : PLift ((goW PATS 5 F_r110 (pp F_r110) (ps F_r110) 45 47 I_r110 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r111 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 1), (43, 1), (47, 1)]
private def I_r111 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 343524168944), (343524168946, 343524168947), (343524168950, 343524168956), (343524168959, 343524168960), (343524168962, 343524168963), (381635795709, 381635795710), (381635795712, 381635795713), (381635795716, 381635795722), (381635795725, 381635795726), (381635795728, 725159964653), (725159964655, 725159964656), (725159964659, 725159964665), (725159964668, 725159964669), (725159964671, 725159964672)]
private def V_r111 : PLift (RootS F_r111 [(3, 2), (7, 1), (19, 4), (23, 1), (43, 1), (47, 1)] I_r111 = true) := ⟨by decide +kernel⟩
private def c_w159 : PLift ((goW PATS 4 F_r111 (pp F_r111) (ps F_r111) 49 61 I_r111 []).isSome = true) := ⟨by decide +kernel⟩
private def c_w160 : PLift ((goW PATS 4 F_r111 (pp F_r111) (ps F_r111) 61 0 I_r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r111 49 0 4 :=
  (ext_split (runS hP V_r111.down c_w159.down (by decide) (by decide)) (runS hP V_r111.down c_w160.down (by decide) (by decide)))

private def F_r112 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 1), (43, 1), (47, 2)]
private def I_r112 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 16160743440506), (16160743440508, 16160743440509), (16160743440512, 16160743440518), (16160743440521, 16160743440522), (16160743440524, 16160743440525), (17936882398323, 17936882398324), (17936882398326, 17936882398327), (17936882398330, 17936882398336), (17936882398339, 17936882398340), (17936882398342, 34097625838829), (34097625838831, 34097625838832), (34097625838835, 34097625838841), (34097625838844, 34097625838845), (34097625838847, 34097625838848)]
private def V_r112 : PLift (RootS F_r112 [(3, 2), (7, 1), (19, 4), (23, 1), (43, 1), (47, 2)] I_r112 = true) := ⟨by decide +kernel⟩
private def c_w161 : PLift ((goW PATS 4 F_r112 (pp F_r112) (ps F_r112) 49 0 I_r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r112 49 0 4 :=
  (runS hP V_r112.down c_w161.down (by decide) (by decide))

private def c_w162 : PLift ((goW PATS 5 F_r110 (pp F_r110) (ps F_r110) 49 0 I_r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r110 45 0 5 :=
  (ext_split (runS hP V_r110.down c_w158.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r110) (p := 47) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r110) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n110 hP, n111 hP]) (by decide)) (runS hP V_r110.down c_w162.down (by decide) (by decide))))

private def F_r113 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 1), (43, 2)]
private def I_r113 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 300809667068), (300809667070, 300809667071), (300809667074, 300809667080), (300809667083, 300809667084), (300809667086, 300809667087), (349156153521, 349156153522), (349156153524, 349156153525), (349156153528, 349156153534), (349156153537, 349156153538), (349156153540, 649965820589), (649965820591, 649965820592), (649965820595, 649965820601), (649965820604, 649965820605), (649965820607, 649965820608)]
private def V_r113 : PLift (RootS F_r113 [(3, 2), (7, 1), (19, 4), (23, 1), (43, 2)] I_r113 = true) := ⟨by decide +kernel⟩
private def c_w163 : PLift ((goW PATS 5 F_r113 (pp F_r113) (ps F_r113) 45 0 I_r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r113 45 0 5 :=
  (runS hP V_r113.down c_w163.down (by decide) (by decide))

private def F_r114 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 2), (43, 1)]
private def I_r114 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 161344019608), (161344019610, 161344019611), (161344019614, 161344019620), (161344019623, 161344019624), (161344019626, 161344019627), (186757942581, 186757942582), (186757942584, 186757942585), (186757942588, 186757942594), (186757942597, 186757942598), (186757942600, 348101962189), (348101962191, 348101962192), (348101962195, 348101962201), (348101962204, 348101962205), (348101962207, 348101962208)]
private def V_r114 : PLift (RootS F_r114 [(3, 2), (7, 1), (19, 4), (23, 2), (43, 1)] I_r114 = true) := ⟨by decide +kernel⟩
private def c_w164 : PLift ((goW PATS 5 F_r114 (pp F_r114) (ps F_r114) 45 47 I_r114 []).isSome = true) := ⟨by decide +kernel⟩
private def F_r115 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 2), (43, 1), (47, 1)]
private def I_r115 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 7931270884658), (7931270884660, 7931270884661), (7931270884664, 7931270884670), (7931270884673, 7931270884674), (7931270884676, 7931270884677), (8777623301307, 8777623301308), (8777623301310, 8777623301311), (8777623301314, 8777623301320), (8777623301323, 8777623301324), (8777623301326, 16708894185965), (16708894185967, 16708894185968), (16708894185971, 16708894185977), (16708894185980, 16708894185981), (16708894185983, 16708894185984)]
private def V_r115 : PLift (RootS F_r115 [(3, 2), (7, 1), (19, 4), (23, 2), (43, 1), (47, 1)] I_r115 = true) := ⟨by decide +kernel⟩
private def c_w165 : PLift ((goW PATS 4 F_r115 (pp F_r115) (ps F_r115) 49 0 I_r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r115 49 0 4 :=
  (runS hP V_r115.down c_w165.down (by decide) (by decide))

private def c_w166 : PLift ((goW PATS 5 F_r114 (pp F_r114) (ps F_r114) 49 0 I_r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r114 45 0 5 :=
  (ext_split (runS hP V_r114.down c_w164.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r114) (p := 47) (E := 1) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r114) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n114 hP]) (by decide)) (runS hP V_r114.down c_w166.down (by decide) (by decide))))

private def F_r116 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 4), (23, 3), (43, 1)]
private def I_r116 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3711541930538), (3711541930540, 3711541930541), (3711541930544, 3711541930550), (3711541930553, 3711541930554), (3711541930556, 3711541930557), (4295432679363, 4295432679364), (4295432679366, 4295432679367), (4295432679370, 4295432679376), (4295432679379, 4295432679380), (4295432679382, 8006974609901), (8006974609903, 8006974609904), (8006974609907, 8006974609913), (8006974609916, 8006974609917), (8006974609919, 8006974609920)]
private def V_r116 : PLift (RootS F_r116 [(3, 2), (7, 1), (19, 4), (23, 3), (43, 1)] I_r116 = true) := ⟨by decide +kernel⟩
private def c_w167 : PLift ((goW PATS 5 F_r116 (pp F_r116) (ps F_r116) 45 0 I_r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r116 45 0 5 :=
  (runS hP V_r116.down c_w167.down (by decide) (by decide))

private def F_r117 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 5), (23, 1), (43, 1)]
private def I_r117 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 132764295428), (132764295430, 132764295431), (132764295434, 132764295440), (132764295443, 132764295444), (132764295446, 132764295447), (154278300393, 154278300394), (154278300396, 154278300397), (154278300400, 154278300406), (154278300409, 154278300410), (154278300412, 287042595821), (287042595823, 287042595824), (287042595827, 287042595833), (287042595836, 287042595837), (287042595839, 287042595840)]
private def V_r117 : PLift (RootS F_r117 [(3, 2), (7, 1), (19, 5), (23, 1), (43, 1)] I_r117 = true) := ⟨by decide +kernel⟩
private def c_w168 : PLift ((goW PATS 5 F_r117 (pp F_r117) (ps F_r117) 45 0 I_r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r117 45 0 5 :=
  (runS hP V_r117.down c_w168.down (by decide) (by decide))

private def F_r118 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 5), (23, 2), (43, 1)]
private def I_r118 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3065538903422), (3065538903424, 3065538903425), (3065538903428, 3065538903434), (3065538903437, 3065538903438), (3065538903440, 3065538903441), (3548400909039, 3548400909040), (3548400909042, 3548400909043), (3548400909046, 3548400909052), (3548400909055, 3548400909056), (3548400909058, 6613939812461), (6613939812463, 6613939812464), (6613939812467, 6613939812473), (6613939812476, 6613939812477), (6613939812479, 6613939812480)]
private def V_r118 : PLift (RootS F_r118 [(3, 2), (7, 1), (19, 5), (23, 2), (43, 1)] I_r118 = true) := ⟨by decide +kernel⟩
private def c_w169 : PLift ((goW PATS 5 F_r118 (pp F_r118) (ps F_r118) 45 0 I_r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r118 45 0 5 :=
  (runS hP V_r118.down c_w169.down (by decide) (by decide))

private def F_r119 : List (ℕ × ℕ) := [(3, 2), (7, 1), (19, 6), (23, 1), (43, 1)]
private def I_r119 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2522521723298), (2522521723300, 2522521723301), (2522521723304, 2522521723310), (2522521723313, 2522521723314), (2522521723316, 2522521723317), (2931287707467, 2931287707468), (2931287707470, 2931287707471), (2931287707474, 2931287707480), (2931287707483, 2931287707484), (2931287707486, 5453809430765), (5453809430767, 5453809430768), (5453809430771, 5453809430777), (5453809430780, 5453809430781), (5453809430783, 5453809430784)]
private def V_r119 : PLift (RootS F_r119 [(3, 2), (7, 1), (19, 6), (23, 1), (43, 1)] I_r119 = true) := ⟨by decide +kernel⟩
private def c_w170 : PLift ((goW PATS 5 F_r119 (pp F_r119) (ps F_r119) 45 0 I_r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r119 45 0 5 :=
  (runS hP V_r119.down c_w170.down (by decide) (by decide))

private def F_r120 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 1), (43, 1)]
private def I_r120 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 7363070), (7363072, 7363073), (7363076, 7363082), (7363085, 7363086), (7363088, 7363089), (8286831, 8286832), (8286834, 8286835), (8286838, 8286844), (8286847, 8286848), (8286850, 15649901), (15649903, 15649904), (15649907, 15649913), (15649916, 15649917), (15649919, 15649920)]
private def V_r120 : PLift (RootS F_r120 [(3, 2), (7, 2), (19, 1), (23, 1), (43, 1)] I_r120 = true) := ⟨by decide +kernel⟩
private def c_w171 : PLift ((goW PATS 5 F_r120 (pp F_r120) (ps F_r120) 45 0 I_r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r120 45 0 5 :=
  (runS hP V_r120.down c_w171.down (by decide) (by decide))

private def F_r121 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 1), (43, 2)]
private def I_r121 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 316968488), (316968490, 316968491), (316968494, 316968500), (316968503, 316968504), (316968506, 316968507), (356333733, 356333734), (356333736, 356333737), (356333740, 356333746), (356333749, 356333750), (356333752, 673302221), (673302223, 673302224), (673302227, 673302233), (673302236, 673302237), (673302239, 673302240)]
private def V_r121 : PLift (RootS F_r121 [(3, 2), (7, 2), (19, 1), (23, 1), (43, 2)] I_r121 = true) := ⟨by decide +kernel⟩
private def c_w172 : PLift ((goW PATS 5 F_r121 (pp F_r121) (ps F_r121) 45 0 I_r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r121 45 0 5 :=
  (runS hP V_r121.down c_w172.down (by decide) (by decide))

private def F_r122 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 1), (43, 3)]
private def I_r122 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 13630001462), (13630001464, 13630001465), (13630001468, 13630001474), (13630001477, 13630001478), (13630001480, 13630001481), (15322350519, 15322350520), (15322350522, 15322350523), (15322350526, 15322350532), (15322350535, 15322350536), (15322350538, 28952351981), (28952351983, 28952351984), (28952351987, 28952351993), (28952351996, 28952351997), (28952351999, 28952352000)]
private def V_r122 : PLift (RootS F_r122 [(3, 2), (7, 2), (19, 1), (23, 1), (43, 3)] I_r122 = true) := ⟨by decide +kernel⟩
private def c_w173 : PLift ((goW PATS 5 F_r122 (pp F_r122) (ps F_r122) 45 0 I_r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r122 45 0 5 :=
  (runS hP V_r122.down c_w173.down (by decide) (by decide))

private def F_r123 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 1), (43, 4)]
private def I_r123 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 586090419344), (586090419346, 586090419347), (586090419350, 586090419356), (586090419359, 586090419360), (586090419362, 586090419363), (658861072317, 658861072318), (658861072320, 658861072321), (658861072324, 658861072330), (658861072333, 658861072334), (658861072336, 1244951491661), (1244951491663, 1244951491664), (1244951491667, 1244951491673), (1244951491676, 1244951491677), (1244951491679, 1244951491680)]
private def V_r123 : PLift (RootS F_r123 [(3, 2), (7, 2), (19, 1), (23, 1), (43, 4)] I_r123 = true) := ⟨by decide +kernel⟩
private def c_w174 : PLift ((goW PATS 5 F_r123 (pp F_r123) (ps F_r123) 45 0 I_r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r123 45 0 5 :=
  (runS hP V_r123.down c_w174.down (by decide) (by decide))

private def F_r124 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 2), (43, 1)]
private def I_r124 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 170003108), (170003110, 170003111), (170003114, 170003120), (170003123, 170003124), (170003126, 170003127), (190597113, 190597114), (190597116, 190597117), (190597120, 190597126), (190597129, 190597130), (190597132, 360600221), (360600223, 360600224), (360600227, 360600233), (360600236, 360600237), (360600239, 360600240)]
private def V_r124 : PLift (RootS F_r124 [(3, 2), (7, 2), (19, 1), (23, 2), (43, 1)] I_r124 = true) := ⟨by decide +kernel⟩
private def c_w175 : PLift ((goW PATS 5 F_r124 (pp F_r124) (ps F_r124) 45 0 I_r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r124 45 0 5 :=
  (runS hP V_r124.down c_w175.down (by decide) (by decide))

private def F_r125 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 2), (43, 2)]
private def I_r125 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 7318329902), (7318329904, 7318329905), (7318329908, 7318329914), (7318329917, 7318329918), (7318329920, 7318329921), (8195675859, 8195675860), (8195675862, 8195675863), (8195675866, 8195675872), (8195675875, 8195675876), (8195675878, 15514005761), (15514005763, 15514005764), (15514005767, 15514005773), (15514005776, 15514005777), (15514005779, 15514005780)]
private def V_r125 : PLift (RootS F_r125 [(3, 2), (7, 2), (19, 1), (23, 2), (43, 2)] I_r125 = true) := ⟨by decide +kernel⟩
private def c_w176 : PLift ((goW PATS 5 F_r125 (pp F_r125) (ps F_r125) 45 0 I_r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r125 45 0 5 :=
  (runS hP V_r125.down c_w176.down (by decide) (by decide))

private def F_r126 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 2), (43, 3)]
private def I_r126 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 314696382044), (314696382046, 314696382047), (314696382050, 314696382056), (314696382059, 314696382060), (314696382062, 314696382063), (352414061937, 352414061938), (352414061940, 352414061941), (352414061944, 352414061950), (352414061953, 352414061954), (352414061956, 667110443981), (667110443983, 667110443984), (667110443987, 667110443993), (667110443996, 667110443997), (667110443999, 667110444000)]
private def V_r126 : PLift (RootS F_r126 [(3, 2), (7, 2), (19, 1), (23, 2), (43, 3)] I_r126 = true) := ⟨by decide +kernel⟩
private def c_w177 : PLift ((goW PATS 5 F_r126 (pp F_r126) (ps F_r126) 45 0 I_r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r126 45 0 5 :=
  (runS hP V_r126.down c_w177.down (by decide) (by decide))

private def F_r127 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 3), (43, 1)]
private def I_r127 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3910723982), (3910723984, 3910723985), (3910723988, 3910723994), (3910723997, 3910723998), (3910724000, 3910724001), (4383733599, 4383733600), (4383733602, 4383733603), (4383733606, 4383733612), (4383733615, 4383733616), (4383733618, 8294457581), (8294457583, 8294457584), (8294457587, 8294457593), (8294457596, 8294457597), (8294457599, 8294457600)]
private def V_r127 : PLift (RootS F_r127 [(3, 2), (7, 2), (19, 1), (23, 3), (43, 1)] I_r127 = true) := ⟨by decide +kernel⟩
private def c_w178 : PLift ((goW PATS 5 F_r127 (pp F_r127) (ps F_r127) 45 0 I_r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r127 45 0 5 :=
  (runS hP V_r127.down c_w178.down (by decide) (by decide))

private def F_r128 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 3), (43, 2)]
private def I_r128 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 168349642424), (168349642426, 168349642427), (168349642430, 168349642436), (168349642439, 168349642440), (168349642442, 168349642443), (188500544757, 188500544758), (188500544760, 188500544761), (188500544764, 188500544770), (188500544773, 188500544774), (188500544776, 356850187181), (356850187183, 356850187184), (356850187187, 356850187193), (356850187196, 356850187197), (356850187199, 356850187200)]
private def V_r128 : PLift (RootS F_r128 [(3, 2), (7, 2), (19, 1), (23, 3), (43, 2)] I_r128 = true) := ⟨by decide +kernel⟩
private def c_w179 : PLift ((goW PATS 5 F_r128 (pp F_r128) (ps F_r128) 45 0 I_r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r128 45 0 5 :=
  (runS hP V_r128.down c_w179.down (by decide) (by decide))

private def F_r129 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 4), (43, 1)]
private def I_r129 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 89947304084), (89947304086, 89947304087), (89947304090, 89947304096), (89947304099, 89947304100), (89947304102, 89947304103), (100825872777, 100825872778), (100825872780, 100825872781), (100825872784, 100825872790), (100825872793, 100825872794), (100825872796, 190773176861), (190773176863, 190773176864), (190773176867, 190773176873), (190773176876, 190773176877), (190773176879, 190773176880)]
private def V_r129 : PLift (RootS F_r129 [(3, 2), (7, 2), (19, 1), (23, 4), (43, 1)] I_r129 = true) := ⟨by decide +kernel⟩
private def c_w180 : PLift ((goW PATS 5 F_r129 (pp F_r129) (ps F_r129) 45 0 I_r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r129 45 0 5 :=
  (runS hP V_r129.down c_w180.down (by decide) (by decide))

private def F_r130 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 4), (43, 2)]
private def I_r130 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3872069830430), (3872069830432, 3872069830433), (3872069830436, 3872069830442), (3872069830445, 3872069830446), (3872069830448, 3872069830449), (4335512529411, 4335512529412), (4335512529414, 4335512529415), (4335512529418, 4335512529424), (4335512529427, 4335512529428), (4335512529430, 8207582359841), (8207582359843, 8207582359844), (8207582359847, 8207582359853), (8207582359856, 8207582359857), (8207582359859, 8207582359860)]
private def V_r130 : PLift (RootS F_r130 [(3, 2), (7, 2), (19, 1), (23, 4), (43, 2)] I_r130 = true) := ⟨by decide +kernel⟩
private def c_w181 : PLift ((goW PATS 5 F_r130 (pp F_r130) (ps F_r130) 45 0 I_r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r130 45 0 5 :=
  (runS hP V_r130.down c_w181.down (by decide) (by decide))

private def F_r131 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 1), (23, 5), (43, 1)]
private def I_r131 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2068788646430), (2068788646432, 2068788646433), (2068788646436, 2068788646442), (2068788646445, 2068788646446), (2068788646448, 2068788646449), (2318995073871, 2318995073872), (2318995073874, 2318995073875), (2318995073878, 2318995073884), (2318995073887, 2318995073888), (2318995073890, 4387783720301), (4387783720303, 4387783720304), (4387783720307, 4387783720313), (4387783720316, 4387783720317), (4387783720319, 4387783720320)]
private def V_r131 : PLift (RootS F_r131 [(3, 2), (7, 2), (19, 1), (23, 5), (43, 1)] I_r131 = true) := ⟨by decide +kernel⟩
private def c_w182 : PLift ((goW PATS 5 F_r131 (pp F_r131) (ps F_r131) 45 0 I_r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r131 45 0 5 :=
  (runS hP V_r131.down c_w182.down (by decide) (by decide))

private def F_r132 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 1), (43, 1)]
private def I_r132 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 140681168), (140681170, 140681171), (140681174, 140681180), (140681183, 140681184), (140681186, 140681187), (157449789, 157449790), (157449792, 157449793), (157449796, 157449802), (157449805, 157449806), (157449808, 298130957), (298130959, 298130960), (298130963, 298130969), (298130972, 298130973), (298130975, 298130976)]
private def V_r132 : PLift (RootS F_r132 [(3, 2), (7, 2), (19, 2), (23, 1), (43, 1)] I_r132 = true) := ⟨by decide +kernel⟩
private def c_w183 : PLift ((goW PATS 5 F_r132 (pp F_r132) (ps F_r132) 45 0 I_r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r132 45 0 5 :=
  (runS hP V_r132.down c_w183.down (by decide) (by decide))

private def F_r133 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 1), (43, 2)]
private def I_r133 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 6056066726), (6056066728, 6056066729), (6056066732, 6056066738), (6056066741, 6056066742), (6056066744, 6056066745), (6770340927, 6770340928), (6770340930, 6770340931), (6770340934, 6770340940), (6770340943, 6770340944), (6770340946, 12826407653), (12826407655, 12826407656), (12826407659, 12826407665), (12826407668, 12826407669), (12826407671, 12826407672)]
private def V_r133 : PLift (RootS F_r133 [(3, 2), (7, 2), (19, 2), (23, 1), (43, 2)] I_r133 = true) := ⟨by decide +kernel⟩
private def c_w184 : PLift ((goW PATS 5 F_r133 (pp F_r133) (ps F_r133) 45 0 I_r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r133 45 0 5 :=
  (runS hP V_r133.down c_w184.down (by decide) (by decide))

private def F_r134 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 1), (43, 3)]
private def I_r134 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 260417645720), (260417645722, 260417645723), (260417645726, 260417645732), (260417645735, 260417645736), (260417645738, 260417645739), (291124659861, 291124659862), (291124659864, 291124659865), (291124659868, 291124659874), (291124659877, 291124659878), (291124659880, 551542305581), (551542305583, 551542305584), (551542305587, 551542305593), (551542305596, 551542305597), (551542305599, 551542305600)]
private def V_r134 : PLift (RootS F_r134 [(3, 2), (7, 2), (19, 2), (23, 1), (43, 3)] I_r134 = true) := ⟨by decide +kernel⟩
private def c_w185 : PLift ((goW PATS 5 F_r134 (pp F_r134) (ps F_r134) 45 0 I_r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r134 45 0 5 :=
  (runS hP V_r134.down c_w185.down (by decide) (by decide))

private def F_r135 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 2), (43, 1)]
private def I_r135 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3248089406), (3248089408, 3248089409), (3248089412, 3248089418), (3248089421, 3248089422), (3248089424, 3248089425), (3621345147, 3621345148), (3621345150, 3621345151), (3621345154, 3621345160), (3621345163, 3621345164), (3621345166, 6869434553), (6869434555, 6869434556), (6869434559, 6869434565), (6869434568, 6869434569), (6869434571, 6869434572)]
private def V_r135 : PLift (RootS F_r135 [(3, 2), (7, 2), (19, 2), (23, 2), (43, 1)] I_r135 = true) := ⟨by decide +kernel⟩
private def c_w186 : PLift ((goW PATS 5 F_r135 (pp F_r135) (ps F_r135) 45 0 I_r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r135 45 0 5 :=
  (runS hP V_r135.down c_w186.down (by decide) (by decide))

private def F_r136 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 2), (43, 2)]
private def I_r136 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 139823968769), (139823968771, 139823968772), (139823968775, 139823968781), (139823968784, 139823968785), (139823968787, 139823968788), (155717841321, 155717841322), (155717841324, 155717841325), (155717841328, 155717841334), (155717841337, 155717841338), (155717841340, 295541810090), (295541810092, 295541810093), (295541810096, 295541810102), (295541810105, 295541810106), (295541810108, 295541810109)]
private def V_r136 : PLift (RootS F_r136 [(3, 2), (7, 2), (19, 2), (23, 2), (43, 2)] I_r136 = true) := ⟨by decide +kernel⟩
private def c_w187 : PLift ((goW PATS 5 F_r136 (pp F_r136) (ps F_r136) 45 0 I_r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r136 45 0 5 :=
  (runS hP V_r136.down c_w187.down (by decide) (by decide))

private def F_r137 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 3), (43, 1)]
private def I_r137 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 74718478880), (74718478882, 74718478883), (74718478886, 74718478892), (74718478895, 74718478896), (74718478898, 74718478899), (83290938381, 83290938382), (83290938384, 83290938385), (83290938388, 83290938394), (83290938397, 83290938398), (83290938400, 158009417261), (158009417263, 158009417264), (158009417267, 158009417273), (158009417276, 158009417277), (158009417279, 158009417280)]
private def V_r137 : PLift (RootS F_r137 [(3, 2), (7, 2), (19, 2), (23, 3), (43, 1)] I_r137 = true) := ⟨by decide +kernel⟩
private def c_w188 : PLift ((goW PATS 5 F_r137 (pp F_r137) (ps F_r137) 45 0 I_r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r137 45 0 5 :=
  (runS hP V_r137.down c_w188.down (by decide) (by decide))

private def F_r138 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 3), (43, 2)]
private def I_r138 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3216485715758), (3216485715760, 3216485715761), (3216485715764, 3216485715770), (3216485715773, 3216485715774), (3216485715776, 3216485715777), (3581510350383, 3581510350384), (3581510350386, 3581510350387), (3581510350390, 3581510350396), (3581510350399, 3581510350400), (3581510350402, 6797996066141), (6797996066143, 6797996066144), (6797996066147, 6797996066153), (6797996066156, 6797996066157), (6797996066159, 6797996066160)]
private def V_r138 : PLift (RootS F_r138 [(3, 2), (7, 2), (19, 2), (23, 3), (43, 2)] I_r138 = true) := ⟨by decide +kernel⟩
private def c_w189 : PLift ((goW PATS 5 F_r138 (pp F_r138) (ps F_r138) 45 0 I_r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r138 45 0 5 :=
  (runS hP V_r138.down c_w189.down (by decide) (by decide))

private def F_r139 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 2), (23, 4), (43, 1)]
private def I_r139 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1718537436782), (1718537436784, 1718537436785), (1718537436788, 1718537436794), (1718537436797, 1718537436798), (1718537436800, 1718537436801), (1915691582763, 1915691582764), (1915691582766, 1915691582767), (1915691582770, 1915691582776), (1915691582779, 1915691582780), (1915691582782, 3634229019545), (3634229019547, 3634229019548), (3634229019551, 3634229019557), (3634229019560, 3634229019561), (3634229019563, 3634229019564)]
private def V_r139 : PLift (RootS F_r139 [(3, 2), (7, 2), (19, 2), (23, 4), (43, 1)] I_r139 = true) := ⟨by decide +kernel⟩
private def c_w190 : PLift ((goW PATS 5 F_r139 (pp F_r139) (ps F_r139) 45 0 I_r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r139 45 0 5 :=
  (runS hP V_r139.down c_w190.down (by decide) (by decide))

private def F_r140 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 3), (23, 1), (43, 1)]
private def I_r140 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2673725030), (2673725032, 2673725033), (2673725036, 2673725042), (2673725045, 2673725046), (2673725048, 2673725049), (2991545991, 2991545992), (2991545994, 2991545995), (2991545998, 2991546004), (2991546007, 2991546008), (2991546010, 5665271021), (5665271023, 5665271024), (5665271027, 5665271033), (5665271036, 5665271037), (5665271039, 5665271040)]
private def V_r140 : PLift (RootS F_r140 [(3, 2), (7, 2), (19, 3), (23, 1), (43, 1)] I_r140 = true) := ⟨by decide +kernel⟩
private def c_w191 : PLift ((goW PATS 5 F_r140 (pp F_r140) (ps F_r140) 45 0 I_r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r140 45 0 5 :=
  (runS hP V_r140.down c_w191.down (by decide) (by decide))

private def F_r141 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 3), (23, 1), (43, 2)]
private def I_r141 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 115098933248), (115098933250, 115098933251), (115098933254, 115098933260), (115098933263, 115098933264), (115098933266, 115098933267), (128636477613, 128636477614), (128636477616, 128636477617), (128636477620, 128636477626), (128636477629, 128636477630), (128636477632, 243735410861), (243735410863, 243735410864), (243735410867, 243735410873), (243735410876, 243735410877), (243735410879, 243735410880)]
private def V_r141 : PLift (RootS F_r141 [(3, 2), (7, 2), (19, 3), (23, 1), (43, 2)] I_r141 = true) := ⟨by decide +kernel⟩
private def c_w192 : PLift ((goW PATS 5 F_r141 (pp F_r141) (ps F_r141) 45 0 I_r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r141 45 0 5 :=
  (runS hP V_r141.down c_w192.down (by decide) (by decide))

private def F_r142 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 3), (23, 2), (43, 1)]
private def I_r142 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 61731729068), (61731729070, 61731729071), (61731729074, 61731729080), (61731729083, 61731729084), (61731729086, 61731729087), (68805557793, 68805557794), (68805557796, 68805557797), (68805557800, 68805557806), (68805557809, 68805557810), (68805557812, 130537286861), (130537286863, 130537286864), (130537286867, 130537286873), (130537286876, 130537286877), (130537286879, 130537286880)]
private def V_r142 : PLift (RootS F_r142 [(3, 2), (7, 2), (19, 3), (23, 2), (43, 1)] I_r142 = true) := ⟨by decide +kernel⟩
private def c_w193 : PLift ((goW PATS 5 F_r142 (pp F_r142) (ps F_r142) 45 0 I_r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r142 45 0 5 :=
  (runS hP V_r142.down c_w193.down (by decide) (by decide))

private def F_r143 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 3), (23, 2), (43, 2)]
private def I_r143 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2657431107242), (2657431107244, 2657431107245), (2657431107248, 2657431107254), (2657431107257, 2657431107258), (2657431107260, 2657431107261), (2958638985099, 2958638985100), (2958638985102, 2958638985103), (2958638985106, 2958638985112), (2958638985115, 2958638985116), (2958638985118, 5616070092341), (5616070092343, 5616070092344), (5616070092347, 5616070092353), (5616070092356, 5616070092357), (5616070092359, 5616070092360)]
private def V_r143 : PLift (RootS F_r143 [(3, 2), (7, 2), (19, 3), (23, 2), (43, 2)] I_r143 = true) := ⟨by decide +kernel⟩
private def c_w194 : PLift ((goW PATS 5 F_r143 (pp F_r143) (ps F_r143) 45 0 I_r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r143 45 0 5 :=
  (runS hP V_r143.down c_w194.down (by decide) (by decide))

private def F_r144 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 3), (23, 3), (43, 1)]
private def I_r144 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1420065821942), (1420065821944, 1420065821945), (1420065821948, 1420065821954), (1420065821957, 1420065821958), (1420065821960, 1420065821961), (1582527829239, 1582527829240), (1582527829242, 1582527829243), (1582527829246, 1582527829252), (1582527829255, 1582527829256), (1582527829258, 3002593651181), (3002593651183, 3002593651184), (3002593651187, 3002593651193), (3002593651196, 3002593651197), (3002593651199, 3002593651200)]
private def V_r144 : PLift (RootS F_r144 [(3, 2), (7, 2), (19, 3), (23, 3), (43, 1)] I_r144 = true) := ⟨by decide +kernel⟩
private def c_w195 : PLift ((goW PATS 5 F_r144 (pp F_r144) (ps F_r144) 45 0 I_r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r144 45 0 5 :=
  (runS hP V_r144.down c_w195.down (by decide) (by decide))

private def F_r145 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 4), (23, 1), (43, 1)]
private def I_r145 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 50801558408), (50801558410, 50801558411), (50801558414, 50801558420), (50801558423, 50801558424), (50801558426, 50801558427), (56839373829, 56839373830), (56839373832, 56839373833), (56839373836, 56839373842), (56839373845, 56839373846), (56839373848, 107640932237), (107640932239, 107640932240), (107640932243, 107640932249), (107640932252, 107640932253), (107640932255, 107640932256)]
private def V_r145 : PLift (RootS F_r145 [(3, 2), (7, 2), (19, 4), (23, 1), (43, 1)] I_r145 = true) := ⟨by decide +kernel⟩
private def c_w196 : PLift ((goW PATS 5 F_r145 (pp F_r145) (ps F_r145) 45 0 I_r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r145 45 0 5 :=
  (runS hP V_r145.down c_w196.down (by decide) (by decide))

private def F_r146 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 4), (23, 1), (43, 2)]
private def I_r146 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2186913397166), (2186913397168, 2186913397169), (2186913397172, 2186913397178), (2186913397181, 2186913397182), (2186913397184, 2186913397185), (2444093074647, 2444093074648), (2444093074650, 2444093074651), (2444093074654, 2444093074660), (2444093074663, 2444093074664), (2444093074666, 4631006471813), (4631006471815, 4631006471816), (4631006471819, 4631006471825), (4631006471828, 4631006471829), (4631006471831, 4631006471832)]
private def V_r146 : PLift (RootS F_r146 [(3, 2), (7, 2), (19, 4), (23, 1), (43, 2)] I_r146 = true) := ⟨by decide +kernel⟩
private def c_w197 : PLift ((goW PATS 5 F_r146 (pp F_r146) (ps F_r146) 45 0 I_r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r146 45 0 5 :=
  (runS hP V_r146.down c_w197.down (by decide) (by decide))

private def F_r147 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 4), (23, 2), (43, 1)]
private def I_r147 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1172920882646), (1172920882648, 1172920882649), (1172920882652, 1172920882658), (1172920882661, 1172920882662), (1172920882664, 1172920882665), (1307305598067, 1307305598068), (1307305598070, 1307305598071), (1307305598074, 1307305598080), (1307305598083, 1307305598084), (1307305598086, 2480226480713), (2480226480715, 2480226480716), (2480226480719, 2480226480725), (2480226480728, 2480226480729), (2480226480731, 2480226480732)]
private def V_r147 : PLift (RootS F_r147 [(3, 2), (7, 2), (19, 4), (23, 2), (43, 1)] I_r147 = true) := ⟨by decide +kernel⟩
private def c_w198 : PLift ((goW PATS 5 F_r147 (pp F_r147) (ps F_r147) 45 0 I_r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r147 45 0 5 :=
  (runS hP V_r147.down c_w198.down (by decide) (by decide))

private def F_r148 : List (ℕ × ℕ) := [(3, 2), (7, 2), (19, 5), (23, 1), (43, 1)]
private def I_r148 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 965230392590), (965230392592, 965230392593), (965230392596, 965230392602), (965230392605, 965230392606), (965230392608, 965230392609), (1079948102751, 1079948102752), (1079948102754, 1079948102755), (1079948102758, 1079948102764), (1079948102767, 1079948102768), (1079948102770, 2045178495341), (2045178495343, 2045178495344), (2045178495347, 2045178495353), (2045178495356, 2045178495357), (2045178495359, 2045178495360)]
private def V_r148 : PLift (RootS F_r148 [(3, 2), (7, 2), (19, 5), (23, 1), (43, 1)] I_r148 = true) := ⟨by decide +kernel⟩
private def c_w199 : PLift ((goW PATS 5 F_r148 (pp F_r148) (ps F_r148) 45 0 I_r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r148 45 0 5 :=
  (runS hP V_r148.down c_w199.down (by decide) (by decide))

private def F_r149 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 1), (43, 1)]
private def I_r149 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 51816164), (51816166, 51816167), (51816170, 51816176), (51816179, 51816180), (51816182, 51816183), (58007817, 58007818), (58007820, 58007821), (58007824, 58007830), (58007833, 58007834), (58007836, 109823981), (109823983, 109823984), (109823987, 109823993), (109823996, 109823997), (109823999, 109824000)]
private def V_r149 : PLift (RootS F_r149 [(3, 2), (7, 3), (19, 1), (23, 1), (43, 1)] I_r149 = true) := ⟨by decide +kernel⟩
private def c_w200 : PLift ((goW PATS 5 F_r149 (pp F_r149) (ps F_r149) 45 0 I_r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r149 45 0 5 :=
  (runS hP V_r149.down c_w200.down (by decide) (by decide))

private def F_r150 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 1), (43, 2)]
private def I_r150 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2230591850), (2230591852, 2230591853), (2230591856, 2230591862), (2230591865, 2230591866), (2230591868, 2230591869), (2494336131, 2494336132), (2494336134, 2494336135), (2494336138, 2494336144), (2494336147, 2494336148), (2494336150, 4724927981), (4724927983, 4724927984), (4724927987, 4724927993), (4724927996, 4724927997), (4724927999, 4724928000)]
private def V_r150 : PLift (RootS F_r150 [(3, 2), (7, 3), (19, 1), (23, 1), (43, 2)] I_r150 = true) := ⟨by decide +kernel⟩
private def c_w201 : PLift ((goW PATS 5 F_r150 (pp F_r150) (ps F_r150) 45 0 I_r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r150 45 0 5 :=
  (runS hP V_r150.down c_w201.down (by decide) (by decide))

private def F_r151 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 1), (43, 3)]
private def I_r151 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 95917946348), (95917946350, 95917946351), (95917946354, 95917946360), (95917946363, 95917946364), (95917946366, 95917946367), (107256453633, 107256453634), (107256453636, 107256453637), (107256453640, 107256453646), (107256453649, 107256453650), (107256453652, 203174399981), (203174399983, 203174399984), (203174399987, 203174399993), (203174399996, 203174399997), (203174399999, 203174400000)]
private def V_r151 : PLift (RootS F_r151 [(3, 2), (7, 3), (19, 1), (23, 1), (43, 3)] I_r151 = true) := ⟨by decide +kernel⟩
private def c_w202 : PLift ((goW PATS 5 F_r151 (pp F_r151) (ps F_r151) 45 0 I_r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r151 45 0 5 :=
  (runS hP V_r151.down c_w202.down (by decide) (by decide))

private def F_r152 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 1), (43, 4)]
private def I_r152 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4124474189762), (4124474189764, 4124474189765), (4124474189768, 4124474189774), (4124474189777, 4124474189778), (4124474189780, 4124474189781), (4612027506219, 4612027506220), (4612027506222, 4612027506223), (4612027506226, 4612027506232), (4612027506235, 4612027506236), (4612027506238, 8736501695981), (8736501695983, 8736501695984), (8736501695987, 8736501695993), (8736501695996, 8736501695997), (8736501695999, 8736501696000)]
private def V_r152 : PLift (RootS F_r152 [(3, 2), (7, 3), (19, 1), (23, 1), (43, 4)] I_r152 = true) := ⟨by decide +kernel⟩
private def c_w203 : PLift ((goW PATS 5 F_r152 (pp F_r152) (ps F_r152) 45 0 I_r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r152 45 0 5 :=
  (runS hP V_r152.down c_w203.down (by decide) (by decide))

private def F_r153 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 2), (43, 1)]
private def I_r153 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1196348190), (1196348192, 1196348193), (1196348196, 1196348202), (1196348205, 1196348206), (1196348208, 1196348209), (1334179791, 1334179792), (1334179794, 1334179795), (1334179798, 1334179804), (1334179807, 1334179808), (1334179810, 2530527981), (2530527983, 2530527984), (2530527987, 2530527993), (2530527996, 2530527997), (2530527999, 2530528000)]
private def V_r153 : PLift (RootS F_r153 [(3, 2), (7, 3), (19, 1), (23, 2), (43, 1)] I_r153 = true) := ⟨by decide +kernel⟩
private def c_w204 : PLift ((goW PATS 5 F_r153 (pp F_r153) (ps F_r153) 45 0 I_r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r153 45 0 5 :=
  (runS hP V_r153.down c_w204.down (by decide) (by decide))

private def F_r154 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 2), (43, 2)]
private def I_r154 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 51500484968), (51500484970, 51500484971), (51500484974, 51500484980), (51500484983, 51500484984), (51500484986, 51500484987), (57369731013, 57369731014), (57369731016, 57369731017), (57369731020, 57369731026), (57369731029, 57369731030), (57369731032, 108870215981), (108870215983, 108870215984), (108870215987, 108870215993), (108870215996, 108870215997), (108870215999, 108870216000)]
private def V_r154 : PLift (RootS F_r154 [(3, 2), (7, 3), (19, 1), (23, 2), (43, 2)] I_r154 = true) := ⟨by decide +kernel⟩
private def c_w205 : PLift ((goW PATS 5 F_r154 (pp F_r154) (ps F_r154) 45 0 I_r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r154 45 0 5 :=
  (runS hP V_r154.down c_w205.down (by decide) (by decide))

private def F_r155 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 2), (43, 3)]
private def I_r155 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2214578366422), (2214578366424, 2214578366425), (2214578366428, 2214578366434), (2214578366437, 2214578366438), (2214578366440, 2214578366441), (2466898433559, 2466898433560), (2466898433562, 2466898433563), (2466898433566, 2466898433572), (2466898433575, 2466898433576), (2466898433578, 4681476799981), (4681476799983, 4681476799984), (4681476799987, 4681476799993), (4681476799996, 4681476799997), (4681476799999, 4681476800000)]
private def V_r155 : PLift (RootS F_r155 [(3, 2), (7, 3), (19, 1), (23, 2), (43, 3)] I_r155 = true) := ⟨by decide +kernel⟩
private def c_w206 : PLift ((goW PATS 5 F_r155 (pp F_r155) (ps F_r155) 45 0 I_r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r155 45 0 5 :=
  (runS hP V_r155.down c_w206.down (by decide) (by decide))

private def F_r156 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 3), (43, 1)]
private def I_r156 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 27520584788), (27520584790, 27520584791), (27520584794, 27520584800), (27520584803, 27520584804), (27520584806, 27520584807), (30686135193, 30686135194), (30686135196, 30686135197), (30686135200, 30686135206), (30686135209, 30686135210), (30686135212, 58206719981), (58206719983, 58206719984), (58206719987, 58206719993), (58206719996, 58206719997), (58206719999, 58206720000)]
private def V_r156 : PLift (RootS F_r156 [(3, 2), (7, 3), (19, 1), (23, 3), (43, 1)] I_r156 = true) := ⟨by decide +kernel⟩
private def c_w207 : PLift ((goW PATS 5 F_r156 (pp F_r156) (ps F_r156) 45 0 I_r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r156 45 0 5 :=
  (runS hP V_r156.down c_w207.down (by decide) (by decide))

private def F_r157 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 3), (43, 2)]
private def I_r157 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1184708026682), (1184708026684, 1184708026685), (1184708026688, 1184708026694), (1184708026697, 1184708026698), (1184708026700, 1184708026701), (1319503813299, 1319503813300), (1319503813302, 1319503813303), (1319503813306, 1319503813312), (1319503813315, 1319503813316), (1319503813318, 2504211839981), (2504211839983, 2504211839984), (2504211839987, 2504211839993), (2504211839996, 2504211839997), (2504211839999, 2504211840000)]
private def V_r157 : PLift (RootS F_r157 [(3, 2), (7, 3), (19, 1), (23, 3), (43, 2)] I_r157 = true) := ⟨by decide +kernel⟩
private def c_w208 : PLift ((goW PATS 5 F_r157 (pp F_r157) (ps F_r157) 45 0 I_r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r157 45 0 5 :=
  (runS hP V_r157.down c_w208.down (by decide) (by decide))

private def F_r158 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 1), (23, 4), (43, 1)]
private def I_r158 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 632978026542), (632978026544, 632978026545), (632978026548, 632978026554), (632978026557, 632978026558), (632978026560, 632978026561), (705781109439, 705781109440), (705781109442, 705781109443), (705781109446, 705781109452), (705781109455, 705781109456), (705781109458, 1338759135981), (1338759135983, 1338759135984), (1338759135987, 1338759135993), (1338759135996, 1338759135997), (1338759135999, 1338759136000)]
private def V_r158 : PLift (RootS F_r158 [(3, 2), (7, 3), (19, 1), (23, 4), (43, 1)] I_r158 = true) := ⟨by decide +kernel⟩
private def c_w209 : PLift ((goW PATS 5 F_r158 (pp F_r158) (ps F_r158) 45 0 I_r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r158 45 0 5 :=
  (runS hP V_r158.down c_w209.down (by decide) (by decide))

private def F_r159 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 2), (23, 1), (43, 1)]
private def I_r159 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 989998658), (989998660, 989998661), (989998664, 989998670), (989998673, 989998674), (989998676, 989998677), (1102148523, 1102148524), (1102148526, 1102148527), (1102148530, 1102148536), (1102148539, 1102148540), (1102148542, 2092147181), (2092147183, 2092147184), (2092147187, 2092147193), (2092147196, 2092147197), (2092147199, 2092147200)]
private def V_r159 : PLift (RootS F_r159 [(3, 2), (7, 3), (19, 2), (23, 1), (43, 1)] I_r159 = true) := ⟨by decide +kernel⟩
private def c_w210 : PLift ((goW PATS 5 F_r159 (pp F_r159) (ps F_r159) 45 0 I_r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r159 45 0 5 :=
  (runS hP V_r159.down c_w210.down (by decide) (by decide))

private def F_r160 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 2), (23, 1), (43, 2)]
private def I_r160 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 42617491892), (42617491894, 42617491895), (42617491898, 42617491904), (42617491907, 42617491908), (42617491910, 42617491911), (47392386489, 47392386490), (47392386492, 47392386493), (47392386496, 47392386502), (47392386505, 47392386506), (47392386508, 90009878381), (90009878383, 90009878384), (90009878387, 90009878393), (90009878396, 90009878397), (90009878399, 90009878400)]
private def V_r160 : PLift (RootS F_r160 [(3, 2), (7, 3), (19, 2), (23, 1), (43, 2)] I_r160 = true) := ⟨by decide +kernel⟩
private def c_w211 : PLift ((goW PATS 5 F_r160 (pp F_r160) (ps F_r160) 45 0 I_r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r160 45 0 5 :=
  (runS hP V_r160.down c_w211.down (by decide) (by decide))

private def F_r161 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 2), (23, 1), (43, 3)]
private def I_r161 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1832599700954), (1832599700956, 1832599700957), (1832599700960, 1832599700966), (1832599700969, 1832599700970), (1832599700972, 1832599700973), (2037872619027, 2037872619028), (2037872619030, 2037872619031), (2037872619034, 2037872619040), (2037872619043, 2037872619044), (2037872619046, 3870472319981), (3870472319983, 3870472319984), (3870472319987, 3870472319993), (3870472319996, 3870472319997), (3870472319999, 3870472320000)]
private def V_r161 : PLift (RootS F_r161 [(3, 2), (7, 3), (19, 2), (23, 1), (43, 3)] I_r161 = true) := ⟨by decide +kernel⟩
private def c_w212 : PLift ((goW PATS 5 F_r161 (pp F_r161) (ps F_r161) 45 0 I_r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r161 45 0 5 :=
  (runS hP V_r161.down c_w212.down (by decide) (by decide))

private def F_r162 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 2), (23, 2), (43, 1)]
private def I_r162 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 22857142352), (22857142354, 22857142355), (22857142358, 22857142364), (22857142367, 22857142368), (22857142370, 22857142371), (25349416029, 25349416030), (25349416032, 25349416033), (25349416036, 25349416042), (25349416045, 25349416046), (25349416048, 48206558381), (48206558383, 48206558384), (48206558387, 48206558393), (48206558396, 48206558397), (48206558399, 48206558400)]
private def V_r162 : PLift (RootS F_r162 [(3, 2), (7, 3), (19, 2), (23, 2), (43, 1)] I_r162 = true) := ⟨by decide +kernel⟩
private def c_w213 : PLift ((goW PATS 5 F_r162 (pp F_r162) (ps F_r162) 45 0 I_r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r162 45 0 5 :=
  (runS hP V_r162.down c_w213.down (by decide) (by decide))

private def F_r163 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 2), (23, 2), (43, 2)]
private def I_r163 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 983952725534), (983952725536, 983952725537), (983952725540, 983952725546), (983952725549, 983952725550), (983952725552, 983952725553), (1090024889247, 1090024889248), (1090024889250, 1090024889251), (1090024889254, 1090024889260), (1090024889263, 1090024889264), (1090024889266, 2073977614781), (2073977614783, 2073977614784), (2073977614787, 2073977614793), (2073977614796, 2073977614797), (2073977614799, 2073977614800)]
private def V_r163 : PLift (RootS F_r163 [(3, 2), (7, 3), (19, 2), (23, 2), (43, 2)] I_r163 = true) := ⟨by decide +kernel⟩
private def c_w214 : PLift ((goW PATS 5 F_r163 (pp F_r163) (ps F_r163) 45 0 I_r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r163 45 0 5 :=
  (runS hP V_r163.down c_w214.down (by decide) (by decide))

private def F_r164 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 2), (23, 3), (43, 1)]
private def I_r164 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 525801447314), (525801447316, 525801447317), (525801447320, 525801447326), (525801447329, 525801447330), (525801447332, 525801447333), (583036568667, 583036568668), (583036568670, 583036568671), (583036568674, 583036568680), (583036568683, 583036568684), (583036568686, 1108838015981), (1108838015983, 1108838015984), (1108838015987, 1108838015993), (1108838015996, 1108838015997), (1108838015999, 1108838016000)]
private def V_r164 : PLift (RootS F_r164 [(3, 2), (7, 3), (19, 2), (23, 3), (43, 1)] I_r164 = true) := ⟨by decide +kernel⟩
private def c_w215 : PLift ((goW PATS 5 F_r164 (pp F_r164) (ps F_r164) 45 0 I_r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r164 45 0 5 :=
  (runS hP V_r164.down c_w215.down (by decide) (by decide))

private def F_r165 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 3), (23, 1), (43, 1)]
private def I_r165 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 18815466044), (18815466046, 18815466047), (18815466050, 18815466056), (18815466059, 18815466060), (18815466062, 18815466063), (20940821937, 20940821938), (20940821940, 20940821941), (20940821944, 20940821950), (20940821953, 20940821954), (20940821956, 39756287981), (39756287983, 39756287984), (39756287987, 39756287993), (39756287996, 39756287997), (39756287999, 39756288000)]
private def V_r165 : PLift (RootS F_r165 [(3, 2), (7, 3), (19, 3), (23, 1), (43, 1)] I_r165 = true) := ⟨by decide +kernel⟩
private def c_w216 : PLift ((goW PATS 5 F_r165 (pp F_r165) (ps F_r165) 45 0 I_r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r165 45 0 5 :=
  (runS hP V_r165.down c_w216.down (by decide) (by decide))

private def F_r166 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 3), (23, 1), (43, 2)]
private def I_r166 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 809968592690), (809968592692, 809968592693), (809968592696, 809968592702), (809968592705, 809968592706), (809968592708, 809968592709), (900455343291, 900455343292), (900455343294, 900455343295), (900455343298, 900455343304), (900455343307, 900455343308), (900455343310, 1710423935981), (1710423935983, 1710423935984), (1710423935987, 1710423935993), (1710423935996, 1710423935997), (1710423935999, 1710423936000)]
private def V_r166 : PLift (RootS F_r166 [(3, 2), (7, 3), (19, 3), (23, 1), (43, 2)] I_r166 = true) := ⟨by decide +kernel⟩
private def c_w217 : PLift ((goW PATS 5 F_r166 (pp F_r166) (ps F_r166) 45 0 I_r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r166 45 0 5 :=
  (runS hP V_r166.down c_w217.down (by decide) (by decide))

private def F_r167 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 3), (23, 2), (43, 1)]
private def I_r167 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 434412231430), (434412231432, 434412231433), (434412231436, 434412231442), (434412231445, 434412231446), (434412231448, 434412231449), (481638904551, 481638904552), (481638904554, 481638904555), (481638904558, 481638904564), (481638904567, 481638904568), (481638904570, 916051135981), (916051135983, 916051135984), (916051135987, 916051135993), (916051135996, 916051135997), (916051135999, 916051136000)]
private def V_r167 : PLift (RootS F_r167 [(3, 2), (7, 3), (19, 3), (23, 2), (43, 1)] I_r167 = true) := ⟨by decide +kernel⟩
private def c_w218 : PLift ((goW PATS 5 F_r167 (pp F_r167) (ps F_r167) 45 0 I_r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r167 45 0 5 :=
  (runS hP V_r167.down c_w218.down (by decide) (by decide))

private def F_r168 : List (ℕ × ℕ) := [(3, 2), (7, 3), (19, 4), (23, 1), (43, 1)]
private def I_r168 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 357499346378), (357499346380, 357499346381), (357499346384, 357499346390), (357499346393, 357499346394), (357499346396, 357499346397), (397875616803, 397875616804), (397875616806, 397875616807), (397875616810, 397875616816), (397875616819, 397875616820), (397875616822, 755374963181), (755374963183, 755374963184), (755374963187, 755374963193), (755374963196, 755374963197), (755374963199, 755374963200)]
private def V_r168 : PLift (RootS F_r168 [(3, 2), (7, 3), (19, 4), (23, 1), (43, 1)] I_r168 = true) := ⟨by decide +kernel⟩
private def c_w219 : PLift ((goW PATS 5 F_r168 (pp F_r168) (ps F_r168) 45 0 I_r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r168 45 0 5 :=
  (runS hP V_r168.down c_w219.down (by decide) (by decide))

private def F_r169 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 1), (43, 1)]
private def I_r169 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 362987822), (362987824, 362987825), (362987828, 362987834), (362987837, 362987838), (362987840, 362987841), (406054719, 406054720), (406054722, 406054723), (406054726, 406054732), (406054735, 406054736), (406054738, 769042541), (769042543, 769042544), (769042547, 769042553), (769042556, 769042557), (769042559, 769042560)]
private def V_r169 : PLift (RootS F_r169 [(3, 2), (7, 4), (19, 1), (23, 1), (43, 1)] I_r169 = true) := ⟨by decide +kernel⟩
private def c_w220 : PLift ((goW PATS 5 F_r169 (pp F_r169) (ps F_r169) 45 0 I_r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r169 45 0 5 :=
  (runS hP V_r169.down c_w220.down (by decide) (by decide))

private def F_r170 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 1), (43, 2)]
private def I_r170 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 15625955384), (15625955386, 15625955387), (15625955390, 15625955396), (15625955399, 15625955400), (15625955402, 15625955403), (17460352917, 17460352918), (17460352920, 17460352921), (17460352924, 17460352930), (17460352933, 17460352934), (17460352936, 33086308301), (33086308303, 33086308304), (33086308307, 33086308313), (33086308316, 33086308317), (33086308319, 33086308320)]
private def V_r170 : PLift (RootS F_r170 [(3, 2), (7, 4), (19, 1), (23, 1), (43, 2)] I_r170 = true) := ⟨by decide +kernel⟩
private def c_w221 : PLift ((goW PATS 5 F_r170 (pp F_r170) (ps F_r170) 45 0 I_r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r170 45 0 5 :=
  (runS hP V_r170.down c_w221.down (by decide) (by decide))

private def F_r171 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 1), (43, 3)]
private def I_r171 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 671933560550), (671933560552, 671933560553), (671933560556, 671933560562), (671933560565, 671933560566), (671933560568, 671933560569), (750795175431, 750795175432), (750795175434, 750795175435), (750795175438, 750795175444), (750795175447, 750795175448), (750795175450, 1422728735981), (1422728735983, 1422728735984), (1422728735987, 1422728735993), (1422728735996, 1422728735997), (1422728735999, 1422728736000)]
private def V_r171 : PLift (RootS F_r171 [(3, 2), (7, 4), (19, 1), (23, 1), (43, 3)] I_r171 = true) := ⟨by decide +kernel⟩
private def c_w222 : PLift ((goW PATS 5 F_r171 (pp F_r171) (ps F_r171) 45 0 I_r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r171 45 0 5 :=
  (runS hP V_r171.down c_w222.down (by decide) (by decide))

private def F_r172 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 2), (43, 1)]
private def I_r172 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 8380763764), (8380763766, 8380763767), (8380763770, 8380763776), (8380763779, 8380763780), (8380763782, 8380763783), (9339258537, 9339258538), (9339258540, 9339258541), (9339258544, 9339258550), (9339258553, 9339258554), (9339258556, 17720022301), (17720022303, 17720022304), (17720022307, 17720022313), (17720022316, 17720022317), (17720022319, 17720022320)]
private def V_r172 : PLift (RootS F_r172 [(3, 2), (7, 4), (19, 1), (23, 2), (43, 1)] I_r172 = true) := ⟨by decide +kernel⟩
private def c_w223 : PLift ((goW PATS 5 F_r172 (pp F_r172) (ps F_r172) 45 0 I_r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r172 45 0 5 :=
  (runS hP V_r172.down c_w223.down (by decide) (by decide))

private def F_r173 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 2), (43, 2)]
private def I_r173 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 360775570430), (360775570432, 360775570433), (360775570436, 360775570442), (360775570445, 360775570446), (360775570448, 360775570449), (401588117091, 401588117092), (401588117094, 401588117095), (401588117098, 401588117104), (401588117107, 401588117108), (401588117110, 762363687521), (762363687523, 762363687524), (762363687527, 762363687533), (762363687536, 762363687537), (762363687539, 762363687540)]
private def V_r173 : PLift (RootS F_r173 [(3, 2), (7, 4), (19, 1), (23, 2), (43, 2)] I_r173 = true) := ⟨by decide +kernel⟩
private def c_w224 : PLift ((goW PATS 5 F_r173 (pp F_r173) (ps F_r173) 45 0 I_r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r173 45 0 5 :=
  (runS hP V_r173.down c_w224.down (by decide) (by decide))

private def F_r174 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 3), (43, 1)]
private def I_r174 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 192789610430), (192789610432, 192789610433), (192789610436, 192789610442), (192789610445, 192789610446), (192789610448, 192789610449), (214802946351, 214802946352), (214802946354, 214802946355), (214802946358, 214802946364), (214802946367, 214802946368), (214802946370, 407592556781), (407592556783, 407592556784), (407592556787, 407592556793), (407592556796, 407592556797), (407592556799, 407592556800)]
private def V_r174 : PLift (RootS F_r174 [(3, 2), (7, 4), (19, 1), (23, 3), (43, 1)] I_r174 = true) := ⟨by decide +kernel⟩
private def c_w225 : PLift ((goW PATS 5 F_r174 (pp F_r174) (ps F_r174) 45 0 I_r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r174 45 0 5 :=
  (runS hP V_r174.down c_w225.down (by decide) (by decide))

private def F_r175 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 1), (23, 4), (43, 1)]
private def I_r175 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4434193083748), (4434193083750, 4434193083751), (4434193083754, 4434193083760), (4434193083763, 4434193083764), (4434193083766, 4434193083767), (4940467766073, 4940467766074), (4940467766076, 4940467766077), (4940467766080, 4940467766086), (4940467766089, 4940467766090), (4940467766092, 9374660849821), (9374660849823, 9374660849824), (9374660849827, 9374660849833), (9374660849836, 9374660849837), (9374660849839, 9374660849840)]
private def V_r175 : PLift (RootS F_r175 [(3, 2), (7, 4), (19, 1), (23, 4), (43, 1)] I_r175 = true) := ⟨by decide +kernel⟩
private def c_w226 : PLift ((goW PATS 5 F_r175 (pp F_r175) (ps F_r175) 45 0 I_r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r175 45 0 5 :=
  (runS hP V_r175.down c_w226.down (by decide) (by decide))

private def F_r176 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 2), (23, 1), (43, 1)]
private def I_r176 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 6935221088), (6935221090, 6935221091), (6935221094, 6935221100), (6935221103, 6935221104), (6935221106, 6935221107), (7715039661, 7715039662), (7715039664, 7715039665), (7715039668, 7715039674), (7715039677, 7715039678), (7715039680, 14650260749), (14650260751, 14650260752), (14650260755, 14650260761), (14650260764, 14650260765), (14650260767, 14650260768)]
private def V_r176 : PLift (RootS F_r176 [(3, 2), (7, 4), (19, 2), (23, 1), (43, 1)] I_r176 = true) := ⟨by decide +kernel⟩
private def c_w227 : PLift ((goW PATS 5 F_r176 (pp F_r176) (ps F_r176) 45 0 I_r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r176 45 0 5 :=
  (runS hP V_r176.down c_w227.down (by decide) (by decide))

private def F_r177 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 2), (23, 1), (43, 2)]
private def I_r177 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 298547468054), (298547468056, 298547468057), (298547468060, 298547468066), (298547468069, 298547468070), (298547468072, 298547468073), (331746705423, 331746705424), (331746705426, 331746705427), (331746705430, 331746705436), (331746705439, 331746705440), (331746705442, 630294173477), (630294173479, 630294173480), (630294173483, 630294173489), (630294173492, 630294173493), (630294173495, 630294173496)]
private def V_r177 : PLift (RootS F_r177 [(3, 2), (7, 4), (19, 2), (23, 1), (43, 2)] I_r177 = true) := ⟨by decide +kernel⟩
private def c_w228 : PLift ((goW PATS 5 F_r177 (pp F_r177) (ps F_r177) 45 0 I_r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r177 45 0 5 :=
  (runS hP V_r177.down c_w228.down (by decide) (by decide))

private def F_r178 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 2), (23, 2), (43, 1)]
private def I_r178 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 160120512974), (160120512976, 160120512977), (160120512980, 160120512986), (160120512989, 160120512990), (160120512992, 160120512993), (177445912203, 177445912204), (177445912206, 177445912207), (177445912210, 177445912216), (177445912219, 177445912220), (177445912222, 337566425177), (337566425179, 337566425180), (337566425183, 337566425189), (337566425192, 337566425193), (337566425195, 337566425196)]
private def V_r178 : PLift (RootS F_r178 [(3, 2), (7, 4), (19, 2), (23, 2), (43, 1)] I_r178 = true) := ⟨by decide +kernel⟩
private def c_w229 : PLift ((goW PATS 5 F_r178 (pp F_r178) (ps F_r178) 45 0 I_r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r178 45 0 5 :=
  (runS hP V_r178.down c_w229.down (by decide) (by decide))

private def F_r179 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 2), (23, 3), (43, 1)]
private def I_r179 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3683382226352), (3683382226354, 3683382226355), (3683382226358, 3683382226364), (3683382226367, 3683382226368), (3683382226370, 3683382226371), (4081255980669, 4081255980670), (4081255980672, 4081255980673), (4081255980676, 4081255980682), (4081255980685, 4081255980686), (4081255980688, 7764638207021), (7764638207023, 7764638207024), (7764638207027, 7764638207033), (7764638207036, 7764638207037), (7764638207039, 7764638207040)]
private def V_r179 : PLift (RootS F_r179 [(3, 2), (7, 4), (19, 2), (23, 3), (43, 1)] I_r179 = true) := ⟨by decide +kernel⟩
private def c_w230 : PLift ((goW PATS 5 F_r179 (pp F_r179) (ps F_r179) 45 0 I_r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r179 45 0 5 :=
  (runS hP V_r179.down c_w230.down (by decide) (by decide))

private def F_r180 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 3), (23, 1), (43, 1)]
private def I_r180 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 131807653142), (131807653144, 131807653145), (131807653148, 131807653154), (131807653157, 131807653158), (131807653160, 131807653161), (146585753559, 146585753560), (146585753562, 146585753563), (146585753566, 146585753572), (146585753575, 146585753576), (146585753578, 278393406701), (278393406703, 278393406704), (278393406707, 278393406713), (278393406716, 278393406717), (278393406719, 278393406720)]
private def V_r180 : PLift (RootS F_r180 [(3, 2), (7, 4), (19, 3), (23, 1), (43, 1)] I_r180 = true) := ⟨by decide +kernel⟩
private def c_w231 : PLift ((goW PATS 5 F_r180 (pp F_r180) (ps F_r180) 45 0 I_r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r180 45 0 5 :=
  (runS hP V_r180.down c_w231.down (by decide) (by decide))

private def F_r181 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 3), (23, 2), (43, 1)]
private def I_r181 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 3043175747964), (3043175747966, 3043175747967), (3043175747970, 3043175747976), (3043175747979, 3043175747980), (3043175747982, 3043175747983), (3371472331857, 3371472331858), (3371472331860, 3371472331861), (3371472331864, 3371472331870), (3371472331873, 3371472331874), (3371472331876, 6414648079821), (6414648079823, 6414648079824), (6414648079827, 6414648079833), (6414648079836, 6414648079837), (6414648079839, 6414648079840)]
private def V_r181 : PLift (RootS F_r181 [(3, 2), (7, 4), (19, 3), (23, 2), (43, 1)] I_r181 = true) := ⟨by decide +kernel⟩
private def c_w232 : PLift ((goW PATS 5 F_r181 (pp F_r181) (ps F_r181) 45 0 I_r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r181 45 0 5 :=
  (runS hP V_r181.down c_w232.down (by decide) (by decide))

private def F_r182 : List (ℕ × ℕ) := [(3, 2), (7, 4), (19, 4), (23, 1), (43, 1)]
private def I_r182 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2504383862168), (2504383862170, 2504383862171), (2504383862174, 2504383862180), (2504383862183, 2504383862184), (2504383862186, 2504383862187), (2785129317621, 2785129317622), (2785129317624, 2785129317625), (2785129317628, 2785129317634), (2785129317637, 2785129317638), (2785129317640, 5289513179789), (5289513179791, 5289513179792), (5289513179795, 5289513179801), (5289513179804, 5289513179805), (5289513179807, 5289513179808)]
private def V_r182 : PLift (RootS F_r182 [(3, 2), (7, 4), (19, 4), (23, 1), (43, 1)] I_r182 = true) := ⟨by decide +kernel⟩
private def c_w233 : PLift ((goW PATS 5 F_r182 (pp F_r182) (ps F_r182) 45 0 I_r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r182 45 0 5 :=
  (runS hP V_r182.down c_w233.down (by decide) (by decide))

private def F_r183 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 1), (23, 1), (43, 1)]
private def I_r183 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2541189428), (2541189430, 2541189431), (2541189434, 2541189440), (2541189443, 2541189444), (2541189446, 2541189447), (2842383033, 2842383034), (2842383036, 2842383037), (2842383040, 2842383046), (2842383049, 2842383050), (2842383052, 5383572461), (5383572463, 5383572464), (5383572467, 5383572473), (5383572476, 5383572477), (5383572479, 5383572480)]
private def V_r183 : PLift (RootS F_r183 [(3, 2), (7, 5), (19, 1), (23, 1), (43, 1)] I_r183 = true) := ⟨by decide +kernel⟩
private def c_w234 : PLift ((goW PATS 5 F_r183 (pp F_r183) (ps F_r183) 45 0 I_r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r183 45 0 5 :=
  (runS hP V_r183.down c_w234.down (by decide) (by decide))

private def F_r184 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 1), (23, 1), (43, 2)]
private def I_r184 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 109393500122), (109393500124, 109393500125), (109393500128, 109393500134), (109393500137, 109393500138), (109393500140, 109393500141), (122222470419, 122222470420), (122222470422, 122222470423), (122222470426, 122222470432), (122222470435, 122222470436), (122222470438, 231615970541), (231615970543, 231615970544), (231615970547, 231615970553), (231615970556, 231615970557), (231615970559, 231615970560)]
private def V_r184 : PLift (RootS F_r184 [(3, 2), (7, 5), (19, 1), (23, 1), (43, 2)] I_r184 = true) := ⟨by decide +kernel⟩
private def c_w235 : PLift ((goW PATS 5 F_r184 (pp F_r184) (ps F_r184) 45 0 I_r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r184 45 0 5 :=
  (runS hP V_r184.down c_w235.down (by decide) (by decide))

private def F_r185 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 1), (23, 1), (43, 3)]
private def I_r185 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 4704042859964), (4704042859966, 4704042859967), (4704042859970, 4704042859976), (4704042859979, 4704042859980), (4704042859982, 4704042859983), (5255566228017, 5255566228018), (5255566228020, 5255566228021), (5255566228024, 5255566228030), (5255566228033, 5255566228034), (5255566228036, 9959609087981), (9959609087983, 9959609087984), (9959609087987, 9959609087993), (9959609087996, 9959609087997), (9959609087999, 9959609088000)]
private def V_r185 : PLift (RootS F_r185 [(3, 2), (7, 5), (19, 1), (23, 1), (43, 3)] I_r185 = true) := ⟨by decide +kernel⟩
private def c_w236 : PLift ((goW PATS 5 F_r185 (pp F_r185) (ps F_r185) 45 0 I_r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r185 45 0 5 :=
  (runS hP V_r185.down c_w236.down (by decide) (by decide))

private def F_r186 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 1), (23, 2), (43, 1)]
private def I_r186 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 58671672782), (58671672784, 58671672785), (58671672788, 58671672794), (58671672797, 58671672798), (58671672800, 58671672801), (65374809759, 65374809760), (65374809762, 65374809763), (65374809766, 65374809772), (65374809775, 65374809776), (65374809778, 124046482541), (124046482543, 124046482544), (124046482547, 124046482553), (124046482556, 124046482557), (124046482559, 124046482560)]
private def V_r186 : PLift (RootS F_r186 [(3, 2), (7, 5), (19, 1), (23, 2), (43, 1)] I_r186 = true) := ⟨by decide +kernel⟩
private def c_w237 : PLift ((goW PATS 5 F_r186 (pp F_r186) (ps F_r186) 45 0 I_r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r186 45 0 5 :=
  (runS hP V_r186.down c_w237.down (by decide) (by decide))

private def F_r187 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 1), (23, 2), (43, 2)]
private def I_r187 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2525701168664), (2525701168666, 2525701168667), (2525701168670, 2525701168676), (2525701168679, 2525701168680), (2525701168682, 2525701168683), (2811116819637, 2811116819638), (2811116819640, 2811116819641), (2811116819644, 2811116819650), (2811116819653, 2811116819654), (2811116819656, 5336817988301), (5336817988303, 5336817988304), (5336817988307, 5336817988313), (5336817988316, 5336817988317), (5336817988319, 5336817988320)]
private def V_r187 : PLift (RootS F_r187 [(3, 2), (7, 5), (19, 1), (23, 2), (43, 2)] I_r187 = true) := ⟨by decide +kernel⟩
private def c_w238 : PLift ((goW PATS 5 F_r187 (pp F_r187) (ps F_r187) 45 0 I_r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r187 45 0 5 :=
  (runS hP V_r187.down c_w238.down (by decide) (by decide))

private def F_r188 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 1), (23, 3), (43, 1)]
private def I_r188 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1349672789924), (1349672789926, 1349672789927), (1349672789930, 1349672789936), (1349672789939, 1349672789940), (1349672789942, 1349672789943), (1503620624457, 1503620624458), (1503620624460, 1503620624461), (1503620624464, 1503620624470), (1503620624473, 1503620624474), (1503620624476, 2853293414381), (2853293414383, 2853293414384), (2853293414387, 2853293414393), (2853293414396, 2853293414397), (2853293414399, 2853293414400)]
private def V_r188 : PLift (RootS F_r188 [(3, 2), (7, 5), (19, 1), (23, 3), (43, 1)] I_r188 = true) := ⟨by decide +kernel⟩
private def c_w239 : PLift ((goW PATS 5 F_r188 (pp F_r188) (ps F_r188) 45 0 I_r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r188 45 0 5 :=
  (runS hP V_r188.down c_w239.down (by decide) (by decide))

private def F_r189 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 2), (23, 1), (43, 1)]
private def I_r189 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 48551778098), (48551778100, 48551778101), (48551778104, 48551778110), (48551778113, 48551778114), (48551778116, 48551778117), (54005277627, 54005277628), (54005277630, 54005277631), (54005277634, 54005277640), (54005277643, 54005277644), (54005277646, 102557055725), (102557055727, 102557055728), (102557055731, 102557055737), (102557055740, 102557055741), (102557055743, 102557055744)]
private def V_r189 : PLift (RootS F_r189 [(3, 2), (7, 5), (19, 2), (23, 1), (43, 1)] I_r189 = true) := ⟨by decide +kernel⟩
private def c_w240 : PLift ((goW PATS 5 F_r189 (pp F_r189) (ps F_r189) 45 0 I_r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r189 45 0 5 :=
  (runS hP V_r189.down c_w240.down (by decide) (by decide))

private def F_r190 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 2), (23, 1), (43, 2)]
private def I_r190 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2090057301188), (2090057301190, 2090057301191), (2090057301194, 2090057301200), (2090057301203, 2090057301204), (2090057301206, 2090057301207), (2322226937961, 2322226937962), (2322226937964, 2322226937965), (2322226937968, 2322226937974), (2322226937977, 2322226937978), (2322226937980, 4412284239149), (4412284239151, 4412284239152), (4412284239155, 4412284239161), (4412284239164, 4412284239165), (4412284239167, 4412284239168)]
private def V_r190 : PLift (RootS F_r190 [(3, 2), (7, 5), (19, 2), (23, 1), (43, 2)] I_r190 = true) := ⟨by decide +kernel⟩
private def c_w241 : PLift ((goW PATS 5 F_r190 (pp F_r190) (ps F_r190) 45 0 I_r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r190 45 0 5 :=
  (runS hP V_r190.down c_w241.down (by decide) (by decide))

private def F_r191 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 2), (23, 2), (43, 1)]
private def I_r191 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 1120964107328), (1120964107330, 1120964107331), (1120964107334, 1120964107340), (1120964107343, 1120964107344), (1120964107346, 1120964107347), (1242121385421, 1242121385422), (1242121385424, 1242121385425), (1242121385428, 1242121385434), (1242121385437, 1242121385438), (1242121385440, 2363085492749), (2363085492751, 2363085492752), (2363085492755, 2363085492761), (2363085492764, 2363085492765), (2363085492767, 2363085492768)]
private def V_r191 : PLift (RootS F_r191 [(3, 2), (7, 5), (19, 2), (23, 2), (43, 1)] I_r191 = true) := ⟨by decide +kernel⟩
private def c_w242 : PLift ((goW PATS 5 F_r191 (pp F_r191) (ps F_r191) 45 0 I_r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r191 45 0 5 :=
  (runS hP V_r191.down c_w242.down (by decide) (by decide))

private def F_r192 : List (ℕ × ℕ) := [(3, 2), (7, 5), (19, 3), (23, 1), (43, 1)]
private def I_r192 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 922752962828), (922752962830, 922752962831), (922752962834, 922752962840), (922752962843, 922752962844), (922752962846, 922752962847), (1026100274913, 1026100274914), (1026100274916, 1026100274917), (1026100274920, 1026100274926), (1026100274929, 1026100274930), (1026100274932, 1948853237741), (1948853237743, 1948853237744), (1948853237747, 1948853237753), (1948853237756, 1948853237757), (1948853237759, 1948853237760)]
private def V_r192 : PLift (RootS F_r192 [(3, 2), (7, 5), (19, 3), (23, 1), (43, 1)] I_r192 = true) := ⟨by decide +kernel⟩
private def c_w243 : PLift ((goW PATS 5 F_r192 (pp F_r192) (ps F_r192) 45 0 I_r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r192 45 0 5 :=
  (runS hP V_r192.down c_w243.down (by decide) (by decide))

private def F_r193 : List (ℕ × ℕ) := [(3, 2), (7, 6), (19, 1), (23, 1), (43, 1)]
private def I_r193 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 17788600670), (17788600672, 17788600673), (17788600676, 17788600682), (17788600685, 17788600686), (17788600688, 17788600689), (19896681231, 19896681232), (19896681234, 19896681235), (19896681238, 19896681244), (19896681247, 19896681248), (19896681250, 37685281901), (37685281903, 37685281904), (37685281907, 37685281913), (37685281916, 37685281917), (37685281919, 37685281920)]
private def V_r193 : PLift (RootS F_r193 [(3, 2), (7, 6), (19, 1), (23, 1), (43, 1)] I_r193 = true) := ⟨by decide +kernel⟩
private def c_w244 : PLift ((goW PATS 5 F_r193 (pp F_r193) (ps F_r193) 45 0 I_r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r193 45 0 5 :=
  (runS hP V_r193.down c_w244.down (by decide) (by decide))

private def F_r194 : List (ℕ × ℕ) := [(3, 2), (7, 6), (19, 1), (23, 1), (43, 2)]
private def I_r194 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 765766313288), (765766313290, 765766313291), (765766313294, 765766313300), (765766313303, 765766313304), (765766313306, 765766313307), (855557292933, 855557292934), (855557292936, 855557292937), (855557292940, 855557292946), (855557292949, 855557292950), (855557292952, 1621323606221), (1621323606223, 1621323606224), (1621323606227, 1621323606233), (1621323606236, 1621323606237), (1621323606239, 1621323606240)]
private def V_r194 : PLift (RootS F_r194 [(3, 2), (7, 6), (19, 1), (23, 1), (43, 2)] I_r194 = true) := ⟨by decide +kernel⟩
private def c_w245 : PLift ((goW PATS 5 F_r194 (pp F_r194) (ps F_r194) 45 0 I_r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r194 45 0 5 :=
  (runS hP V_r194.down c_w245.down (by decide) (by decide))

private def F_r195 : List (ℕ × ℕ) := [(3, 2), (7, 6), (19, 1), (23, 2), (43, 1)]
private def I_r195 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 410708035908), (410708035910, 410708035911), (410708035914, 410708035920), (410708035923, 410708035924), (410708035926, 410708035927), (457623668313, 457623668314), (457623668316, 457623668317), (457623668320, 457623668326), (457623668329, 457623668330), (457623668332, 868331704221), (868331704223, 868331704224), (868331704227, 868331704233), (868331704236, 868331704237), (868331704239, 868331704240)]
private def V_r195 : PLift (RootS F_r195 [(3, 2), (7, 6), (19, 1), (23, 2), (43, 1)] I_r195 = true) := ⟨by decide +kernel⟩
private def c_w246 : PLift ((goW PATS 5 F_r195 (pp F_r195) (ps F_r195) 45 0 I_r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r195 45 0 5 :=
  (runS hP V_r195.down c_w246.down (by decide) (by decide))

private def F_r196 : List (ℕ × ℕ) := [(3, 2), (7, 6), (19, 2), (23, 1), (43, 1)]
private def I_r196 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 339867677168), (339867677170, 339867677171), (339867677174, 339867677180), (339867677183, 339867677184), (339867677186, 339867677187), (378036943389, 378036943390), (378036943392, 378036943393), (378036943396, 378036943402), (378036943405, 378036943406), (378036943408, 717904620557), (717904620559, 717904620560), (717904620563, 717904620569), (717904620572, 717904620573), (717904620575, 717904620576)]
private def V_r196 : PLift (RootS F_r196 [(3, 2), (7, 6), (19, 2), (23, 1), (43, 1)] I_r196 = true) := ⟨by decide +kernel⟩
private def c_w247 : PLift ((goW PATS 5 F_r196 (pp F_r196) (ps F_r196) 45 0 I_r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r196 45 0 5 :=
  (runS hP V_r196.down c_w247.down (by decide) (by decide))

private def F_r197 : List (ℕ × ℕ) := [(3, 2), (7, 7), (19, 1), (23, 1), (43, 1)]
private def I_r197 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 124520479364), (124520479366, 124520479367), (124520479370, 124520479376), (124520479379, 124520479380), (124520479382, 124520479383), (139276768617, 139276768618), (139276768620, 139276768621), (139276768624, 139276768630), (139276768633, 139276768634), (139276768636, 263797247981), (263797247983, 263797247984), (263797247987, 263797247993), (263797247996, 263797247997), (263797247999, 263797248000)]
private def V_r197 : PLift (RootS F_r197 [(3, 2), (7, 7), (19, 1), (23, 1), (43, 1)] I_r197 = true) := ⟨by decide +kernel⟩
private def c_w248 : PLift ((goW PATS 5 F_r197 (pp F_r197) (ps F_r197) 45 0 I_r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r197 45 0 5 :=
  (runS hP V_r197.down c_w248.down (by decide) (by decide))

private def F_r198 : List (ℕ × ℕ) := [(3, 2), (7, 7), (19, 1), (23, 2), (43, 1)]
private def I_r198 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2874962577790), (2874962577792, 2874962577793), (2874962577796, 2874962577802), (2874962577805, 2874962577806), (2874962577808, 2874962577809), (3203365678191, 3203365678192), (3203365678194, 3203365678195), (3203365678198, 3203365678204), (3203365678207, 3203365678208), (3203365678210, 6078328255981), (6078328255983, 6078328255984), (6078328255987, 6078328255993), (6078328255996, 6078328255997), (6078328255999, 6078328256000)]
private def V_r198 : PLift (RootS F_r198 [(3, 2), (7, 7), (19, 1), (23, 2), (43, 1)] I_r198 = true) := ⟨by decide +kernel⟩
private def c_w249 : PLift ((goW PATS 5 F_r198 (pp F_r198) (ps F_r198) 45 0 I_r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r198 45 0 5 :=
  (runS hP V_r198.down c_w249.down (by decide) (by decide))

private def F_r199 : List (ℕ × ℕ) := [(3, 2), (7, 7), (19, 2), (23, 1), (43, 1)]
private def I_r199 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 2379078970658), (2379078970660, 2379078970661), (2379078970664, 2379078970670), (2379078970673, 2379078970674), (2379078970676, 2379078970677), (2646258603723, 2646258603724), (2646258603726, 2646258603727), (2646258603730, 2646258603736), (2646258603739, 2646258603740), (2646258603742, 5025337574381), (5025337574383, 5025337574384), (5025337574387, 5025337574393), (5025337574396, 5025337574397), (5025337574399, 5025337574400)]
private def V_r199 : PLift (RootS F_r199 [(3, 2), (7, 7), (19, 2), (23, 1), (43, 1)] I_r199 = true) := ⟨by decide +kernel⟩
private def c_w250 : PLift ((goW PATS 5 F_r199 (pp F_r199) (ps F_r199) 45 0 I_r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r199 45 0 5 :=
  (runS hP V_r199.down c_w250.down (by decide) (by decide))

private def F_r200 : List (ℕ × ℕ) := [(3, 2), (7, 8), (19, 1), (23, 1), (43, 1)]
private def I_r200 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 13), (16, 17), (19, 871643630222), (871643630224, 871643630225), (871643630228, 871643630234), (871643630237, 871643630238), (871643630240, 871643630241), (974937380319, 974937380320), (974937380322, 974937380323), (974937380326, 974937380332), (974937380335, 974937380336), (974937380338, 1846581010541), (1846581010543, 1846581010544), (1846581010547, 1846581010553), (1846581010556, 1846581010557), (1846581010559, 1846581010560)]
private def V_r200 : PLift (RootS F_r200 [(3, 2), (7, 8), (19, 1), (23, 1), (43, 1)] I_r200 = true) := ⟨by decide +kernel⟩
private def c_w251 : PLift ((goW PATS 5 F_r200 (pp F_r200) (ps F_r200) 45 0 I_r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r200 45 0 5 :=
  (runS hP V_r200.down c_w251.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (43, 1, false)] 45 5 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, ha1, _⟩
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  rcases hs4 with ⟨_, rfl, ha4, _⟩
  have key : Ext [(3, 2), (7, e1), (19, e2), (23, e3), (43, e4)] 45 0 5 := by
    rcases Nat.lt_or_ge 8 e1 with hk1 | hk1
    · exact ext_kill (l1 := [(3, 2), (7, 9), (19, 1), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
    interval_cases e1
    · rcases Nat.lt_or_ge 6 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 7), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 1), (23, 6), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 1), (23, 1), (43, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n15 hP
          · exact n22 hP
          · exact n25 hP
          · exact n26 hP
          · exact n27 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 1), (23, 2), (43, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n38 hP
          · exact n42 hP
          · exact n43 hP
          · exact n44 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 1), (23, 3), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n48 hP
          · exact n49 hP
          · exact n50 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 1), (23, 4), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n53 hP
          · exact n54 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 1), (23, 5), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n55 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 2), (23, 5), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 2), (23, 1), (43, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n68 hP
          · exact n74 hP
          · exact n75 hP
          · exact n76 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 2), (23, 2), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n82 hP
          · exact n85 hP
          · exact n86 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 2), (23, 3), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n89 hP
          · exact n90 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 2), (23, 4), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n92 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 3), (23, 5), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 3), (23, 1), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n99 hP
          · exact n100 hP
          · exact n101 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 3), (23, 2), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n104 hP
          · exact n106 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 3), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n108 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 3), (23, 4), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n109 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 4), (23, 4), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 4), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n112 hP
          · exact n113 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 4), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n115 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 4), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n116 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 5), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 5), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n117 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 5), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n118 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 6), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 1), (19, 6), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n119 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 6), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 1), (23, 6), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 1), (23, 1), (43, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n120 hP
          · exact n121 hP
          · exact n122 hP
          · exact n123 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 1), (23, 2), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n124 hP
          · exact n125 hP
          · exact n126 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 1), (23, 3), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n127 hP
          · exact n128 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 1), (23, 4), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n129 hP
          · exact n130 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 1), (23, 5), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n131 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 2), (23, 5), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 2), (23, 1), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n132 hP
          · exact n133 hP
          · exact n134 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 2), (23, 2), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n135 hP
          · exact n136 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 2), (23, 3), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n137 hP
          · exact n138 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 2), (23, 4), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n139 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 3), (23, 4), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 3), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n140 hP
          · exact n141 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 3), (23, 2), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n142 hP
          · exact n143 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 3), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n144 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 4), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 4), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n145 hP
          · exact n146 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 4), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n147 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 5), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 2), (19, 5), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n148 hP
    · rcases Nat.lt_or_ge 4 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 5), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 1), (23, 5), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 1), (23, 1), (43, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n149 hP
          · exact n150 hP
          · exact n151 hP
          · exact n152 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 1), (23, 2), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n153 hP
          · exact n154 hP
          · exact n155 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 1), (23, 3), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n156 hP
          · exact n157 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 1), (23, 4), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n158 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 2), (23, 4), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 2), (23, 1), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n159 hP
          · exact n160 hP
          · exact n161 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 2), (23, 2), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n162 hP
          · exact n163 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 2), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n164 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 3), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 3), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n165 hP
          · exact n166 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 3), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n167 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 4), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 3), (19, 4), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n168 hP
    · rcases Nat.lt_or_ge 4 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 5), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 1), (23, 5), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 1), (23, 1), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n169 hP
          · exact n170 hP
          · exact n171 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 1), (23, 2), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n172 hP
          · exact n173 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 1), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n174 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 1), (23, 4), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n175 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 2), (23, 4), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 2), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n176 hP
          · exact n177 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 2), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n178 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 2), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n179 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 3), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 3), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n180 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 3), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n181 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 4), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 4), (19, 4), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n182 hP
    · rcases Nat.lt_or_ge 3 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 4), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 1), (23, 4), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 1), (23, 1), (43, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n183 hP
          · exact n184 hP
          · exact n185 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 1), (23, 2), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n186 hP
          · exact n187 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 1), (23, 3), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n188 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 2), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 2), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n189 hP
          · exact n190 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 2), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n191 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 3), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 5), (19, 3), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n192 hP
    · rcases Nat.lt_or_ge 2 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 6), (19, 3), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 6), (19, 1), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 6), (19, 1), (23, 1), (43, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n193 hP
          · exact n194 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 6), (19, 1), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n195 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 6), (19, 2), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 6), (19, 2), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n196 hP
    · rcases Nat.lt_or_ge 2 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 7), (19, 3), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 7), (19, 1), (23, 3), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 7), (19, 1), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n197 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 7), (19, 1), (23, 2), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n198 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 7), (19, 2), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 7), (19, 2), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n199 hP
    · rcases Nat.lt_or_ge 1 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 2), (7, 8), (19, 2), (23, 1), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 2), (7, 8), (19, 1), (23, 2), (43, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 2), (7, 8), (19, 1), (23, 1), (43, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n200 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S175A

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := Erdos470S175A.link
