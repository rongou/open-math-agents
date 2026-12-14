import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1: the link for prefix 3*5*13^a*19^b*31^c (3 and 5 to the first power, 13, 19 and 31 to any power) with four more primes from 39; the six premises cover the first new prime from 45 and the cases with 41 or 43 next.
The premises are used inside the search: when the search reaches a prefix that a premise covers, it stops at the
premise's start. The rest is closed by a kernel-checked search over the remaining primes with abundance and size caps;
the last prime is handled through subset-sum interval lists, and the search is cut into small checks joined by
window-split and peel lemmas. The divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs
of `bdolan02` (PRs 235310, 235023); the search engine extends workers s165, s169 and s173; the premise covers are by s175. -/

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
  [([(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false)], 45, 4),
   ([(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false), (43, 1, false)], 45, 2),
   ([(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (43, 1, false), (47, 1, false)], 49, 2),
   ([(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false), (47, 1, false)], 49, 2),
   ([(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (43, 1, false)], 55, 3),
   ([(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false)], 55, 3)]

private def Facts : Prop :=
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false)] 45 4 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (43, 1, false), (47, 1, false)] 49 2 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (43, 1, false)] 55 3 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false), (43, 1, false)] 45 2 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false), (47, 1, false)] 49 2 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false)] 55 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hf.1
  · exact hf.2.2.2.1
  · exact hf.2.1
  · exact hf.2.2.2.2.1
  · exact hf.2.2.1
  · exact hf.2.2.2.2.2

private noncomputable def F_r0 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1)]
private noncomputable def I_r0 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 100154), (100156, 100158), (100160, 100172), (100176, 100177), (100179, 100182), (100184, 100185), (114855, 114856), (114858, 114861), (114863, 114864), (114868, 114880), (114882, 114884), (114886, 215009), (215011, 215013), (215015, 215027), (215031, 215032), (215034, 215037), (215039, 215040)]
private noncomputable def V_r0 : PLift (RootS F_r0 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1)] I_r0 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w0 : PLift ((goW PATS 4 F_r0 (pp F_r0) (ps F_r0) 39 41 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r1 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 1)]
private noncomputable def I_r1 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4322594), (4322596, 4322598), (4322600, 4322612), (4322616, 4322617), (4322619, 4322622), (4322624, 4322625), (4709055, 4709056), (4709058, 4709061), (4709063, 4709064), (4709068, 4709080), (4709082, 4709084), (4709086, 9031649), (9031651, 9031653), (9031655, 9031667), (9031671, 9031672), (9031674, 9031677), (9031679, 9031680)]
private noncomputable def V_r1 : PLift (RootS F_r1 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 1)] I_r1 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w1 : PLift ((goW PATS 3 F_r1 (pp F_r1) (ps F_r1) 43 0 I_r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r1 43 0 3 :=
  (runS hP V_r1.down c_w1.down (by decide) (by decide))

private noncomputable def F_r2 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 2)]
private noncomputable def I_r2 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 177442634), (177442636, 177442638), (177442640, 177442652), (177442656, 177442657), (177442659, 177442662), (177442664, 177442665), (193071255, 193071256), (193071258, 193071261), (193071263, 193071264), (193071268, 193071280), (193071282, 193071284), (193071286, 370513889), (370513891, 370513893), (370513895, 370513907), (370513911, 370513912), (370513914, 370513917), (370513919, 370513920)]
private noncomputable def V_r2 : PLift (RootS F_r2 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 2)] I_r2 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w2 : PLift ((goW PATS 3 F_r2 (pp F_r2) (ps F_r2) 43 0 I_r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r2 43 0 3 :=
  (runS hP V_r2.down c_w2.down (by decide) (by decide))

private noncomputable def F_r3 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 3)]
private noncomputable def I_r3 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 7275364274), (7275364276, 7275364278), (7275364280, 7275364292), (7275364296, 7275364297), (7275364299, 7275364302), (7275364304, 7275364305), (7915921455, 7915921456), (7915921458, 7915921461), (7915921463, 7915921464), (7915921468, 7915921480), (7915921482, 7915921484), (7915921486, 15191285729), (15191285731, 15191285733), (15191285735, 15191285747), (15191285751, 15191285752), (15191285754, 15191285757), (15191285759, 15191285760)]
private noncomputable def V_r3 : PLift (RootS F_r3 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 3)] I_r3 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w3 : PLift ((goW PATS 3 F_r3 (pp F_r3) (ps F_r3) 43 0 I_r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r3 43 0 3 :=
  (runS hP V_r3.down c_w3.down (by decide) (by decide))

private noncomputable def F_r4 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 4)]
private noncomputable def I_r4 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 298290151514), (298290151516, 298290151518), (298290151520, 298290151532), (298290151536, 298290151537), (298290151539, 298290151542), (298290151544, 298290151545), (324552779655, 324552779656), (324552779658, 324552779661), (324552779663, 324552779664), (324552779668, 324552779680), (324552779682, 324552779684), (324552779686, 622842931169), (622842931171, 622842931173), (622842931175, 622842931187), (622842931191, 622842931192), (622842931194, 622842931197), (622842931199, 622842931200)]
private noncomputable def V_r4 : PLift (RootS F_r4 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 4)] I_r4 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w4 : PLift ((goW PATS 3 F_r4 (pp F_r4) (ps F_r4) 43 0 I_r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r4 43 0 3 :=
  (runS hP V_r4.down c_w4.down (by decide) (by decide))

private noncomputable def F_r5 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 5)]
private noncomputable def I_r5 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 12229896428354), (12229896428356, 12229896428358), (12229896428360, 12229896428372), (12229896428376, 12229896428377), (12229896428379, 12229896428382), (12229896428384, 12229896428385), (13306663965855, 13306663965856), (13306663965858, 13306663965861), (13306663965863, 13306663965864), (13306663965868, 13306663965880), (13306663965882, 13306663965884), (13306663965886, 25536560394209), (25536560394211, 25536560394213), (25536560394215, 25536560394227), (25536560394231, 25536560394232), (25536560394234, 25536560394237), (25536560394239, 25536560394240)]
private noncomputable def V_r5 : PLift (RootS F_r5 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 5)] I_r5 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w5 : PLift ((goW PATS 3 F_r5 (pp F_r5) (ps F_r5) 43 0 I_r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r5 43 0 3 :=
  (runS hP V_r5.down c_w5.down (by decide) (by decide))

private noncomputable def F_r6 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 6)]
private noncomputable def I_r6 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 501425753778794), (501425753778796, 501425753778798), (501425753778800, 501425753778812), (501425753778816, 501425753778817), (501425753778819, 501425753778822), (501425753778824, 501425753778825), (545573222600055, 545573222600056), (545573222600058, 545573222600061), (545573222600063, 545573222600064), (545573222600068, 545573222600080), (545573222600082, 545573222600084), (545573222600086, 1046998976378849), (1046998976378851, 1046998976378853), (1046998976378855, 1046998976378867), (1046998976378871, 1046998976378872), (1046998976378874, 1046998976378877), (1046998976378879, 1046998976378880)]
private noncomputable def V_r6 : PLift (RootS F_r6 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (41, 6)] I_r6 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w6 : PLift ((goW PATS 3 F_r6 (pp F_r6) (ps F_r6) 43 0 I_r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r6 43 0 3 :=
  (runS hP V_r6.down c_w6.down (by decide) (by decide))

private noncomputable def F_r7 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 1)]
private noncomputable def I_r7 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4522964), (4522966, 4522968), (4522970, 4522982), (4522986, 4522987), (4522989, 4522992), (4522994, 4522995), (4938765, 4938766), (4938768, 4938771), (4938773, 4938774), (4938778, 4938790), (4938792, 4938794), (4938796, 9461729), (9461731, 9461733), (9461735, 9461747), (9461751, 9461752), (9461754, 9461757), (9461759, 9461760)]
private noncomputable def V_r7 : PLift (RootS F_r7 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 1)] I_r7 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w7 : PLift ((goW PATS 3 F_r7 (pp F_r7) (ps F_r7) 45 0 I_r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r7 45 0 3 :=
  (runS hP V_r7.down c_w7.down (by decide) (by decide))

private noncomputable def F_r8 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 2)]
private noncomputable def I_r8 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 194703794), (194703796, 194703798), (194703800, 194703812), (194703816, 194703817), (194703819, 194703822), (194703824, 194703825), (212366895, 212366896), (212366898, 212366901), (212366903, 212366904), (212366908, 212366920), (212366922, 212366924), (212366926, 407070689), (407070691, 407070693), (407070695, 407070707), (407070711, 407070712), (407070714, 407070717), (407070719, 407070720)]
private noncomputable def V_r8 : PLift (RootS F_r8 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 2)] I_r8 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w8 : PLift ((goW PATS 3 F_r8 (pp F_r8) (ps F_r8) 45 0 I_r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r8 45 0 3 :=
  (runS hP V_r8.down c_w8.down (by decide) (by decide))

private noncomputable def F_r9 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 3)]
private noncomputable def I_r9 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 8372479484), (8372479486, 8372479488), (8372479490, 8372479502), (8372479506, 8372479507), (8372479509, 8372479512), (8372479514, 8372479515), (9131776485, 9131776486), (9131776488, 9131776491), (9131776493, 9131776494), (9131776498, 9131776510), (9131776512, 9131776514), (9131776516, 17504255969), (17504255971, 17504255973), (17504255975, 17504255987), (17504255991, 17504255992), (17504255994, 17504255997), (17504255999, 17504256000)]
private noncomputable def V_r9 : PLift (RootS F_r9 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 3)] I_r9 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w9 : PLift ((goW PATS 3 F_r9 (pp F_r9) (ps F_r9) 45 0 I_r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r9 45 0 3 :=
  (runS hP V_r9.down c_w9.down (by decide) (by decide))

private noncomputable def F_r10 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 4)]
private noncomputable def I_r10 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 360016834154), (360016834156, 360016834158), (360016834160, 360016834172), (360016834176, 360016834177), (360016834179, 360016834182), (360016834184, 360016834185), (392666388855, 392666388856), (392666388858, 392666388861), (392666388863, 392666388864), (392666388868, 392666388880), (392666388882, 392666388884), (392666388886, 752683223009), (752683223011, 752683223013), (752683223015, 752683223027), (752683223031, 752683223032), (752683223034, 752683223037), (752683223039, 752683223040)]
private noncomputable def V_r10 : PLift (RootS F_r10 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 4)] I_r10 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w10 : PLift ((goW PATS 3 F_r10 (pp F_r10) (ps F_r10) 45 0 I_r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r10 45 0 3 :=
  (runS hP V_r10.down c_w10.down (by decide) (by decide))

private noncomputable def F_r11 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 5)]
private noncomputable def I_r11 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 15480724084964), (15480724084966, 15480724084968), (15480724084970, 15480724084982), (15480724084986, 15480724084987), (15480724084989, 15480724084992), (15480724084994, 15480724084995), (16884654720765, 16884654720766), (16884654720768, 16884654720771), (16884654720773, 16884654720774), (16884654720778, 16884654720790), (16884654720792, 16884654720794), (16884654720796, 32365378805729), (32365378805731, 32365378805733), (32365378805735, 32365378805747), (32365378805751, 32365378805752), (32365378805754, 32365378805757), (32365378805759, 32365378805760)]
private noncomputable def V_r11 : PLift (RootS F_r11 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 5)] I_r11 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w11 : PLift ((goW PATS 3 F_r11 (pp F_r11) (ps F_r11) 45 0 I_r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r11 45 0 3 :=
  (runS hP V_r11.down c_w11.down (by decide) (by decide))

private noncomputable def F_r12 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 6)]
private noncomputable def I_r12 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 665671135869794), (665671135869796, 665671135869798), (665671135869800, 665671135869812), (665671135869816, 665671135869817), (665671135869819, 665671135869822), (665671135869824, 665671135869825), (726040152992895, 726040152992896), (726040152992898, 726040152992901), (726040152992903, 726040152992904), (726040152992908, 726040152992920), (726040152992922, 726040152992924), (726040152992926, 1391711288862689), (1391711288862691, 1391711288862693), (1391711288862695, 1391711288862707), (1391711288862711, 1391711288862712), (1391711288862714, 1391711288862717), (1391711288862719, 1391711288862720)]
private noncomputable def V_r12 : PLift (RootS F_r12 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (43, 6)] I_r12 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w12 : PLift ((goW PATS 3 F_r12 (pp F_r12) (ps F_r12) 45 0 I_r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r12 45 0 3 :=
  (runS hP V_r12.down c_w12.down (by decide) (by decide))

private noncomputable def c_w13 : PLift ((goW PATS 4 F_r0 (pp F_r0) (ps F_r0) 45 0 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r0 39 0 4 :=
  (ext_split (ext_split (runS hP V_r0.down c_w0.down (by decide) (by decide)) (ext_peel (fs := F_r0) (p := 41) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r0) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n0 hP, n1 hP, n2 hP, n3 hP, n4 hP, n5 hP]) (by decide))) (ext_split (ext_peel (fs := F_r0) (p := 43) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r0) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n6 hP, n7 hP, n8 hP, n9 hP, n10 hP, n11 hP]) (by decide)) (runS hP V_r0.down c_w13.down (by decide) (by decide))))

private noncomputable def F_r13 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2)]
private noncomputable def I_r13 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3112424), (3112426, 3112428), (3112430, 3112442), (3112446, 3112447), (3112449, 3112452), (3112454, 3112455), (3560505, 3560506), (3560508, 3560511), (3560513, 3560514), (3560518, 3560530), (3560532, 3560534), (3560536, 6672929), (6672931, 6672933), (6672935, 6672947), (6672951, 6672952), (6672954, 6672957), (6672959, 6672960)]
private noncomputable def V_r13 : PLift (RootS F_r13 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2)] I_r13 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w14 : PLift ((goW PATS 4 F_r13 (pp F_r13) (ps F_r13) 39 41 I_r13 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r14 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 1)]
private noncomputable def I_r14 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 134283584), (134283586, 134283588), (134283590, 134283602), (134283606, 134283607), (134283609, 134283612), (134283614, 134283615), (145980705, 145980706), (145980708, 145980711), (145980713, 145980714), (145980718, 145980730), (145980732, 145980734), (145980736, 280264289), (280264291, 280264293), (280264295, 280264307), (280264311, 280264312), (280264314, 280264317), (280264319, 280264320)]
private noncomputable def V_r14 : PLift (RootS F_r14 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 1)] I_r14 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w15 : PLift ((goW PATS 3 F_r14 (pp F_r14) (ps F_r14) 43 0 I_r14 [[1387, 1115, 178, 296, 2, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r14 43 0 3 :=
  (runS hP V_r14.down c_w15.down (by decide) (by decide))

private noncomputable def F_r15 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 2)]
private noncomputable def I_r15 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 5512301144), (5512301146, 5512301148), (5512301150, 5512301162), (5512301166, 5512301167), (5512301169, 5512301172), (5512301174, 5512301175), (5985208905, 5985208906), (5985208908, 5985208911), (5985208913, 5985208914), (5985208918, 5985208930), (5985208932, 5985208934), (5985208936, 11497510049), (11497510051, 11497510053), (11497510055, 11497510067), (11497510071, 11497510072), (11497510074, 11497510077), (11497510079, 11497510080)]
private noncomputable def V_r15 : PLift (RootS F_r15 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 2)] I_r15 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w16 : PLift ((goW PATS 3 F_r15 (pp F_r15) (ps F_r15) 43 0 I_r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r15 43 0 3 :=
  (runS hP V_r15.down c_w16.down (by decide) (by decide))

private noncomputable def F_r16 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 3)]
private noncomputable def I_r16 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 226011021104), (226011021106, 226011021108), (226011021110, 226011021122), (226011021126, 226011021127), (226011021129, 226011021132), (226011021134, 226011021135), (245393565105, 245393565106), (245393565108, 245393565111), (245393565113, 245393565114), (245393565118, 245393565130), (245393565132, 245393565134), (245393565136, 471404586209), (471404586211, 471404586213), (471404586215, 471404586227), (471404586231, 471404586232), (471404586234, 471404586237), (471404586239, 471404586240)]
private noncomputable def V_r16 : PLift (RootS F_r16 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 3)] I_r16 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w17 : PLift ((goW PATS 3 F_r16 (pp F_r16) (ps F_r16) 43 0 I_r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r16 43 0 3 :=
  (runS hP V_r16.down c_w17.down (by decide) (by decide))

private noncomputable def F_r17 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 4)]
private noncomputable def I_r17 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9266458539464), (9266458539466, 9266458539468), (9266458539470, 9266458539482), (9266458539486, 9266458539487), (9266458539489, 9266458539492), (9266458539494, 9266458539495), (10061136169305, 10061136169306), (10061136169308, 10061136169311), (10061136169313, 10061136169314), (10061136169318, 10061136169330), (10061136169332, 10061136169334), (10061136169336, 19327594708769), (19327594708771, 19327594708773), (19327594708775, 19327594708787), (19327594708791, 19327594708792), (19327594708794, 19327594708797), (19327594708799, 19327594708800)]
private noncomputable def V_r17 : PLift (RootS F_r17 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 4)] I_r17 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w18 : PLift ((goW PATS 3 F_r17 (pp F_r17) (ps F_r17) 43 0 I_r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r17 43 0 3 :=
  (runS hP V_r17.down c_w18.down (by decide) (by decide))

private noncomputable def F_r18 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 5)]
private noncomputable def I_r18 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 379924806792224), (379924806792226, 379924806792228), (379924806792230, 379924806792242), (379924806792246, 379924806792247), (379924806792249, 379924806792252), (379924806792254, 379924806792255), (412506582941505, 412506582941506), (412506582941508, 412506582941511), (412506582941513, 412506582941514), (412506582941518, 412506582941530), (412506582941532, 412506582941534), (412506582941536, 792431389733729), (792431389733731, 792431389733733), (792431389733735, 792431389733747), (792431389733751, 792431389733752), (792431389733754, 792431389733757), (792431389733759, 792431389733760)]
private noncomputable def V_r18 : PLift (RootS F_r18 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (41, 5)] I_r18 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w19 : PLift ((goW PATS 3 F_r18 (pp F_r18) (ps F_r18) 43 0 I_r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r18 43 0 3 :=
  (runS hP V_r18.down c_w19.down (by decide) (by decide))

private noncomputable def F_r19 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 1)]
private noncomputable def I_r19 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 140508494), (140508496, 140508498), (140508500, 140508512), (140508516, 140508517), (140508519, 140508522), (140508524, 140508525), (153101715, 153101716), (153101718, 153101721), (153101723, 153101724), (153101728, 153101740), (153101742, 153101744), (153101746, 293610209), (293610211, 293610213), (293610215, 293610227), (293610231, 293610232), (293610234, 293610237), (293610239, 293610240)]
private noncomputable def V_r19 : PLift (RootS F_r19 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 1)] I_r19 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w20 : PLift ((goW PATS 3 F_r19 (pp F_r19) (ps F_r19) 45 0 I_r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r19 45 0 3 :=
  (runS hP V_r19.down c_w20.down (by decide) (by decide))

private noncomputable def F_r20 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 2)]
private noncomputable def I_r20 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6048539504), (6048539506, 6048539508), (6048539510, 6048539522), (6048539526, 6048539527), (6048539529, 6048539532), (6048539534, 6048539535), (6583373745, 6583373746), (6583373748, 6583373751), (6583373753, 6583373754), (6583373758, 6583373770), (6583373772, 6583373774), (6583373776, 12631913249), (12631913251, 12631913253), (12631913255, 12631913267), (12631913271, 12631913272), (12631913274, 12631913277), (12631913279, 12631913280)]
private noncomputable def V_r20 : PLift (RootS F_r20 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 2)] I_r20 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w21 : PLift ((goW PATS 3 F_r20 (pp F_r20) (ps F_r20) 45 0 I_r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r20 45 0 3 :=
  (runS hP V_r20.down c_w21.down (by decide) (by decide))

private noncomputable def F_r21 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 3)]
private noncomputable def I_r21 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 260093872934), (260093872936, 260093872938), (260093872940, 260093872952), (260093872956, 260093872957), (260093872959, 260093872962), (260093872964, 260093872965), (283085071035, 283085071036), (283085071038, 283085071041), (283085071043, 283085071044), (283085071048, 283085071060), (283085071062, 283085071064), (283085071066, 543178943969), (543178943971, 543178943973), (543178943975, 543178943987), (543178943991, 543178943992), (543178943994, 543178943997), (543178943999, 543178944000)]
private noncomputable def V_r21 : PLift (RootS F_r21 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 3)] I_r21 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w22 : PLift ((goW PATS 3 F_r21 (pp F_r21) (ps F_r21) 45 0 I_r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r21 45 0 3 :=
  (runS hP V_r21.down c_w22.down (by decide) (by decide))

private noncomputable def F_r22 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 4)]
private noncomputable def I_r22 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 11184043210424), (11184043210426, 11184043210428), (11184043210430, 11184043210442), (11184043210446, 11184043210447), (11184043210449, 11184043210452), (11184043210454, 11184043210455), (12172658054505, 12172658054506), (12172658054508, 12172658054511), (12172658054513, 12172658054514), (12172658054518, 12172658054530), (12172658054532, 12172658054534), (12172658054536, 23356701264929), (23356701264931, 23356701264933), (23356701264935, 23356701264947), (23356701264951, 23356701264952), (23356701264954, 23356701264957), (23356701264959, 23356701264960)]
private noncomputable def V_r22 : PLift (RootS F_r22 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 4)] I_r22 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w23 : PLift ((goW PATS 3 F_r22 (pp F_r22) (ps F_r22) 45 0 I_r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r22 45 0 3 :=
  (runS hP V_r22.down c_w23.down (by decide) (by decide))

private noncomputable def F_r23 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 5)]
private noncomputable def I_r23 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 480913864722494), (480913864722496, 480913864722498), (480913864722500, 480913864722512), (480913864722516, 480913864722517), (480913864722519, 480913864722522), (480913864722524, 480913864722525), (523424296343715, 523424296343716), (523424296343718, 523424296343721), (523424296343723, 523424296343724), (523424296343728, 523424296343740), (523424296343742, 523424296343744), (523424296343746, 1004338161066209), (1004338161066211, 1004338161066213), (1004338161066215, 1004338161066227), (1004338161066231, 1004338161066232), (1004338161066234, 1004338161066237), (1004338161066239, 1004338161066240)]
private noncomputable def V_r23 : PLift (RootS F_r23 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2), (43, 5)] I_r23 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w24 : PLift ((goW PATS 3 F_r23 (pp F_r23) (ps F_r23) 45 0 I_r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r23 45 0 3 :=
  (runS hP V_r23.down c_w24.down (by decide) (by decide))

private noncomputable def c_w25 : PLift ((goW PATS 4 F_r13 (pp F_r13) (ps F_r13) 45 0 I_r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r13 39 0 4 :=
  (ext_split (ext_split (runS hP V_r13.down c_w14.down (by decide) (by decide)) (ext_peel (fs := F_r13) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r13) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13 hP, n14 hP, n15 hP, n16 hP, n17 hP]) (by decide))) (ext_split (ext_peel (fs := F_r13) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r13) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18 hP, n19 hP, n20 hP, n21 hP, n22 hP]) (by decide)) (runS hP V_r13.down c_w25.down (by decide) (by decide))))

private noncomputable def F_r24 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3)]
private noncomputable def I_r24 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 96492794), (96492796, 96492798), (96492800, 96492812), (96492816, 96492817), (96492819, 96492822), (96492824, 96492825), (110375655, 110375656), (110375658, 110375661), (110375663, 110375664), (110375668, 110375680), (110375682, 110375684), (110375686, 206868449), (206868451, 206868453), (206868455, 206868467), (206868471, 206868472), (206868474, 206868477), (206868479, 206868480)]
private noncomputable def V_r24 : PLift (RootS F_r24 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3)] I_r24 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w26 : PLift ((goW PATS 4 F_r24 (pp F_r24) (ps F_r24) 39 41 I_r24 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r25 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 1)]
private noncomputable def I_r25 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4163074274), (4163074276, 4163074278), (4163074280, 4163074292), (4163074296, 4163074297), (4163074299, 4163074302), (4163074304, 4163074305), (4525401855, 4525401856), (4525401858, 4525401861), (4525401863, 4525401864), (4525401868, 4525401880), (4525401882, 4525401884), (4525401886, 8688476129), (8688476131, 8688476133), (8688476135, 8688476147), (8688476151, 8688476152), (8688476154, 8688476157), (8688476159, 8688476160)]
private noncomputable def V_r25 : PLift (RootS F_r25 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 1)] I_r25 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w27 : PLift ((goW PATS 3 F_r25 (pp F_r25) (ps F_r25) 43 0 I_r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r25 43 0 3 :=
  (runS hP V_r25.down c_w27.down (by decide) (by decide))

private noncomputable def F_r26 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 2)]
private noncomputable def I_r26 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 170892914954), (170892914956, 170892914958), (170892914960, 170892914972), (170892914976, 170892914977), (170892914979, 170892914982), (170892914984, 170892914985), (185541476055, 185541476056), (185541476058, 185541476061), (185541476063, 185541476064), (185541476068, 185541476080), (185541476082, 185541476084), (185541476086, 356434391009), (356434391011, 356434391013), (356434391015, 356434391027), (356434391031, 356434391032), (356434391034, 356434391037), (356434391039, 356434391040)]
private noncomputable def V_r26 : PLift (RootS F_r26 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 2)] I_r26 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w28 : PLift ((goW PATS 3 F_r26 (pp F_r26) (ps F_r26) 43 0 I_r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r26 43 0 3 :=
  (runS hP V_r26.down c_w28.down (by decide) (by decide))

private noncomputable def F_r27 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 3)]
private noncomputable def I_r27 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 7006816382834), (7006816382836, 7006816382838), (7006816382840, 7006816382852), (7006816382856, 7006816382857), (7006816382859, 7006816382862), (7006816382864, 7006816382865), (7607200518255, 7607200518256), (7607200518258, 7607200518261), (7607200518263, 7607200518264), (7607200518268, 7607200518280), (7607200518282, 7607200518284), (7607200518286, 14614016901089), (14614016901091, 14614016901093), (14614016901095, 14614016901107), (14614016901111, 14614016901112), (14614016901114, 14614016901117), (14614016901119, 14614016901120)]
private noncomputable def V_r27 : PLift (RootS F_r27 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 3)] I_r27 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w29 : PLift ((goW PATS 3 F_r27 (pp F_r27) (ps F_r27) 43 0 I_r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r27 43 0 3 :=
  (runS hP V_r27.down c_w29.down (by decide) (by decide))

private noncomputable def F_r28 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 4)]
private noncomputable def I_r28 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 287279678565914), (287279678565916, 287279678565918), (287279678565920, 287279678565932), (287279678565936, 287279678565937), (287279678565939, 287279678565942), (287279678565944, 287279678565945), (311895221248455, 311895221248456), (311895221248458, 311895221248461), (311895221248463, 311895221248464), (311895221248468, 311895221248480), (311895221248482, 311895221248484), (311895221248486, 599174899814369), (599174899814371, 599174899814373), (599174899814375, 599174899814387), (599174899814391, 599174899814392), (599174899814394, 599174899814397), (599174899814399, 599174899814400)]
private noncomputable def V_r28 : PLift (RootS F_r28 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3), (41, 4)] I_r28 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w30 : PLift ((goW PATS 3 F_r28 (pp F_r28) (ps F_r28) 43 0 I_r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r28 43 0 3 :=
  (runS hP V_r28.down c_w30.down (by decide) (by decide))

private noncomputable def c_w31 : PLift ((goW PATS 4 F_r24 (pp F_r24) (ps F_r24) 43 0 I_r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r24 39 0 4 :=
  (ext_split (runS hP V_r24.down c_w26.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r24) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r24) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n24 hP, n25 hP, n26 hP, n27 hP]) (by decide)) (runS hP V_r24.down c_w31.down (by decide) (by decide))))

private noncomputable def F_r29 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 4)]
private noncomputable def I_r29 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2991284264), (2991284266, 2991284268), (2991284270, 2991284282), (2991284286, 2991284287), (2991284289, 2991284292), (2991284294, 2991284295), (3421645305, 3421645306), (3421645308, 3421645311), (3421645313, 3421645314), (3421645318, 3421645330), (3421645332, 3421645334), (3421645336, 6412929569), (6412929571, 6412929573), (6412929575, 6412929587), (6412929591, 6412929592), (6412929594, 6412929597), (6412929599, 6412929600)]
private noncomputable def V_r29 : PLift (RootS F_r29 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 4)] I_r29 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w32 : PLift ((goW PATS 4 F_r29 (pp F_r29) (ps F_r29) 39 43 I_r29 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w33 : PLift ((goW PATS 4 F_r29 (pp F_r29) (ps F_r29) 43 0 I_r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r29 39 0 4 :=
  (ext_split (runS hP V_r29.down c_w32.down (by decide) (by decide)) (runS hP V_r29.down c_w33.down (by decide) (by decide)))

private noncomputable def F_r30 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 5)]
private noncomputable def I_r30 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 92729819834), (92729819836, 92729819838), (92729819840, 92729819852), (92729819856, 92729819857), (92729819859, 92729819862), (92729819864, 92729819865), (106071004455, 106071004456), (106071004458, 106071004461), (106071004463, 106071004464), (106071004468, 106071004480), (106071004482, 106071004484), (106071004486, 198800824289), (198800824291, 198800824293), (198800824295, 198800824307), (198800824311, 198800824312), (198800824314, 198800824317), (198800824319, 198800824320)]
private noncomputable def V_r30 : PLift (RootS F_r30 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 5)] I_r30 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w34 : PLift ((goW PATS 4 F_r30 (pp F_r30) (ps F_r30) 39 0 I_r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r30 39 0 4 :=
  (runS hP V_r30.down c_w34.down (by decide) (by decide))

private noncomputable def F_r31 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 6)]
private noncomputable def I_r31 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2874624422504), (2874624422506, 2874624422508), (2874624422510, 2874624422522), (2874624422526, 2874624422527), (2874624422529, 2874624422532), (2874624422534, 2874624422535), (3288201138105, 3288201138106), (3288201138108, 3288201138111), (3288201138113, 3288201138114), (3288201138118, 3288201138130), (3288201138132, 3288201138134), (3288201138136, 6162825560609), (6162825560611, 6162825560613), (6162825560615, 6162825560627), (6162825560631, 6162825560632), (6162825560634, 6162825560637), (6162825560639, 6162825560640)]
private noncomputable def V_r31 : PLift (RootS F_r31 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 6)] I_r31 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w35 : PLift ((goW PATS 4 F_r31 (pp F_r31) (ps F_r31) 39 0 I_r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r31 39 0 4 :=
  (runS hP V_r31.down c_w35.down (by decide) (by decide))

private noncomputable def F_r32 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 7)]
private noncomputable def I_r32 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 89113357105274), (89113357105276, 89113357105278), (89113357105280, 89113357105292), (89113357105296, 89113357105297), (89113357105299, 89113357105302), (89113357105304, 89113357105305), (101934235281255, 101934235281256), (101934235281258, 101934235281261), (101934235281263, 101934235281264), (101934235281268, 101934235281280), (101934235281282, 101934235281284), (101934235281286, 191047592386529), (191047592386531, 191047592386533), (191047592386535, 191047592386547), (191047592386551, 191047592386552), (191047592386554, 191047592386557), (191047592386559, 191047592386560)]
private noncomputable def V_r32 : PLift (RootS F_r32 [(3, 1), (5, 1), (13, 1), (19, 1), (31, 7)] I_r32 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w36 : PLift ((goW PATS 4 F_r32 (pp F_r32) (ps F_r32) 39 0 I_r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r32 39 0 4 :=
  (runS hP V_r32.down c_w36.down (by decide) (by decide))

private noncomputable def F_r33 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1)]
private noncomputable def I_r33 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1914236), (1914238, 1914240), (1914242, 1914254), (1914258, 1914259), (1914261, 1914264), (1914266, 1914267), (2182245, 2182246), (2182248, 2182251), (2182253, 2182254), (2182258, 2182270), (2182272, 2182274), (2182276, 4096481), (4096483, 4096485), (4096487, 4096499), (4096503, 4096504), (4096506, 4096509), (4096511, 4096512)]
private noncomputable def V_r33 : PLift (RootS F_r33 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1)] I_r33 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w37 : PLift ((goW PATS 4 F_r33 (pp F_r33) (ps F_r33) 39 41 I_r33 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r34 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 1)]
private noncomputable def I_r34 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 82581428), (82581430, 82581432), (82581434, 82581446), (82581450, 82581451), (82581453, 82581456), (82581458, 82581459), (89472045, 89472046), (89472048, 89472051), (89472053, 89472054), (89472058, 89472070), (89472072, 89472074), (89472076, 172053473), (172053475, 172053477), (172053479, 172053491), (172053495, 172053496), (172053498, 172053501), (172053503, 172053504)]
private noncomputable def V_r34 : PLift (RootS F_r34 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 1)] I_r34 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w38 : PLift ((goW PATS 3 F_r34 (pp F_r34) (ps F_r34) 43 0 I_r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r34 43 0 3 :=
  (runS hP V_r34.down c_w38.down (by decide) (by decide))

private noncomputable def F_r35 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 2)]
private noncomputable def I_r35 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3389936300), (3389936302, 3389936304), (3389936306, 3389936318), (3389936322, 3389936323), (3389936325, 3389936328), (3389936330, 3389936331), (3668353845, 3668353846), (3668353848, 3668353851), (3668353853, 3668353854), (3668353858, 3668353870), (3668353872, 3668353874), (3668353876, 7058290145), (7058290147, 7058290149), (7058290151, 7058290163), (7058290167, 7058290168), (7058290170, 7058290173), (7058290175, 7058290176)]
private noncomputable def V_r35 : PLift (RootS F_r35 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 2)] I_r35 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w39 : PLift ((goW PATS 3 F_r35 (pp F_r35) (ps F_r35) 43 0 I_r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r35 43 0 3 :=
  (runS hP V_r35.down c_w39.down (by decide) (by decide))

private noncomputable def F_r36 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 3)]
private noncomputable def I_r36 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 138991486052), (138991486054, 138991486056), (138991486058, 138991486070), (138991486074, 138991486075), (138991486077, 138991486080), (138991486082, 138991486083), (150402507645, 150402507646), (150402507648, 150402507651), (150402507653, 150402507654), (150402507658, 150402507670), (150402507672, 150402507674), (150402507676, 289393993697), (289393993699, 289393993701), (289393993703, 289393993715), (289393993719, 289393993720), (289393993722, 289393993725), (289393993727, 289393993728)]
private noncomputable def V_r36 : PLift (RootS F_r36 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 3)] I_r36 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w40 : PLift ((goW PATS 3 F_r36 (pp F_r36) (ps F_r36) 43 0 I_r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r36 43 0 3 :=
  (runS hP V_r36.down c_w40.down (by decide) (by decide))

private noncomputable def F_r37 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 4)]
private noncomputable def I_r37 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 5698655025884), (5698655025886, 5698655025888), (5698655025890, 5698655025902), (5698655025906, 5698655025907), (5698655025909, 5698655025912), (5698655025914, 5698655025915), (6166502813445, 6166502813446), (6166502813448, 6166502813451), (6166502813453, 6166502813454), (6166502813458, 6166502813470), (6166502813472, 6166502813474), (6166502813476, 11865157839329), (11865157839331, 11865157839333), (11865157839335, 11865157839347), (11865157839351, 11865157839352), (11865157839354, 11865157839357), (11865157839359, 11865157839360)]
private noncomputable def V_r37 : PLift (RootS F_r37 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 4)] I_r37 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w41 : PLift ((goW PATS 3 F_r37 (pp F_r37) (ps F_r37) 43 0 I_r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r37 43 0 3 :=
  (runS hP V_r37.down c_w41.down (by decide) (by decide))

private noncomputable def F_r38 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 5)]
private noncomputable def I_r38 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 233644860158996), (233644860158998, 233644860159000), (233644860159002, 233644860159014), (233644860159018, 233644860159019), (233644860159021, 233644860159024), (233644860159026, 233644860159027), (252826615351245, 252826615351246), (252826615351248, 252826615351251), (252826615351253, 252826615351254), (252826615351258, 252826615351270), (252826615351272, 252826615351274), (252826615351276, 486471475510241), (486471475510243, 486471475510245), (486471475510247, 486471475510259), (486471475510263, 486471475510264), (486471475510266, 486471475510269), (486471475510271, 486471475510272)]
private noncomputable def V_r38 : PLift (RootS F_r38 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 5)] I_r38 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w42 : PLift ((goW PATS 3 F_r38 (pp F_r38) (ps F_r38) 43 0 I_r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r38 43 0 3 :=
  (runS hP V_r38.down c_w42.down (by decide) (by decide))

private noncomputable def F_r39 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 6)]
private noncomputable def I_r39 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9579439270616588), (9579439270616590, 9579439270616592), (9579439270616594, 9579439270616606), (9579439270616610, 9579439270616611), (9579439270616613, 9579439270616616), (9579439270616618, 9579439270616619), (10365891229401045, 10365891229401046), (10365891229401048, 10365891229401051), (10365891229401053, 10365891229401054), (10365891229401058, 10365891229401070), (10365891229401072, 10365891229401074), (10365891229401076, 19945330500017633), (19945330500017635, 19945330500017637), (19945330500017639, 19945330500017651), (19945330500017655, 19945330500017656), (19945330500017658, 19945330500017661), (19945330500017663, 19945330500017664)]
private noncomputable def V_r39 : PLift (RootS F_r39 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (41, 6)] I_r39 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w43 : PLift ((goW PATS 3 F_r39 (pp F_r39) (ps F_r39) 43 0 I_r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r39 43 0 3 :=
  (runS hP V_r39.down c_w43.down (by decide) (by decide))

private noncomputable def F_r40 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 1)]
private noncomputable def I_r40 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 86409962), (86409964, 86409966), (86409968, 86409980), (86409984, 86409985), (86409987, 86409990), (86409992, 86409993), (93836535, 93836536), (93836538, 93836541), (93836543, 93836544), (93836548, 93836560), (93836562, 93836564), (93836566, 180246497), (180246499, 180246501), (180246503, 180246515), (180246519, 180246520), (180246522, 180246525), (180246527, 180246528)]
private noncomputable def V_r40 : PLift (RootS F_r40 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 1)] I_r40 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w44 : PLift ((goW PATS 3 F_r40 (pp F_r40) (ps F_r40) 45 0 I_r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r40 45 0 3 :=
  (runS hP V_r40.down c_w44.down (by decide) (by decide))

private noncomputable def F_r41 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 2)]
private noncomputable def I_r41 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3719726180), (3719726182, 3719726184), (3719726186, 3719726198), (3719726202, 3719726203), (3719726205, 3719726208), (3719726210, 3719726211), (4034971005, 4034971006), (4034971008, 4034971011), (4034971013, 4034971014), (4034971018, 4034971030), (4034971032, 4034971034), (4034971036, 7754697185), (7754697187, 7754697189), (7754697191, 7754697203), (7754697207, 7754697208), (7754697210, 7754697213), (7754697215, 7754697216)]
private noncomputable def V_r41 : PLift (RootS F_r41 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 2)] I_r41 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w45 : PLift ((goW PATS 3 F_r41 (pp F_r41) (ps F_r41) 45 0 I_r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r41 45 0 3 :=
  (runS hP V_r41.down c_w45.down (by decide) (by decide))

private noncomputable def F_r42 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 3)]
private noncomputable def I_r42 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 159952323554), (159952323556, 159952323558), (159952323560, 159952323572), (159952323576, 159952323577), (159952323579, 159952323582), (159952323584, 159952323585), (173503753215, 173503753216), (173503753218, 173503753221), (173503753223, 173503753224), (173503753228, 173503753240), (173503753242, 173503753244), (173503753246, 333456076769), (333456076771, 333456076773), (333456076775, 333456076787), (333456076791, 333456076792), (333456076794, 333456076797), (333456076799, 333456076800)]
private noncomputable def V_r42 : PLift (RootS F_r42 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 3)] I_r42 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w46 : PLift ((goW PATS 3 F_r42 (pp F_r42) (ps F_r42) 45 0 I_r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r42 45 0 3 :=
  (runS hP V_r42.down c_w46.down (by decide) (by decide))

private noncomputable def F_r43 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 4)]
private noncomputable def I_r43 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6877954010636), (6877954010638, 6877954010640), (6877954010642, 6877954010654), (6877954010658, 6877954010659), (6877954010661, 6877954010664), (6877954010666, 6877954010667), (7460661388245, 7460661388246), (7460661388248, 7460661388251), (7460661388253, 7460661388254), (7460661388258, 7460661388270), (7460661388272, 7460661388274), (7460661388276, 14338615398881), (14338615398883, 14338615398885), (14338615398887, 14338615398899), (14338615398903, 14338615398904), (14338615398906, 14338615398909), (14338615398911, 14338615398912)]
private noncomputable def V_r43 : PLift (RootS F_r43 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 4)] I_r43 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w47 : PLift ((goW PATS 3 F_r43 (pp F_r43) (ps F_r43) 45 0 I_r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r43 45 0 3 :=
  (runS hP V_r43.down c_w47.down (by decide) (by decide))

private noncomputable def F_r44 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 5)]
private noncomputable def I_r44 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 295752026555162), (295752026555164, 295752026555166), (295752026555168, 295752026555180), (295752026555184, 295752026555185), (295752026555187, 295752026555190), (295752026555192, 295752026555193), (320808439694535, 320808439694536), (320808439694538, 320808439694541), (320808439694543, 320808439694544), (320808439694548, 320808439694560), (320808439694562, 320808439694564), (320808439694566, 616560466249697), (616560466249699, 616560466249701), (616560466249703, 616560466249715), (616560466249719, 616560466249720), (616560466249722, 616560466249725), (616560466249727, 616560466249728)]
private noncomputable def V_r44 : PLift (RootS F_r44 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 1), (43, 5)] I_r44 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w48 : PLift ((goW PATS 3 F_r44 (pp F_r44) (ps F_r44) 45 0 I_r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r44 45 0 3 :=
  (runS hP V_r44.down c_w48.down (by decide) (by decide))

private noncomputable def c_w49 : PLift ((goW PATS 4 F_r33 (pp F_r33) (ps F_r33) 45 0 I_r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r33 39 0 4 :=
  (ext_split (ext_split (runS hP V_r33.down c_w37.down (by decide) (by decide)) (ext_peel (fs := F_r33) (p := 41) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r33) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n33 hP, n34 hP, n35 hP, n36 hP, n37 hP, n38 hP]) (by decide))) (ext_split (ext_peel (fs := F_r33) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r33) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n39 hP, n40 hP, n41 hP, n42 hP, n43 hP]) (by decide)) (runS hP V_r33.down c_w49.down (by decide) (by decide))))

private noncomputable def F_r45 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2)]
private noncomputable def I_r45 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 59470262), (59470264, 59470266), (59470268, 59470280), (59470284, 59470285), (59470287, 59470290), (59470292, 59470293), (67649595, 67649596), (67649598, 67649601), (67649603, 67649604), (67649608, 67649620), (67649622, 67649624), (67649626, 127119857), (127119859, 127119861), (127119863, 127119875), (127119879, 127119880), (127119882, 127119885), (127119887, 127119888)]
private noncomputable def V_r45 : PLift (RootS F_r45 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2)] I_r45 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w50 : PLift ((goW PATS 4 F_r45 (pp F_r45) (ps F_r45) 39 41 I_r45 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r46 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 1)]
private noncomputable def I_r46 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2565401870), (2565401872, 2565401874), (2565401876, 2565401888), (2565401892, 2565401893), (2565401895, 2565401898), (2565401900, 2565401901), (2773633395, 2773633396), (2773633398, 2773633401), (2773633403, 2773633404), (2773633408, 2773633420), (2773633422, 2773633424), (2773633426, 5339035265), (5339035267, 5339035269), (5339035271, 5339035283), (5339035287, 5339035288), (5339035290, 5339035293), (5339035295, 5339035296)]
private noncomputable def V_r46 : PLift (RootS F_r46 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 1)] I_r46 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w51 : PLift ((goW PATS 3 F_r46 (pp F_r46) (ps F_r46) 43 0 I_r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r46 43 0 3 :=
  (runS hP V_r46.down c_w51.down (by decide) (by decide))

private noncomputable def F_r47 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 2)]
private noncomputable def I_r47 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 105308597798), (105308597800, 105308597802), (105308597804, 105308597816), (105308597820, 105308597821), (105308597823, 105308597826), (105308597828, 105308597829), (113718969195, 113718969196), (113718969198, 113718969201), (113718969203, 113718969204), (113718969208, 113718969220), (113718969222, 113718969224), (113718969226, 219027566993), (219027566995, 219027566997), (219027566999, 219027567011), (219027567015, 219027567016), (219027567018, 219027567021), (219027567023, 219027567024)]
private noncomputable def V_r47 : PLift (RootS F_r47 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 2)] I_r47 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w52 : PLift ((goW PATS 3 F_r47 (pp F_r47) (ps F_r47) 43 0 I_r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r47 43 0 3 :=
  (runS hP V_r47.down c_w52.down (by decide) (by decide))

private noncomputable def F_r48 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 3)]
private noncomputable def I_r48 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4317779630846), (4317779630848, 4317779630850), (4317779630852, 4317779630864), (4317779630868, 4317779630869), (4317779630871, 4317779630874), (4317779630876, 4317779630877), (4662477736995, 4662477736996), (4662477736998, 4662477737001), (4662477737003, 4662477737004), (4662477737008, 4662477737020), (4662477737022, 4662477737024), (4662477737026, 8980257367841), (8980257367843, 8980257367845), (8980257367847, 8980257367859), (8980257367863, 8980257367864), (8980257367866, 8980257367869), (8980257367871, 8980257367872)]
private noncomputable def V_r48 : PLift (RootS F_r48 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 3)] I_r48 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w53 : PLift ((goW PATS 3 F_r48 (pp F_r48) (ps F_r48) 43 0 I_r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r48 43 0 3 :=
  (runS hP V_r48.down c_w53.down (by decide) (by decide))

private noncomputable def F_r49 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 4)]
private noncomputable def I_r49 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 177029091985814), (177029091985816, 177029091985818), (177029091985820, 177029091985832), (177029091985836, 177029091985837), (177029091985839, 177029091985842), (177029091985844, 177029091985845), (191161587216795, 191161587216796), (191161587216798, 191161587216801), (191161587216803, 191161587216804), (191161587216808, 191161587216820), (191161587216822, 191161587216824), (191161587216826, 368190679202609), (368190679202611, 368190679202613), (368190679202615, 368190679202627), (368190679202631, 368190679202632), (368190679202634, 368190679202637), (368190679202639, 368190679202640)]
private noncomputable def V_r49 : PLift (RootS F_r49 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 4)] I_r49 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w54 : PLift ((goW PATS 3 F_r49 (pp F_r49) (ps F_r49) 43 0 I_r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r49 43 0 3 :=
  (runS hP V_r49.down c_w54.down (by decide) (by decide))

private noncomputable def F_r50 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 5)]
private noncomputable def I_r50 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 7258192898539502), (7258192898539504, 7258192898539506), (7258192898539508, 7258192898539520), (7258192898539524, 7258192898539525), (7258192898539527, 7258192898539530), (7258192898539532, 7258192898539533), (7837625075888595, 7837625075888596), (7837625075888598, 7837625075888601), (7837625075888603, 7837625075888604), (7837625075888608, 7837625075888620), (7837625075888622, 7837625075888624), (7837625075888626, 15095817974428097), (15095817974428099, 15095817974428101), (15095817974428103, 15095817974428115), (15095817974428119, 15095817974428120), (15095817974428122, 15095817974428125), (15095817974428127, 15095817974428128)]
private noncomputable def V_r50 : PLift (RootS F_r50 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (41, 5)] I_r50 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w55 : PLift ((goW PATS 3 F_r50 (pp F_r50) (ps F_r50) 43 0 I_r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r50 43 0 3 :=
  (runS hP V_r50.down c_w55.down (by decide) (by decide))

private noncomputable def F_r51 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 1)]
private noncomputable def I_r51 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2684342456), (2684342458, 2684342460), (2684342462, 2684342474), (2684342478, 2684342479), (2684342481, 2684342484), (2684342486, 2684342487), (2908932585, 2908932586), (2908932588, 2908932591), (2908932593, 2908932594), (2908932598, 2908932610), (2908932612, 2908932614), (2908932616, 5593275041), (5593275043, 5593275045), (5593275047, 5593275059), (5593275063, 5593275064), (5593275066, 5593275069), (5593275071, 5593275072)]
private noncomputable def V_r51 : PLift (RootS F_r51 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 1)] I_r51 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w56 : PLift ((goW PATS 3 F_r51 (pp F_r51) (ps F_r51) 45 0 I_r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r51 45 0 3 :=
  (runS hP V_r51.down c_w56.down (by decide) (by decide))

private noncomputable def F_r52 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 2)]
private noncomputable def I_r52 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 115553846798), (115553846800, 115553846802), (115553846804, 115553846816), (115553846820, 115553846821), (115553846823, 115553846826), (115553846828, 115553846829), (125084101155, 125084101156), (125084101158, 125084101161), (125084101163, 125084101164), (125084101168, 125084101180), (125084101182, 125084101184), (125084101186, 240637947953), (240637947955, 240637947957), (240637947959, 240637947971), (240637947975, 240637947976), (240637947978, 240637947981), (240637947983, 240637947984)]
private noncomputable def V_r52 : PLift (RootS F_r52 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 2)] I_r52 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w57 : PLift ((goW PATS 3 F_r52 (pp F_r52) (ps F_r52) 45 0 I_r52 [[3659, 3524, 2478, 1853, 1805, 2593, 11, 3, 2, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r52 45 0 3 :=
  (runS hP V_r52.down c_w57.down (by decide) (by decide))

private noncomputable def F_r53 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 3)]
private noncomputable def I_r53 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4968942533504), (4968942533506, 4968942533508), (4968942533510, 4968942533522), (4968942533526, 4968942533527), (4968942533529, 4968942533532), (4968942533534, 4968942533535), (5378616349665, 5378616349666), (5378616349668, 5378616349671), (5378616349673, 5378616349674), (5378616349678, 5378616349690), (5378616349692, 5378616349694), (5378616349696, 10347558883169), (10347558883171, 10347558883173), (10347558883175, 10347558883187), (10347558883191, 10347558883192), (10347558883194, 10347558883197), (10347558883199, 10347558883200)]
private noncomputable def V_r53 : PLift (RootS F_r53 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 3)] I_r53 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w58 : PLift ((goW PATS 3 F_r53 (pp F_r53) (ps F_r53) 45 0 I_r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r53 45 0 3 :=
  (runS hP V_r53.down c_w58.down (by decide) (by decide))

private noncomputable def F_r54 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 4)]
private noncomputable def I_r54 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 213664656061862), (213664656061864, 213664656061866), (213664656061868, 213664656061880), (213664656061884, 213664656061885), (213664656061887, 213664656061890), (213664656061892, 213664656061893), (231280503035595, 231280503035596), (231280503035598, 231280503035601), (231280503035603, 231280503035604), (231280503035608, 231280503035620), (231280503035622, 231280503035624), (231280503035626, 444945159097457), (444945159097459, 444945159097461), (444945159097463, 444945159097475), (444945159097479, 444945159097480), (444945159097482, 444945159097485), (444945159097487, 444945159097488)]
private noncomputable def V_r54 : PLift (RootS F_r54 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 4)] I_r54 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w59 : PLift ((goW PATS 3 F_r54 (pp F_r54) (ps F_r54) 45 0 I_r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r54 45 0 3 :=
  (runS hP V_r54.down c_w59.down (by decide) (by decide))

private noncomputable def F_r55 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 5)]
private noncomputable def I_r55 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9187580337781256), (9187580337781258, 9187580337781260), (9187580337781262, 9187580337781274), (9187580337781278, 9187580337781279), (9187580337781281, 9187580337781284), (9187580337781286, 9187580337781287), (9945061630530585, 9945061630530586), (9945061630530588, 9945061630530591), (9945061630530593, 9945061630530594), (9945061630530598, 9945061630530610), (9945061630530612, 9945061630530614), (9945061630530616, 19132641968311841), (19132641968311843, 19132641968311845), (19132641968311847, 19132641968311859), (19132641968311863, 19132641968311864), (19132641968311866, 19132641968311869), (19132641968311871, 19132641968311872)]
private noncomputable def V_r55 : PLift (RootS F_r55 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 2), (43, 5)] I_r55 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w60 : PLift ((goW PATS 3 F_r55 (pp F_r55) (ps F_r55) 45 0 I_r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r55 45 0 3 :=
  (runS hP V_r55.down c_w60.down (by decide) (by decide))

private noncomputable def c_w61 : PLift ((goW PATS 4 F_r45 (pp F_r45) (ps F_r45) 45 0 I_r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r45 39 0 4 :=
  (ext_split (ext_split (runS hP V_r45.down c_w50.down (by decide) (by decide)) (ext_peel (fs := F_r45) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r45) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n45 hP, n46 hP, n47 hP, n48 hP, n49 hP]) (by decide))) (ext_split (ext_peel (fs := F_r45) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r45) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n50 hP, n51 hP, n52 hP, n53 hP, n54 hP]) (by decide)) (runS hP V_r45.down c_w61.down (by decide) (by decide))))

private noncomputable def F_r56 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 3)]
private noncomputable def I_r56 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1843707068), (1843707070, 1843707072), (1843707074, 1843707086), (1843707090, 1843707091), (1843707093, 1843707096), (1843707098, 1843707099), (2097137445, 2097137446), (2097137448, 2097137451), (2097137453, 2097137454), (2097137458, 2097137470), (2097137472, 2097137474), (2097137476, 3940844513), (3940844515, 3940844517), (3940844519, 3940844531), (3940844535, 3940844536), (3940844538, 3940844541), (3940844543, 3940844544)]
private noncomputable def V_r56 : PLift (RootS F_r56 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 3)] I_r56 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w62 : PLift ((goW PATS 4 F_r56 (pp F_r56) (ps F_r56) 39 43 I_r56 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w63 : PLift ((goW PATS 4 F_r56 (pp F_r56) (ps F_r56) 43 0 I_r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r56 39 0 4 :=
  (ext_split (runS hP V_r56.down c_w62.down (by decide) (by decide)) (runS hP V_r56.down c_w63.down (by decide) (by decide)))

private noncomputable def F_r57 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 4)]
private noncomputable def I_r57 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 57155048054), (57155048056, 57155048058), (57155048060, 57155048072), (57155048076, 57155048077), (57155048079, 57155048082), (57155048084, 57155048085), (65011260795, 65011260796), (65011260798, 65011260801), (65011260803, 65011260804), (65011260808, 65011260820), (65011260822, 65011260824), (65011260826, 122166308849), (122166308851, 122166308853), (122166308855, 122166308867), (122166308871, 122166308872), (122166308874, 122166308877), (122166308879, 122166308880)]
private noncomputable def V_r57 : PLift (RootS F_r57 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 4)] I_r57 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w64 : PLift ((goW PATS 4 F_r57 (pp F_r57) (ps F_r57) 39 0 I_r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r57 39 0 4 :=
  (runS hP V_r57.down c_w64.down (by decide) (by decide))

private noncomputable def F_r58 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 5)]
private noncomputable def I_r58 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1771806618620), (1771806618622, 1771806618624), (1771806618626, 1771806618638), (1771806618642, 1771806618643), (1771806618645, 1771806618648), (1771806618650, 1771806618651), (2015349084645, 2015349084646), (2015349084648, 2015349084651), (2015349084653, 2015349084654), (2015349084658, 2015349084670), (2015349084672, 2015349084674), (2015349084676, 3787155703265), (3787155703267, 3787155703269), (3787155703271, 3787155703283), (3787155703287, 3787155703288), (3787155703290, 3787155703293), (3787155703295, 3787155703296)]
private noncomputable def V_r58 : PLift (RootS F_r58 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 5)] I_r58 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w65 : PLift ((goW PATS 4 F_r58 (pp F_r58) (ps F_r58) 39 0 I_r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r58 39 0 4 :=
  (runS hP V_r58.down c_w65.down (by decide) (by decide))

private noncomputable def F_r59 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 6)]
private noncomputable def I_r59 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 54926005306166), (54926005306168, 54926005306170), (54926005306172, 54926005306184), (54926005306188, 54926005306189), (54926005306191, 54926005306194), (54926005306196, 54926005306197), (62475821623995, 62475821623996), (62475821623998, 62475821624001), (62475821624003, 62475821624004), (62475821624008, 62475821624020), (62475821624022, 62475821624024), (62475821624026, 117401826930161), (117401826930163, 117401826930165), (117401826930167, 117401826930179), (117401826930183, 117401826930184), (117401826930186, 117401826930189), (117401826930191, 117401826930192)]
private noncomputable def V_r59 : PLift (RootS F_r59 [(3, 1), (5, 1), (13, 1), (19, 2), (31, 6)] I_r59 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w66 : PLift ((goW PATS 4 F_r59 (pp F_r59) (ps F_r59) 39 0 I_r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r59 39 0 4 :=
  (runS hP V_r59.down c_w66.down (by decide) (by decide))

private noncomputable def F_r60 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1)]
private noncomputable def I_r60 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 36381794), (36381796, 36381798), (36381800, 36381812), (36381816, 36381817), (36381819, 36381822), (36381824, 36381825), (41462655, 41462656), (41462658, 41462661), (41462663, 41462664), (41462668, 41462680), (41462682, 41462684), (41462686, 77844449), (77844451, 77844453), (77844455, 77844467), (77844471, 77844472), (77844474, 77844477), (77844479, 77844480)]
private noncomputable def V_r60 : PLift (RootS F_r60 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1)] I_r60 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w67 : PLift ((goW PATS 4 F_r60 (pp F_r60) (ps F_r60) 39 41 I_r60 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r61 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 1)]
private noncomputable def I_r61 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1569499274), (1569499276, 1569499278), (1569499280, 1569499292), (1569499296, 1569499297), (1569499299, 1569499302), (1569499304, 1569499305), (1699968855, 1699968856), (1699968858, 1699968861), (1699968863, 1699968864), (1699968868, 1699968880), (1699968882, 1699968884), (1699968886, 3269468129), (3269468131, 3269468133), (3269468135, 3269468147), (3269468151, 3269468152), (3269468154, 3269468157), (3269468159, 3269468160)]
private noncomputable def V_r61 : PLift (RootS F_r61 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 1)] I_r61 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w68 : PLift ((goW PATS 3 F_r61 (pp F_r61) (ps F_r61) 43 0 I_r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r61 43 0 3 :=
  (runS hP V_r61.down c_w68.down (by decide) (by decide))

private noncomputable def F_r62 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 2)]
private noncomputable def I_r62 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 64427315954), (64427315956, 64427315958), (64427315960, 64427315972), (64427315976, 64427315977), (64427315979, 64427315982), (64427315984, 64427315985), (69698723055, 69698723056), (69698723058, 69698723061), (69698723063, 69698723064), (69698723068, 69698723080), (69698723082, 69698723084), (69698723086, 134126039009), (134126039011, 134126039013), (134126039015, 134126039027), (134126039031, 134126039032), (134126039034, 134126039037), (134126039039, 134126039040)]
private noncomputable def V_r62 : PLift (RootS F_r62 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 2)] I_r62 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w69 : PLift ((goW PATS 3 F_r62 (pp F_r62) (ps F_r62) 43 0 I_r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r62 43 0 3 :=
  (runS hP V_r62.down c_w69.down (by decide) (by decide))

private noncomputable def F_r63 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 3)]
private noncomputable def I_r63 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2641597799834), (2641597799836, 2641597799838), (2641597799840, 2641597799852), (2641597799856, 2641597799857), (2641597799859, 2641597799862), (2641597799864, 2641597799865), (2857647645255, 2857647645256), (2857647645258, 2857647645261), (2857647645263, 2857647645264), (2857647645268, 2857647645280), (2857647645282, 2857647645284), (2857647645286, 5499245445089), (5499245445091, 5499245445093), (5499245445095, 5499245445107), (5499245445111, 5499245445112), (5499245445114, 5499245445117), (5499245445119, 5499245445120)]
private noncomputable def V_r63 : PLift (RootS F_r63 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 3)] I_r63 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w70 : PLift ((goW PATS 3 F_r63 (pp F_r63) (ps F_r63) 43 0 I_r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r63 43 0 3 :=
  (runS hP V_r63.down c_w70.down (by decide) (by decide))

private noncomputable def F_r64 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 4)]
private noncomputable def I_r64 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 108305587638914), (108305587638916, 108305587638918), (108305587638920, 108305587638932), (108305587638936, 108305587638937), (108305587638939, 108305587638942), (108305587638944, 108305587638945), (117163553455455, 117163553455456), (117163553455458, 117163553455461), (117163553455463, 117163553455464), (117163553455468, 117163553455480), (117163553455482, 117163553455484), (117163553455486, 225469141094369), (225469141094371, 225469141094373), (225469141094375, 225469141094387), (225469141094391, 225469141094392), (225469141094394, 225469141094397), (225469141094399, 225469141094400)]
private noncomputable def V_r64 : PLift (RootS F_r64 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 4)] I_r64 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w71 : PLift ((goW PATS 3 F_r64 (pp F_r64) (ps F_r64) 43 0 I_r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r64 43 0 3 :=
  (runS hP V_r64.down c_w71.down (by decide) (by decide))

private noncomputable def F_r65 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 5)]
private noncomputable def I_r65 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4440529171041194), (4440529171041196, 4440529171041198), (4440529171041200, 4440529171041212), (4440529171041216, 4440529171041217), (4440529171041219, 4440529171041222), (4440529171041224, 4440529171041225), (4803705691673655, 4803705691673656), (4803705691673658, 4803705691673661), (4803705691673663, 4803705691673664), (4803705691673668, 4803705691673680), (4803705691673682, 4803705691673684), (4803705691673686, 9244234862714849), (9244234862714851, 9244234862714853), (9244234862714855, 9244234862714867), (9244234862714871, 9244234862714872), (9244234862714874, 9244234862714877), (9244234862714879, 9244234862714880)]
private noncomputable def V_r65 : PLift (RootS F_r65 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (41, 5)] I_r65 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w72 : PLift ((goW PATS 3 F_r65 (pp F_r65) (ps F_r65) 43 0 I_r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r65 43 0 3 :=
  (runS hP V_r65.down c_w72.down (by decide) (by decide))

private noncomputable def F_r66 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 1)]
private noncomputable def I_r66 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1642262924), (1642262926, 1642262928), (1642262930, 1642262942), (1642262946, 1642262947), (1642262949, 1642262952), (1642262954, 1642262955), (1782894165, 1782894166), (1782894168, 1782894171), (1782894173, 1782894174), (1782894178, 1782894190), (1782894192, 1782894194), (1782894196, 3425157089), (3425157091, 3425157093), (3425157095, 3425157107), (3425157111, 3425157112), (3425157114, 3425157117), (3425157119, 3425157120)]
private noncomputable def V_r66 : PLift (RootS F_r66 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 1)] I_r66 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w73 : PLift ((goW PATS 3 F_r66 (pp F_r66) (ps F_r66) 45 0 I_r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r66 45 0 3 :=
  (runS hP V_r66.down c_w73.down (by decide) (by decide))

private noncomputable def F_r67 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 2)]
private noncomputable def I_r67 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 70695151514), (70695151516, 70695151518), (70695151520, 70695151532), (70695151536, 70695151537), (70695151539, 70695151542), (70695151544, 70695151545), (76664449095, 76664449096), (76664449098, 76664449101), (76664449103, 76664449104), (76664449108, 76664449120), (76664449122, 76664449124), (76664449126, 147359600609), (147359600611, 147359600613), (147359600615, 147359600627), (147359600631, 147359600632), (147359600634, 147359600637), (147359600639, 147359600640)]
private noncomputable def V_r67 : PLift (RootS F_r67 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 2)] I_r67 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w74 : PLift ((goW PATS 3 F_r67 (pp F_r67) (ps F_r67) 45 0 I_r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r67 45 0 3 :=
  (runS hP V_r67.down c_w74.down (by decide) (by decide))

private noncomputable def F_r68 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 3)]
private noncomputable def I_r68 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3039969360884), (3039969360886, 3039969360888), (3039969360890, 3039969360902), (3039969360906, 3039969360907), (3039969360909, 3039969360912), (3039969360914, 3039969360915), (3296571311085, 3296571311086), (3296571311088, 3296571311091), (3296571311093, 3296571311094), (3296571311098, 3296571311110), (3296571311112, 3296571311114), (3296571311116, 6336540671969), (6336540671971, 6336540671973), (6336540671975, 6336540671987), (6336540671991, 6336540671992), (6336540671994, 6336540671997), (6336540671999, 6336540672000)]
private noncomputable def V_r68 : PLift (RootS F_r68 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 3)] I_r68 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w75 : PLift ((goW PATS 3 F_r68 (pp F_r68) (ps F_r68) 45 0 I_r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r68 45 0 3 :=
  (runS hP V_r68.down c_w75.down (by decide) (by decide))

private noncomputable def F_r69 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 4)]
private noncomputable def I_r69 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 130718760363794), (130718760363796, 130718760363798), (130718760363800, 130718760363812), (130718760363816, 130718760363817), (130718760363819, 130718760363822), (130718760363824, 130718760363825), (141752566376655, 141752566376656), (141752566376658, 141752566376661), (141752566376663, 141752566376664), (141752566376668, 141752566376680), (141752566376682, 141752566376684), (141752566376686, 272471326740449), (272471326740451, 272471326740453), (272471326740455, 272471326740467), (272471326740471, 272471326740472), (272471326740474, 272471326740477), (272471326740479, 272471326740480)]
private noncomputable def V_r69 : PLift (RootS F_r69 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 4)] I_r69 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w76 : PLift ((goW PATS 3 F_r69 (pp F_r69) (ps F_r69) 45 0 I_r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r69 45 0 3 :=
  (runS hP V_r69.down c_w76.down (by decide) (by decide))

private noncomputable def F_r70 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 5)]
private noncomputable def I_r70 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 5620906773488924), (5620906773488926, 5620906773488928), (5620906773488930, 5620906773488942), (5620906773488946, 5620906773488947), (5620906773488949, 5620906773488952), (5620906773488954, 5620906773488955), (6095360354196165, 6095360354196166), (6095360354196168, 6095360354196171), (6095360354196173, 6095360354196174), (6095360354196178, 6095360354196190), (6095360354196192, 6095360354196194), (6095360354196196, 11716267127685089), (11716267127685091, 11716267127685093), (11716267127685095, 11716267127685107), (11716267127685111, 11716267127685112), (11716267127685114, 11716267127685117), (11716267127685119, 11716267127685120)]
private noncomputable def V_r70 : PLift (RootS F_r70 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 1), (43, 5)] I_r70 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w77 : PLift ((goW PATS 3 F_r70 (pp F_r70) (ps F_r70) 45 0 I_r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r70 45 0 3 :=
  (runS hP V_r70.down c_w77.down (by decide) (by decide))

private noncomputable def c_w78 : PLift ((goW PATS 4 F_r60 (pp F_r60) (ps F_r60) 45 0 I_r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r60 39 0 4 :=
  (ext_split (ext_split (runS hP V_r60.down c_w67.down (by decide) (by decide)) (ext_peel (fs := F_r60) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r60) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n60 hP, n61 hP, n62 hP, n63 hP, n64 hP]) (by decide))) (ext_split (ext_peel (fs := F_r60) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r60) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n65 hP, n66 hP, n67 hP, n68 hP, n69 hP]) (by decide)) (runS hP V_r60.down c_w78.down (by decide) (by decide))))

private noncomputable def F_r71 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 2)]
private noncomputable def I_r71 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1130269184), (1130269186, 1130269188), (1130269190, 1130269202), (1130269206, 1130269207), (1130269209, 1130269212), (1130269214, 1130269215), (1285342305, 1285342306), (1285342308, 1285342311), (1285342313, 1285342314), (1285342318, 1285342330), (1285342332, 1285342334), (1285342336, 2415611489), (2415611491, 2415611493), (2415611495, 2415611507), (2415611511, 2415611512), (2415611514, 2415611517), (2415611519, 2415611520)]
private noncomputable def V_r71 : PLift (RootS F_r71 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 2)] I_r71 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w79 : PLift ((goW PATS 4 F_r71 (pp F_r71) (ps F_r71) 39 43 I_r71 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w80 : PLift ((goW PATS 4 F_r71 (pp F_r71) (ps F_r71) 43 0 I_r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r71 39 0 4 :=
  (ext_split (runS hP V_r71.down c_w79.down (by decide) (by decide)) (runS hP V_r71.down c_w80.down (by decide) (by decide)))

private noncomputable def F_r72 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 3)]
private noncomputable def I_r72 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 35040778274), (35040778276, 35040778278), (35040778280, 35040778292), (35040778296, 35040778297), (35040778299, 35040778302), (35040778304, 35040778305), (39845611455, 39845611456), (39845611458, 39845611461), (39845611463, 39845611464), (39845611468, 39845611480), (39845611482, 39845611484), (39845611486, 74886389729), (74886389731, 74886389733), (74886389735, 74886389747), (74886389751, 74886389752), (74886389754, 74886389757), (74886389759, 74886389760)]
private noncomputable def V_r72 : PLift (RootS F_r72 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 3)] I_r72 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w81 : PLift ((goW PATS 4 F_r72 (pp F_r72) (ps F_r72) 39 0 I_r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r72 39 0 4 :=
  (runS hP V_r72.down c_w81.down (by decide) (by decide))

private noncomputable def F_r73 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 4)]
private noncomputable def I_r73 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1086266560064), (1086266560066, 1086266560068), (1086266560070, 1086266560082), (1086266560086, 1086266560087), (1086266560089, 1086266560092), (1086266560094, 1086266560095), (1235213955105, 1235213955106), (1235213955108, 1235213955111), (1235213955113, 1235213955114), (1235213955118, 1235213955130), (1235213955132, 1235213955134), (1235213955136, 2321480515169), (2321480515171, 2321480515173), (2321480515175, 2321480515187), (2321480515191, 2321480515192), (2321480515194, 2321480515197), (2321480515199, 2321480515200)]
private noncomputable def V_r73 : PLift (RootS F_r73 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 4)] I_r73 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w82 : PLift ((goW PATS 4 F_r73 (pp F_r73) (ps F_r73) 39 0 I_r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r73 39 0 4 :=
  (runS hP V_r73.down c_w82.down (by decide) (by decide))

private noncomputable def F_r74 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 5)]
private noncomputable def I_r74 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 33674265795554), (33674265795556, 33674265795558), (33674265795560, 33674265795572), (33674265795576, 33674265795577), (33674265795579, 33674265795582), (33674265795584, 33674265795585), (38291632608255, 38291632608256), (38291632608258, 38291632608261), (38291632608263, 38291632608264), (38291632608268, 38291632608280), (38291632608282, 38291632608284), (38291632608286, 71965898403809), (71965898403811, 71965898403813), (71965898403815, 71965898403827), (71965898403831, 71965898403832), (71965898403834, 71965898403837), (71965898403839, 71965898403840)]
private noncomputable def V_r74 : PLift (RootS F_r74 [(3, 1), (5, 1), (13, 1), (19, 3), (31, 5)] I_r74 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w83 : PLift ((goW PATS 4 F_r74 (pp F_r74) (ps F_r74) 39 0 I_r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r74 39 0 4 :=
  (runS hP V_r74.down c_w83.down (by decide) (by decide))

private noncomputable def F_r75 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 4), (31, 1)]
private noncomputable def I_r75 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 691265396), (691265398, 691265400), (691265402, 691265414), (691265418, 691265419), (691265421, 691265424), (691265426, 691265427), (787790445, 787790446), (787790448, 787790451), (787790453, 787790454), (787790458, 787790470), (787790472, 787790474), (787790476, 1479055841), (1479055843, 1479055845), (1479055847, 1479055859), (1479055863, 1479055864), (1479055866, 1479055869), (1479055871, 1479055872)]
private noncomputable def V_r75 : PLift (RootS F_r75 [(3, 1), (5, 1), (13, 1), (19, 4), (31, 1)] I_r75 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w84 : PLift ((goW PATS 4 F_r75 (pp F_r75) (ps F_r75) 39 43 I_r75 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w85 : PLift ((goW PATS 4 F_r75 (pp F_r75) (ps F_r75) 43 0 I_r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r75 39 0 4 :=
  (ext_split (runS hP V_r75.down c_w84.down (by decide) (by decide)) (runS hP V_r75.down c_w85.down (by decide) (by decide)))

private noncomputable def F_r76 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 4), (31, 2)]
private noncomputable def I_r76 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 21475448702), (21475448704, 21475448706), (21475448708, 21475448720), (21475448724, 21475448725), (21475448727, 21475448730), (21475448732, 21475448733), (24421503795, 24421503796), (24421503798, 24421503801), (24421503803, 24421503804), (24421503808, 24421503820), (24421503822, 24421503824), (24421503826, 45896952497), (45896952499, 45896952501), (45896952503, 45896952515), (45896952519, 45896952520), (45896952522, 45896952525), (45896952527, 45896952528)]
private noncomputable def V_r76 : PLift (RootS F_r76 [(3, 1), (5, 1), (13, 1), (19, 4), (31, 2)] I_r76 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w86 : PLift ((goW PATS 4 F_r76 (pp F_r76) (ps F_r76) 39 43 I_r76 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w87 : PLift ((goW PATS 4 F_r76 (pp F_r76) (ps F_r76) 43 0 I_r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r76 39 0 4 :=
  (ext_split (runS hP V_r76.down c_w86.down (by decide) (by decide)) (runS hP V_r76.down c_w87.down (by decide) (by decide)))

private noncomputable def F_r77 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 4), (31, 3)]
private noncomputable def I_r77 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 665785131188), (665785131190, 665785131192), (665785131194, 665785131206), (665785131210, 665785131211), (665785131213, 665785131216), (665785131218, 665785131219), (757066617645, 757066617646), (757066617648, 757066617651), (757066617653, 757066617654), (757066617658, 757066617670), (757066617672, 757066617674), (757066617676, 1422851748833), (1422851748835, 1422851748837), (1422851748839, 1422851748851), (1422851748855, 1422851748856), (1422851748858, 1422851748861), (1422851748863, 1422851748864)]
private noncomputable def V_r77 : PLift (RootS F_r77 [(3, 1), (5, 1), (13, 1), (19, 4), (31, 3)] I_r77 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w88 : PLift ((goW PATS 4 F_r77 (pp F_r77) (ps F_r77) 39 0 I_r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r77 39 0 4 :=
  (runS hP V_r77.down c_w88.down (by decide) (by decide))

private noncomputable def F_r78 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 4), (31, 4)]
private noncomputable def I_r78 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 20639385288254), (20639385288256, 20639385288258), (20639385288260, 20639385288272), (20639385288276, 20639385288277), (20639385288279, 20639385288282), (20639385288284, 20639385288285), (23469065146995, 23469065146996), (23469065146998, 23469065147001), (23469065147003, 23469065147004), (23469065147008, 23469065147020), (23469065147022, 23469065147024), (23469065147026, 44108450435249), (44108450435251, 44108450435253), (44108450435255, 44108450435267), (44108450435271, 44108450435272), (44108450435274, 44108450435277), (44108450435279, 44108450435280)]
private noncomputable def V_r78 : PLift (RootS F_r78 [(3, 1), (5, 1), (13, 1), (19, 4), (31, 4)] I_r78 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w89 : PLift ((goW PATS 4 F_r78 (pp F_r78) (ps F_r78) 39 0 I_r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r78 39 0 4 :=
  (runS hP V_r78.down c_w89.down (by decide) (by decide))

private noncomputable def F_r79 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 5), (31, 1)]
private noncomputable def I_r79 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 13134053834), (13134053836, 13134053838), (13134053840, 13134053852), (13134053856, 13134053857), (13134053859, 13134053862), (13134053864, 13134053865), (14968018455, 14968018456), (14968018458, 14968018461), (14968018463, 14968018464), (14968018468, 14968018480), (14968018482, 14968018484), (14968018486, 28102072289), (28102072291, 28102072293), (28102072295, 28102072307), (28102072311, 28102072312), (28102072314, 28102072317), (28102072319, 28102072320)]
private noncomputable def V_r79 : PLift (RootS F_r79 [(3, 1), (5, 1), (13, 1), (19, 5), (31, 1)] I_r79 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w90 : PLift ((goW PATS 4 F_r79 (pp F_r79) (ps F_r79) 39 43 I_r79 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w91 : PLift ((goW PATS 4 F_r79 (pp F_r79) (ps F_r79) 43 0 I_r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r79 39 0 4 :=
  (ext_split (runS hP V_r79.down c_w90.down (by decide) (by decide)) (runS hP V_r79.down c_w91.down (by decide) (by decide)))

private noncomputable def F_r80 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 5), (31, 2)]
private noncomputable def I_r80 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 408033859544), (408033859546, 408033859548), (408033859550, 408033859562), (408033859566, 408033859567), (408033859569, 408033859572), (408033859574, 408033859575), (464008572105, 464008572106), (464008572108, 464008572111), (464008572113, 464008572114), (464008572118, 464008572130), (464008572132, 464008572134), (464008572136, 872042431649), (872042431651, 872042431653), (872042431655, 872042431667), (872042431671, 872042431672), (872042431674, 872042431677), (872042431679, 872042431680)]
private noncomputable def V_r80 : PLift (RootS F_r80 [(3, 1), (5, 1), (13, 1), (19, 5), (31, 2)] I_r80 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w92 : PLift ((goW PATS 4 F_r80 (pp F_r80) (ps F_r80) 39 0 I_r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r80 39 0 4 :=
  (runS hP V_r80.down c_w92.down (by decide) (by decide))

private noncomputable def F_r81 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 5), (31, 3)]
private noncomputable def I_r81 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 12649927836554), (12649927836556, 12649927836558), (12649927836560, 12649927836572), (12649927836576, 12649927836577), (12649927836579, 12649927836582), (12649927836584, 12649927836585), (14384265735255, 14384265735256), (14384265735258, 14384265735261), (14384265735263, 14384265735264), (14384265735268, 14384265735280), (14384265735282, 14384265735284), (14384265735286, 27034193571809), (27034193571811, 27034193571813), (27034193571815, 27034193571827), (27034193571831, 27034193571832), (27034193571834, 27034193571837), (27034193571839, 27034193571840)]
private noncomputable def V_r81 : PLift (RootS F_r81 [(3, 1), (5, 1), (13, 1), (19, 5), (31, 3)] I_r81 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w93 : PLift ((goW PATS 4 F_r81 (pp F_r81) (ps F_r81) 39 0 I_r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r81 39 0 4 :=
  (runS hP V_r81.down c_w93.down (by decide) (by decide))

private noncomputable def F_r82 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 6), (31, 1)]
private noncomputable def I_r82 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 249547034156), (249547034158, 249547034160), (249547034162, 249547034174), (249547034178, 249547034179), (249547034181, 249547034184), (249547034186, 249547034187), (284392350645, 284392350646), (284392350648, 284392350651), (284392350653, 284392350654), (284392350658, 284392350670), (284392350672, 284392350674), (284392350676, 533939384801), (533939384803, 533939384805), (533939384807, 533939384819), (533939384823, 533939384824), (533939384826, 533939384829), (533939384831, 533939384832)]
private noncomputable def V_r82 : PLift (RootS F_r82 [(3, 1), (5, 1), (13, 1), (19, 6), (31, 1)] I_r82 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w94 : PLift ((goW PATS 4 F_r82 (pp F_r82) (ps F_r82) 39 0 I_r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r82 39 0 4 :=
  (runS hP V_r82.down c_w94.down (by decide) (by decide))

private noncomputable def F_r83 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 6), (31, 2)]
private noncomputable def I_r83 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 7752643665542), (7752643665544, 7752643665546), (7752643665548, 7752643665560), (7752643665564, 7752643665565), (7752643665567, 7752643665570), (7752643665572, 7752643665573), (8816162869995, 8816162869996), (8816162869998, 8816162870001), (8816162870003, 8816162870004), (8816162870008, 8816162870020), (8816162870022, 8816162870024), (8816162870026, 16568806535537), (16568806535539, 16568806535541), (16568806535543, 16568806535555), (16568806535559, 16568806535560), (16568806535562, 16568806535565), (16568806535567, 16568806535568)]
private noncomputable def V_r83 : PLift (RootS F_r83 [(3, 1), (5, 1), (13, 1), (19, 6), (31, 2)] I_r83 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w95 : PLift ((goW PATS 4 F_r83 (pp F_r83) (ps F_r83) 39 0 I_r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r83 39 0 4 :=
  (runS hP V_r83.down c_w95.down (by decide) (by decide))

private noncomputable def F_r84 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 6), (31, 3)]
private noncomputable def I_r84 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 240348639238508), (240348639238510, 240348639238512), (240348639238514, 240348639238526), (240348639238530, 240348639238531), (240348639238533, 240348639238536), (240348639238538, 240348639238539), (273301048969845, 273301048969846), (273301048969848, 273301048969851), (273301048969853, 273301048969854), (273301048969858, 273301048969870), (273301048969872, 273301048969874), (273301048969876, 513649688208353), (513649688208355, 513649688208357), (513649688208359, 513649688208371), (513649688208375, 513649688208376), (513649688208378, 513649688208381), (513649688208383, 513649688208384)]
private noncomputable def V_r84 : PLift (RootS F_r84 [(3, 1), (5, 1), (13, 1), (19, 6), (31, 3)] I_r84 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w96 : PLift ((goW PATS 4 F_r84 (pp F_r84) (ps F_r84) 39 0 I_r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r84 39 0 4 :=
  (runS hP V_r84.down c_w96.down (by decide) (by decide))

private noncomputable def F_r85 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 7), (31, 1)]
private noncomputable def I_r85 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4741393660274), (4741393660276, 4741393660278), (4741393660280, 4741393660292), (4741393660296, 4741393660297), (4741393660299, 4741393660302), (4741393660304, 4741393660305), (5403454662255, 5403454662256), (5403454662258, 5403454662261), (5403454662263, 5403454662264), (5403454662268, 5403454662280), (5403454662282, 5403454662284), (5403454662286, 10144848322529), (10144848322531, 10144848322533), (10144848322535, 10144848322547), (10144848322551, 10144848322552), (10144848322554, 10144848322557), (10144848322559, 10144848322560)]
private noncomputable def V_r85 : PLift (RootS F_r85 [(3, 1), (5, 1), (13, 1), (19, 7), (31, 1)] I_r85 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w97 : PLift ((goW PATS 4 F_r85 (pp F_r85) (ps F_r85) 39 0 I_r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r85 39 0 4 :=
  (runS hP V_r85.down c_w97.down (by decide) (by decide))

private noncomputable def F_r86 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 7), (31, 2)]
private noncomputable def I_r86 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 147300229979504), (147300229979506, 147300229979508), (147300229979510, 147300229979522), (147300229979526, 147300229979527), (147300229979529, 147300229979532), (147300229979534, 147300229979535), (167507094529905, 167507094529906), (167507094529908, 167507094529911), (167507094529913, 167507094529914), (167507094529918, 167507094529930), (167507094529932, 167507094529934), (167507094529936, 314807324509409), (314807324509411, 314807324509413), (314807324509415, 314807324509427), (314807324509431, 314807324509432), (314807324509434, 314807324509437), (314807324509439, 314807324509440)]
private noncomputable def V_r86 : PLift (RootS F_r86 [(3, 1), (5, 1), (13, 1), (19, 7), (31, 2)] I_r86 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w98 : PLift ((goW PATS 4 F_r86 (pp F_r86) (ps F_r86) 39 0 I_r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r86 39 0 4 :=
  (runS hP V_r86.down c_w98.down (by decide) (by decide))

private noncomputable def F_r87 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 8), (31, 1)]
private noncomputable def I_r87 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 90086479556516), (90086479556518, 90086479556520), (90086479556522, 90086479556534), (90086479556538, 90086479556539), (90086479556541, 90086479556544), (90086479556546, 90086479556547), (102665638582845, 102665638582846), (102665638582848, 102665638582851), (102665638582853, 102665638582854), (102665638582858, 102665638582870), (102665638582872, 102665638582874), (102665638582876, 192752118139361), (192752118139363, 192752118139365), (192752118139367, 192752118139379), (192752118139383, 192752118139384), (192752118139386, 192752118139389), (192752118139391, 192752118139392)]
private noncomputable def V_r87 : PLift (RootS F_r87 [(3, 1), (5, 1), (13, 1), (19, 8), (31, 1)] I_r87 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w99 : PLift ((goW PATS 4 F_r87 (pp F_r87) (ps F_r87) 39 0 I_r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r87 39 0 4 :=
  (runS hP V_r87.down c_w99.down (by decide) (by decide))

private noncomputable def F_r88 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1)]
private noncomputable def I_r88 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1317734), (1317736, 1317738), (1317740, 1317752), (1317756, 1317757), (1317759, 1317762), (1317764, 1317765), (1493115, 1493116), (1493118, 1493121), (1493123, 1493124), (1493128, 1493140), (1493142, 1493144), (1493146, 2810849), (2810851, 2810853), (2810855, 2810867), (2810871, 2810872), (2810874, 2810877), (2810879, 2810880)]
private noncomputable def V_r88 : PLift (RootS F_r88 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1)] I_r88 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w100 : PLift ((goW PATS 4 F_r88 (pp F_r88) (ps F_r88) 39 41 I_r88 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r89 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 1)]
private noncomputable def I_r89 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 56839214), (56839216, 56839218), (56839220, 56839232), (56839236, 56839237), (56839239, 56839242), (56839244, 56839245), (61217715, 61217716), (61217718, 61217721), (61217723, 61217724), (61217728, 61217740), (61217742, 61217744), (61217746, 118056929), (118056931, 118056933), (118056935, 118056947), (118056951, 118056952), (118056954, 118056957), (118056959, 118056960)]
private noncomputable def V_r89 : PLift (RootS F_r89 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 1)] I_r89 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w101 : PLift ((goW PATS 3 F_r89 (pp F_r89) (ps F_r89) 43 0 I_r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r89 43 0 3 :=
  (runS hP V_r89.down c_w101.down (by decide) (by decide))

private noncomputable def F_r90 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 2)]
private noncomputable def I_r90 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2333219894), (2333219896, 2333219898), (2333219900, 2333219912), (2333219916, 2333219917), (2333219919, 2333219922), (2333219924, 2333219925), (2509926315, 2509926316), (2509926318, 2509926321), (2509926323, 2509926324), (2509926328, 2509926340), (2509926342, 2509926344), (2509926346, 4843146209), (4843146211, 4843146213), (4843146215, 4843146227), (4843146231, 4843146232), (4843146234, 4843146237), (4843146239, 4843146240)]
private noncomputable def V_r90 : PLift (RootS F_r90 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 2)] I_r90 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w102 : PLift ((goW PATS 3 F_r90 (pp F_r90) (ps F_r90) 43 0 I_r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r90 43 0 3 :=
  (runS hP V_r90.down c_w102.down (by decide) (by decide))

private noncomputable def F_r91 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 3)]
private noncomputable def I_r91 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 95664827774), (95664827776, 95664827778), (95664827780, 95664827792), (95664827796, 95664827797), (95664827799, 95664827802), (95664827804, 95664827805), (102906978915, 102906978916), (102906978918, 102906978921), (102906978923, 102906978924), (102906978928, 102906978940), (102906978942, 102906978944), (102906978946, 198571806689), (198571806691, 198571806693), (198571806695, 198571806707), (198571806711, 198571806712), (198571806714, 198571806717), (198571806719, 198571806720)]
private noncomputable def V_r91 : PLift (RootS F_r91 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 3)] I_r91 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w103 : PLift ((goW PATS 3 F_r91 (pp F_r91) (ps F_r91) 43 0 I_r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r91 43 0 3 :=
  (runS hP V_r91.down c_w103.down (by decide) (by decide))

private noncomputable def F_r92 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 4)]
private noncomputable def I_r92 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3922260750854), (3922260750856, 3922260750858), (3922260750860, 3922260750872), (3922260750876, 3922260750877), (3922260750879, 3922260750882), (3922260750884, 3922260750885), (4219186135515, 4219186135516), (4219186135518, 4219186135521), (4219186135523, 4219186135524), (4219186135528, 4219186135540), (4219186135542, 4219186135544), (4219186135546, 8141446886369), (8141446886371, 8141446886373), (8141446886375, 8141446886387), (8141446886391, 8141446886392), (8141446886394, 8141446886397), (8141446886399, 8141446886400)]
private noncomputable def V_r92 : PLift (RootS F_r92 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 4)] I_r92 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w104 : PLift ((goW PATS 3 F_r92 (pp F_r92) (ps F_r92) 43 0 I_r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r92 43 0 3 :=
  (runS hP V_r92.down c_w104.down (by decide) (by decide))

private noncomputable def F_r93 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 5)]
private noncomputable def I_r93 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 160812693597134), (160812693597136, 160812693597138), (160812693597140, 160812693597152), (160812693597156, 160812693597157), (160812693597159, 160812693597162), (160812693597164, 160812693597165), (172986631556115, 172986631556116), (172986631556118, 172986631556121), (172986631556123, 172986631556124), (172986631556128, 172986631556140), (172986631556142, 172986631556144), (172986631556146, 333799325153249), (333799325153251, 333799325153253), (333799325153255, 333799325153267), (333799325153271, 333799325153272), (333799325153274, 333799325153277), (333799325153279, 333799325153280)]
private noncomputable def V_r93 : PLift (RootS F_r93 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 5)] I_r93 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w105 : PLift ((goW PATS 3 F_r93 (pp F_r93) (ps F_r93) 43 0 I_r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r93 43 0 3 :=
  (runS hP V_r93.down c_w105.down (by decide) (by decide))

private noncomputable def F_r94 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 6)]
private noncomputable def I_r94 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6593320440294614), (6593320440294616, 6593320440294618), (6593320440294620, 6593320440294632), (6593320440294636, 6593320440294637), (6593320440294639, 6593320440294642), (6593320440294644, 6593320440294645), (7092451893800715, 7092451893800716), (7092451893800718, 7092451893800721), (7092451893800723, 7092451893800724), (7092451893800728, 7092451893800740), (7092451893800742, 7092451893800744), (7092451893800746, 13685772334095329), (13685772334095331, 13685772334095333), (13685772334095335, 13685772334095347), (13685772334095351, 13685772334095352), (13685772334095354, 13685772334095357), (13685772334095359, 13685772334095360)]
private noncomputable def V_r94 : PLift (RootS F_r94 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (41, 6)] I_r94 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w106 : PLift ((goW PATS 3 F_r94 (pp F_r94) (ps F_r94) 43 0 I_r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r94 43 0 3 :=
  (runS hP V_r94.down c_w106.down (by decide) (by decide))

private noncomputable def F_r95 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 1)]
private noncomputable def I_r95 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 59474744), (59474746, 59474748), (59474750, 59474762), (59474766, 59474767), (59474769, 59474772), (59474774, 59474775), (64203945, 64203946), (64203948, 64203951), (64203953, 64203954), (64203958, 64203970), (64203972, 64203974), (64203976, 123678689), (123678691, 123678693), (123678695, 123678707), (123678711, 123678712), (123678714, 123678717), (123678719, 123678720)]
private noncomputable def V_r95 : PLift (RootS F_r95 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 1)] I_r95 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w107 : PLift ((goW PATS 3 F_r95 (pp F_r95) (ps F_r95) 45 0 I_r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r95 45 0 3 :=
  (runS hP V_r95.down c_w107.down (by decide) (by decide))

private noncomputable def F_r96 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 2)]
private noncomputable def I_r96 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2560226174), (2560226176, 2560226178), (2560226180, 2560226192), (2560226196, 2560226197), (2560226199, 2560226202), (2560226204, 2560226205), (2760769635, 2760769636), (2760769638, 2760769641), (2760769643, 2760769644), (2760769648, 2760769660), (2760769662, 2760769664), (2760769666, 5320995809), (5320995811, 5320995813), (5320995815, 5320995827), (5320995831, 5320995832), (5320995834, 5320995837), (5320995839, 5320995840)]
private noncomputable def V_r96 : PLift (RootS F_r96 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 2)] I_r96 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w108 : PLift ((goW PATS 3 F_r96 (pp F_r96) (ps F_r96) 45 0 I_r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r96 45 0 3 :=
  (runS hP V_r96.down c_w108.down (by decide) (by decide))

private noncomputable def F_r97 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 3)]
private noncomputable def I_r97 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 110092537664), (110092537666, 110092537668), (110092537670, 110092537682), (110092537686, 110092537687), (110092537689, 110092537692), (110092537694, 110092537695), (118713094305, 118713094306), (118713094308, 118713094311), (118713094313, 118713094314), (118713094318, 118713094330), (118713094332, 118713094334), (118713094336, 228805631969), (228805631971, 228805631973), (228805631975, 228805631987), (228805631991, 228805631992), (228805631994, 228805631997), (228805631999, 228805632000)]
private noncomputable def V_r97 : PLift (RootS F_r97 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 3)] I_r97 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w109 : PLift ((goW PATS 3 F_r97 (pp F_r97) (ps F_r97) 45 0 I_r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r97 45 0 3 :=
  (runS hP V_r97.down c_w109.down (by decide) (by decide))

private noncomputable def F_r98 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 4)]
private noncomputable def I_r98 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4733981931734), (4733981931736, 4733981931738), (4733981931740, 4733981931752), (4733981931756, 4733981931757), (4733981931759, 4733981931762), (4733981931764, 4733981931765), (5104663055115, 5104663055116), (5104663055118, 5104663055121), (5104663055123, 5104663055124), (5104663055128, 5104663055140), (5104663055142, 5104663055144), (5104663055146, 9838644986849), (9838644986851, 9838644986853), (9838644986855, 9838644986867), (9838644986871, 9838644986872), (9838644986874, 9838644986877), (9838644986879, 9838644986880)]
private noncomputable def V_r98 : PLift (RootS F_r98 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 4)] I_r98 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w110 : PLift ((goW PATS 3 F_r98 (pp F_r98) (ps F_r98) 45 0 I_r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r98 45 0 3 :=
  (runS hP V_r98.down c_w110.down (by decide) (by decide))

private noncomputable def F_r99 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 5)]
private noncomputable def I_r99 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 203561225876744), (203561225876746, 203561225876748), (203561225876750, 203561225876762), (203561225876766, 203561225876767), (203561225876769, 203561225876772), (203561225876774, 203561225876775), (219500511369945, 219500511369946), (219500511369948, 219500511369951), (219500511369953, 219500511369954), (219500511369958, 219500511369970), (219500511369972, 219500511369974), (219500511369976, 423061737246689), (423061737246691, 423061737246693), (423061737246695, 423061737246707), (423061737246711, 423061737246712), (423061737246714, 423061737246717), (423061737246719, 423061737246720)]
private noncomputable def V_r99 : PLift (RootS F_r99 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 5)] I_r99 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w111 : PLift ((goW PATS 3 F_r99 (pp F_r99) (ps F_r99) 45 0 I_r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r99 45 0 3 :=
  (runS hP V_r99.down c_w111.down (by decide) (by decide))

private noncomputable def F_r100 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 6)]
private noncomputable def I_r100 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 8753132715512174), (8753132715512176, 8753132715512178), (8753132715512180, 8753132715512192), (8753132715512196, 8753132715512197), (8753132715512199, 8753132715512202), (8753132715512204, 8753132715512205), (9438521988907635, 9438521988907636), (9438521988907638, 9438521988907641), (9438521988907643, 9438521988907644), (9438521988907648, 9438521988907660), (9438521988907662, 9438521988907664), (9438521988907666, 18191654704419809), (18191654704419811, 18191654704419813), (18191654704419815, 18191654704419827), (18191654704419831, 18191654704419832), (18191654704419834, 18191654704419837), (18191654704419839, 18191654704419840)]
private noncomputable def V_r100 : PLift (RootS F_r100 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 1), (43, 6)] I_r100 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w112 : PLift ((goW PATS 3 F_r100 (pp F_r100) (ps F_r100) 45 0 I_r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r100 45 0 3 :=
  (runS hP V_r100.down c_w112.down (by decide) (by decide))

private noncomputable def c_w113 : PLift ((goW PATS 4 F_r88 (pp F_r88) (ps F_r88) 45 0 I_r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r88 39 0 4 :=
  (ext_split (ext_split (runS hP V_r88.down c_w100.down (by decide) (by decide)) (ext_peel (fs := F_r88) (p := 41) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r88) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n88 hP, n89 hP, n90 hP, n91 hP, n92 hP, n93 hP]) (by decide))) (ext_split (ext_peel (fs := F_r88) (p := 43) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r88) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n94 hP, n95 hP, n96 hP, n97 hP, n98 hP, n99 hP]) (by decide)) (runS hP V_r88.down c_w113.down (by decide) (by decide))))

private noncomputable def F_r101 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2)]
private noncomputable def I_r101 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 40938524), (40938526, 40938528), (40938530, 40938542), (40938546, 40938547), (40938549, 40938552), (40938554, 40938555), (46286565, 46286566), (46286568, 46286571), (46286573, 46286574), (46286578, 46286590), (46286592, 46286594), (46286596, 87225089), (87225091, 87225093), (87225095, 87225107), (87225111, 87225112), (87225114, 87225117), (87225119, 87225120)]
private noncomputable def V_r101 : PLift (RootS F_r101 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2)] I_r101 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w114 : PLift ((goW PATS 4 F_r101 (pp F_r101) (ps F_r101) 39 41 I_r101 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r102 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 1)]
private noncomputable def I_r102 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1765705844), (1765705846, 1765705848), (1765705850, 1765705862), (1765705866, 1765705867), (1765705869, 1765705872), (1765705874, 1765705875), (1897749165, 1897749166), (1897749168, 1897749171), (1897749173, 1897749174), (1897749178, 1897749190), (1897749192, 1897749194), (1897749196, 3663455009), (3663455011, 3663455013), (3663455015, 3663455027), (3663455031, 3663455032), (3663455034, 3663455037), (3663455039, 3663455040)]
private noncomputable def V_r102 : PLift (RootS F_r102 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 1)] I_r102 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w115 : PLift ((goW PATS 3 F_r102 (pp F_r102) (ps F_r102) 43 0 I_r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r102 43 0 3 :=
  (runS hP V_r102.down c_w115.down (by decide) (by decide))

private noncomputable def F_r103 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 2)]
private noncomputable def I_r103 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 72481165964), (72481165966, 72481165968), (72481165970, 72481165982), (72481165986, 72481165987), (72481165989, 72481165992), (72481165994, 72481165995), (77807715765, 77807715766), (77807715768, 77807715771), (77807715773, 77807715774), (77807715778, 77807715790), (77807715792, 77807715794), (77807715796, 150288881729), (150288881731, 150288881733), (150288881735, 150288881747), (150288881751, 150288881752), (150288881754, 150288881757), (150288881759, 150288881760)]
private noncomputable def V_r103 : PLift (RootS F_r103 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 2)] I_r103 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w116 : PLift ((goW PATS 3 F_r103 (pp F_r103) (ps F_r103) 43 0 I_r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r103 43 0 3 :=
  (runS hP V_r103.down c_w116.down (by decide) (by decide))

private noncomputable def F_r104 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 3)]
private noncomputable def I_r104 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2971815030884), (2971815030886, 2971815030888), (2971815030890, 2971815030902), (2971815030906, 2971815030907), (2971815030909, 2971815030912), (2971815030914, 2971815030915), (3190116346365, 3190116346366), (3190116346368, 3190116346371), (3190116346373, 3190116346374), (3190116346378, 3190116346390), (3190116346392, 3190116346394), (3190116346396, 6161931377249), (6161931377251, 6161931377253), (6161931377255, 6161931377267), (6161931377271, 6161931377272), (6161931377274, 6161931377277), (6161931377279, 6161931377280)]
private noncomputable def V_r104 : PLift (RootS F_r104 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 3)] I_r104 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w117 : PLift ((goW PATS 3 F_r104 (pp F_r104) (ps F_r104) 43 0 I_r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r104 43 0 3 :=
  (runS hP V_r104.down c_w117.down (by decide) (by decide))

private noncomputable def F_r105 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 4)]
private noncomputable def I_r105 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 121844503492604), (121844503492606, 121844503492608), (121844503492610, 121844503492622), (121844503492626, 121844503492627), (121844503492629, 121844503492632), (121844503492634, 121844503492635), (130794770200965, 130794770200966), (130794770200968, 130794770200971), (130794770200973, 130794770200974), (130794770200978, 130794770200990), (130794770200992, 130794770200994), (130794770200996, 252639273693569), (252639273693571, 252639273693573), (252639273693575, 252639273693587), (252639273693591, 252639273693592), (252639273693594, 252639273693597), (252639273693599, 252639273693600)]
private noncomputable def V_r105 : PLift (RootS F_r105 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 4)] I_r105 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w118 : PLift ((goW PATS 3 F_r105 (pp F_r105) (ps F_r105) 43 0 I_r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r105 43 0 3 :=
  (runS hP V_r105.down c_w118.down (by decide) (by decide))

private noncomputable def F_r106 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 5)]
private noncomputable def I_r106 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4995624730423124), (4995624730423126, 4995624730423128), (4995624730423130, 4995624730423142), (4995624730423146, 4995624730423147), (4995624730423149, 4995624730423152), (4995624730423154, 4995624730423155), (5362585578239565, 5362585578239566), (5362585578239568, 5362585578239571), (5362585578239573, 5362585578239574), (5362585578239578, 5362585578239590), (5362585578239592, 5362585578239594), (5362585578239596, 10358210308662689), (10358210308662691, 10358210308662693), (10358210308662695, 10358210308662707), (10358210308662711, 10358210308662712), (10358210308662714, 10358210308662717), (10358210308662719, 10358210308662720)]
private noncomputable def V_r106 : PLift (RootS F_r106 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (41, 5)] I_r106 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w119 : PLift ((goW PATS 3 F_r106 (pp F_r106) (ps F_r106) 43 0 I_r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r106 43 0 3 :=
  (runS hP V_r106.down c_w119.down (by decide) (by decide))

private noncomputable def F_r107 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 1)]
private noncomputable def I_r107 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1847582954), (1847582956, 1847582958), (1847582960, 1847582972), (1847582976, 1847582977), (1847582979, 1847582982), (1847582984, 1847582985), (1990322295, 1990322296), (1990322298, 1990322301), (1990322303, 1990322304), (1990322308, 1990322320), (1990322322, 1990322324), (1990322326, 3837905249), (3837905251, 3837905253), (3837905255, 3837905267), (3837905271, 3837905272), (3837905274, 3837905277), (3837905279, 3837905280)]
private noncomputable def V_r107 : PLift (RootS F_r107 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 1)] I_r107 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w120 : PLift ((goW PATS 3 F_r107 (pp F_r107) (ps F_r107) 45 0 I_r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r107 45 0 3 :=
  (runS hP V_r107.down c_w120.down (by decide) (by decide))

private noncomputable def F_r108 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 2)]
private noncomputable def I_r108 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 79533293444), (79533293446, 79533293448), (79533293450, 79533293462), (79533293466, 79533293467), (79533293469, 79533293472), (79533293474, 79533293475), (85583858685, 85583858686), (85583858688, 85583858691), (85583858693, 85583858694), (85583858698, 85583858710), (85583858712, 85583858714), (85583858716, 165117152129), (165117152131, 165117152133), (165117152135, 165117152147), (165117152151, 165117152152), (165117152154, 165117152157), (165117152159, 165117152160)]
private noncomputable def V_r108 : PLift (RootS F_r108 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 2)] I_r108 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w121 : PLift ((goW PATS 3 F_r108 (pp F_r108) (ps F_r108) 45 0 I_r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r108 45 0 3 :=
  (runS hP V_r108.down c_w121.down (by decide) (by decide))

private noncomputable def F_r109 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 3)]
private noncomputable def I_r109 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3420018844514), (3420018844516, 3420018844518), (3420018844520, 3420018844532), (3420018844536, 3420018844537), (3420018844539, 3420018844542), (3420018844544, 3420018844545), (3680105923455, 3680105923456), (3680105923458, 3680105923461), (3680105923463, 3680105923464), (3680105923468, 3680105923480), (3680105923482, 3680105923484), (3680105923486, 7100124767969), (7100124767971, 7100124767973), (7100124767975, 7100124767987), (7100124767991, 7100124767992), (7100124767994, 7100124767997), (7100124767999, 7100124768000)]
private noncomputable def V_r109 : PLift (RootS F_r109 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 3)] I_r109 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w122 : PLift ((goW PATS 3 F_r109 (pp F_r109) (ps F_r109) 45 0 I_r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r109 45 0 3 :=
  (runS hP V_r109.down c_w122.down (by decide) (by decide))

private noncomputable def F_r110 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 4)]
private noncomputable def I_r110 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 147060897540524), (147060897540526, 147060897540528), (147060897540530, 147060897540542), (147060897540546, 147060897540547), (147060897540549, 147060897540552), (147060897540554, 147060897540555), (158244554708565, 158244554708566), (158244554708568, 158244554708571), (158244554708573, 158244554708574), (158244554708578, 158244554708590), (158244554708592, 158244554708594), (158244554708596, 305305452249089), (305305452249091, 305305452249093), (305305452249095, 305305452249107), (305305452249111, 305305452249112), (305305452249114, 305305452249117), (305305452249119, 305305452249120)]
private noncomputable def V_r110 : PLift (RootS F_r110 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 4)] I_r110 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w123 : PLift ((goW PATS 3 F_r110 (pp F_r110) (ps F_r110) 45 0 I_r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r110 45 0 3 :=
  (runS hP V_r110.down c_w123.down (by decide) (by decide))

private noncomputable def F_r111 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 5)]
private noncomputable def I_r111 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6323618681468954), (6323618681468956, 6323618681468958), (6323618681468960, 6323618681468972), (6323618681468976, 6323618681468977), (6323618681468979, 6323618681468982), (6323618681468984, 6323618681468985), (6804515852468295, 6804515852468296), (6804515852468298, 6804515852468301), (6804515852468303, 6804515852468304), (6804515852468308, 6804515852468320), (6804515852468322, 6804515852468324), (6804515852468326, 13128134533937249), (13128134533937251, 13128134533937253), (13128134533937255, 13128134533937267), (13128134533937271, 13128134533937272), (13128134533937274, 13128134533937277), (13128134533937279, 13128134533937280)]
private noncomputable def V_r111 : PLift (RootS F_r111 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 2), (43, 5)] I_r111 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w124 : PLift ((goW PATS 3 F_r111 (pp F_r111) (ps F_r111) 45 0 I_r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r111 45 0 3 :=
  (runS hP V_r111.down c_w124.down (by decide) (by decide))

private noncomputable def c_w125 : PLift ((goW PATS 4 F_r101 (pp F_r101) (ps F_r101) 45 0 I_r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r101 39 0 4 :=
  (ext_split (ext_split (runS hP V_r101.down c_w114.down (by decide) (by decide)) (ext_peel (fs := F_r101) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r101) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n101 hP, n102 hP, n103 hP, n104 hP, n105 hP]) (by decide))) (ext_split (ext_peel (fs := F_r101) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r101) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n106 hP, n107 hP, n108 hP, n109 hP, n110 hP]) (by decide)) (runS hP V_r101.down c_w125.down (by decide) (by decide))))

private noncomputable def F_r112 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 3)]
private noncomputable def I_r112 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1269183014), (1269183016, 1269183018), (1269183020, 1269183032), (1269183036, 1269183037), (1269183039, 1269183042), (1269183044, 1269183045), (1434883515, 1434883516), (1434883518, 1434883521), (1434883523, 1434883524), (1434883528, 1434883540), (1434883542, 1434883544), (1434883546, 2704066529), (2704066531, 2704066533), (2704066535, 2704066547), (2704066551, 2704066552), (2704066554, 2704066557), (2704066559, 2704066560)]
private noncomputable def V_r112 : PLift (RootS F_r112 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 3)] I_r112 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w126 : PLift ((goW PATS 4 F_r112 (pp F_r112) (ps F_r112) 39 43 I_r112 [[2179, 959, 1460, 1265, 960, 8, 3, 0]]).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w127 : PLift ((goW PATS 4 F_r112 (pp F_r112) (ps F_r112) 43 0 I_r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r112 39 0 4 :=
  (ext_split (runS hP V_r112.down c_w126.down (by decide) (by decide)) (runS hP V_r112.down c_w127.down (by decide) (by decide)))

private noncomputable def F_r113 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 4)]
private noncomputable def I_r113 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 39344762204), (39344762206, 39344762208), (39344762210, 39344762222), (39344762226, 39344762227), (39344762229, 39344762232), (39344762234, 39344762235), (44481388965, 44481388966), (44481388968, 44481388971), (44481388973, 44481388974), (44481388978, 44481388990), (44481388992, 44481388994), (44481388996, 83826151169), (83826151171, 83826151173), (83826151175, 83826151187), (83826151191, 83826151192), (83826151194, 83826151197), (83826151199, 83826151200)]
private noncomputable def V_r113 : PLift (RootS F_r113 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 4)] I_r113 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w128 : PLift ((goW PATS 4 F_r113 (pp F_r113) (ps F_r113) 39 43 I_r113 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w129 : PLift ((goW PATS 4 F_r113 (pp F_r113) (ps F_r113) 43 0 I_r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r113 39 0 4 :=
  (ext_split (runS hP V_r113.down c_w128.down (by decide) (by decide)) (runS hP V_r113.down c_w129.down (by decide) (by decide)))

private noncomputable def F_r114 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 5)]
private noncomputable def I_r114 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1219687717094), (1219687717096, 1219687717098), (1219687717100, 1219687717112), (1219687717116, 1219687717117), (1219687717119, 1219687717122), (1219687717124, 1219687717125), (1378923057915, 1378923057916), (1378923057918, 1378923057921), (1378923057923, 1378923057924), (1378923057928, 1378923057940), (1378923057942, 1378923057944), (1378923057946, 2598610775009), (2598610775011, 2598610775013), (2598610775015, 2598610775027), (2598610775031, 2598610775032), (2598610775034, 2598610775037), (2598610775039, 2598610775040)]
private noncomputable def V_r114 : PLift (RootS F_r114 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 5)] I_r114 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w130 : PLift ((goW PATS 4 F_r114 (pp F_r114) (ps F_r114) 39 0 I_r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r114 39 0 4 :=
  (runS hP V_r114.down c_w130.down (by decide) (by decide))

private noncomputable def F_r115 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 6)]
private noncomputable def I_r115 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 37810319318684), (37810319318686, 37810319318688), (37810319318690, 37810319318702), (37810319318706, 37810319318707), (37810319318709, 37810319318712), (37810319318714, 37810319318715), (42746614795365, 42746614795366), (42746614795368, 42746614795371), (42746614795373, 42746614795374), (42746614795378, 42746614795390), (42746614795392, 42746614795394), (42746614795396, 80556934114049), (80556934114051, 80556934114053), (80556934114055, 80556934114067), (80556934114071, 80556934114072), (80556934114074, 80556934114077), (80556934114079, 80556934114080)]
private noncomputable def V_r115 : PLift (RootS F_r115 [(3, 1), (5, 1), (13, 2), (19, 1), (31, 6)] I_r115 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w131 : PLift ((goW PATS 4 F_r115 (pp F_r115) (ps F_r115) 39 0 I_r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r115 39 0 4 :=
  (runS hP V_r115.down c_w131.down (by decide) (by decide))

private noncomputable def F_r116 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1)]
private noncomputable def I_r116 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 25178048), (25178050, 25178052), (25178054, 25178066), (25178070, 25178071), (25178073, 25178076), (25178078, 25178079), (28369185, 28369186), (28369188, 28369191), (28369193, 28369194), (28369198, 28369210), (28369212, 28369214), (28369216, 53547233), (53547235, 53547237), (53547239, 53547251), (53547255, 53547256), (53547258, 53547261), (53547263, 53547264)]
private noncomputable def V_r116 : PLift (RootS F_r116 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1)] I_r116 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w132 : PLift ((goW PATS 4 F_r116 (pp F_r116) (ps F_r116) 39 41 I_r116 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r117 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 1)]
private noncomputable def I_r117 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1085848472), (1085848474, 1085848476), (1085848478, 1085848490), (1085848494, 1085848495), (1085848497, 1085848500), (1085848502, 1085848503), (1163136585, 1163136586), (1163136588, 1163136591), (1163136593, 1163136594), (1163136598, 1163136610), (1163136612, 1163136614), (1163136616, 2248985057), (2248985059, 2248985061), (2248985063, 2248985075), (2248985079, 2248985080), (2248985082, 2248985085), (2248985087, 2248985088)]
private noncomputable def V_r117 : PLift (RootS F_r117 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 1)] I_r117 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w133 : PLift ((goW PATS 3 F_r117 (pp F_r117) (ps F_r117) 43 0 I_r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r117 43 0 3 :=
  (runS hP V_r117.down c_w133.down (by decide) (by decide))

private noncomputable def F_r118 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 2)]
private noncomputable def I_r118 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 44573335856), (44573335858, 44573335860), (44573335862, 44573335874), (44573335878, 44573335879), (44573335881, 44573335884), (44573335886, 44573335887), (47688599985, 47688599986), (47688599988, 47688599991), (47688599993, 47688599994), (47688599998, 47688600010), (47688600012, 47688600014), (47688600016, 92261935841), (92261935843, 92261935845), (92261935847, 92261935859), (92261935863, 92261935864), (92261935866, 92261935869), (92261935871, 92261935872)]
private noncomputable def V_r118 : PLift (RootS F_r118 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 2)] I_r118 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w134 : PLift ((goW PATS 3 F_r118 (pp F_r118) (ps F_r118) 43 0 I_r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r118 43 0 3 :=
  (runS hP V_r118.down c_w134.down (by decide) (by decide))

private noncomputable def F_r119 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 3)]
private noncomputable def I_r119 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1827560318600), (1827560318602, 1827560318604), (1827560318606, 1827560318618), (1827560318622, 1827560318623), (1827560318625, 1827560318628), (1827560318630, 1827560318631), (1955232599385, 1955232599386), (1955232599388, 1955232599391), (1955232599393, 1955232599394), (1955232599398, 1955232599410), (1955232599412, 1955232599414), (1955232599416, 3782792917985), (3782792917987, 3782792917989), (3782792917991, 3782792918003), (3782792918007, 3782792918008), (3782792918010, 3782792918013), (3782792918015, 3782792918016)]
private noncomputable def V_r119 : PLift (RootS F_r119 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 3)] I_r119 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w135 : PLift ((goW PATS 3 F_r119 (pp F_r119) (ps F_r119) 43 0 I_r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r119 43 0 3 :=
  (runS hP V_r119.down c_w135.down (by decide) (by decide))

private noncomputable def F_r120 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 4)]
private noncomputable def I_r120 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 74930026611104), (74930026611106, 74930026611108), (74930026611110, 74930026611122), (74930026611126, 74930026611127), (74930026611129, 74930026611132), (74930026611134, 74930026611135), (80164536574785, 80164536574786), (80164536574788, 80164536574791), (80164536574793, 80164536574794), (80164536574798, 80164536574810), (80164536574812, 80164536574814), (80164536574816, 155094563185889), (155094563185891, 155094563185893), (155094563185895, 155094563185907), (155094563185911, 155094563185912), (155094563185914, 155094563185917), (155094563185919, 155094563185920)]
private noncomputable def V_r120 : PLift (RootS F_r120 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 4)] I_r120 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w136 : PLift ((goW PATS 3 F_r120 (pp F_r120) (ps F_r120) 43 0 I_r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r120 43 0 3 :=
  (runS hP V_r120.down c_w136.down (by decide) (by decide))

private noncomputable def F_r121 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 5)]
private noncomputable def I_r121 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3072131144603768), (3072131144603770, 3072131144603772), (3072131144603774, 3072131144603786), (3072131144603790, 3072131144603791), (3072131144603793, 3072131144603796), (3072131144603798, 3072131144603799), (3286745999566185, 3286745999566186), (3286745999566188, 3286745999566191), (3286745999566193, 3286745999566194), (3286745999566198, 3286745999566210), (3286745999566212, 3286745999566214), (3286745999566216, 6358877144169953), (6358877144169955, 6358877144169957), (6358877144169959, 6358877144169971), (6358877144169975, 6358877144169976), (6358877144169978, 6358877144169981), (6358877144169983, 6358877144169984)]
private noncomputable def V_r121 : PLift (RootS F_r121 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (41, 5)] I_r121 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w137 : PLift ((goW PATS 3 F_r121 (pp F_r121) (ps F_r121) 43 0 I_r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r121 43 0 3 :=
  (runS hP V_r121.down c_w137.down (by decide) (by decide))

private noncomputable def F_r122 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 1)]
private noncomputable def I_r122 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1136204630), (1136204632, 1136204634), (1136204636, 1136204648), (1136204652, 1136204653), (1136204655, 1136204658), (1136204660, 1136204661), (1219874955, 1219874956), (1219874958, 1219874961), (1219874963, 1219874964), (1219874968, 1219874980), (1219874982, 1219874984), (1219874986, 2356079585), (2356079587, 2356079589), (2356079591, 2356079603), (2356079607, 2356079608), (2356079610, 2356079613), (2356079615, 2356079616)]
private noncomputable def V_r122 : PLift (RootS F_r122 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 1)] I_r122 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w138 : PLift ((goW PATS 3 F_r122 (pp F_r122) (ps F_r122) 45 0 I_r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r122 45 0 3 :=
  (runS hP V_r122.down c_w138.down (by decide) (by decide))

private noncomputable def F_r123 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 2)]
private noncomputable def I_r123 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 48910347656), (48910347658, 48910347660), (48910347662, 48910347674), (48910347678, 48910347679), (48910347681, 48910347684), (48910347686, 48910347687), (52454623065, 52454623066), (52454623068, 52454623071), (52454623073, 52454623074), (52454623078, 52454623090), (52454623092, 52454623094), (52454623096, 101364970721), (101364970723, 101364970725), (101364970727, 101364970739), (101364970743, 101364970744), (101364970746, 101364970749), (101364970751, 101364970752)]
private noncomputable def V_r123 : PLift (RootS F_r123 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 2)] I_r123 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w139 : PLift ((goW PATS 3 F_r123 (pp F_r123) (ps F_r123) 45 0 I_r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r123 45 0 3 :=
  (runS hP V_r123.down c_w139.down (by decide) (by decide))

private noncomputable def F_r124 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 3)]
private noncomputable def I_r124 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2103198497774), (2103198497776, 2103198497778), (2103198497780, 2103198497792), (2103198497796, 2103198497797), (2103198497799, 2103198497802), (2103198497804, 2103198497805), (2255548791795, 2255548791796), (2255548791798, 2255548791801), (2255548791803, 2255548791804), (2255548791808, 2255548791820), (2255548791822, 2255548791824), (2255548791826, 4358747289569), (4358747289571, 4358747289573), (4358747289575, 4358747289587), (4358747289591, 4358747289592), (4358747289594, 4358747289597), (4358747289599, 4358747289600)]
private noncomputable def V_r124 : PLift (RootS F_r124 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 3)] I_r124 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w140 : PLift ((goW PATS 3 F_r124 (pp F_r124) (ps F_r124) 45 0 I_r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r124 45 0 3 :=
  (runS hP V_r124.down c_w140.down (by decide) (by decide))

private noncomputable def F_r125 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 4)]
private noncomputable def I_r125 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 90437588952848), (90437588952850, 90437588952852), (90437588952854, 90437588952866), (90437588952870, 90437588952871), (90437588952873, 90437588952876), (90437588952878, 90437588952879), (96988598047185, 96988598047186), (96988598047188, 96988598047191), (96988598047193, 96988598047194), (96988598047198, 96988598047210), (96988598047212, 96988598047214), (96988598047216, 187426187000033), (187426187000035, 187426187000037), (187426187000039, 187426187000051), (187426187000055, 187426187000056), (187426187000058, 187426187000061), (187426187000063, 187426187000064)]
private noncomputable def V_r125 : PLift (RootS F_r125 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 4)] I_r125 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w141 : PLift ((goW PATS 3 F_r125 (pp F_r125) (ps F_r125) 45 0 I_r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r125 45 0 3 :=
  (runS hP V_r125.down c_w141.down (by decide) (by decide))

private noncomputable def F_r126 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 5)]
private noncomputable def I_r126 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3888816378521030), (3888816378521032, 3888816378521034), (3888816378521036, 3888816378521048), (3888816378521052, 3888816378521053), (3888816378521055, 3888816378521058), (3888816378521060, 3888816378521061), (4170509716028955, 4170509716028956), (4170509716028958, 4170509716028961), (4170509716028963, 4170509716028964), (4170509716028968, 4170509716028980), (4170509716028982, 4170509716028984), (4170509716028986, 8059326094549985), (8059326094549987, 8059326094549989), (8059326094549991, 8059326094550003), (8059326094550007, 8059326094550008), (8059326094550010, 8059326094550013), (8059326094550015, 8059326094550016)]
private noncomputable def V_r126 : PLift (RootS F_r126 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 1), (43, 5)] I_r126 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w142 : PLift ((goW PATS 3 F_r126 (pp F_r126) (ps F_r126) 45 0 I_r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r126 45 0 3 :=
  (runS hP V_r126.down c_w142.down (by decide) (by decide))

private noncomputable def c_w143 : PLift ((goW PATS 4 F_r116 (pp F_r116) (ps F_r116) 45 0 I_r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r116 39 0 4 :=
  (ext_split (ext_split (runS hP V_r116.down c_w132.down (by decide) (by decide)) (ext_peel (fs := F_r116) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r116) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n116 hP, n117 hP, n118 hP, n119 hP, n120 hP]) (by decide))) (ext_split (ext_peel (fs := F_r116) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r116) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n121 hP, n122 hP, n123 hP, n124 hP, n125 hP]) (by decide)) (runS hP V_r116.down c_w143.down (by decide) (by decide))))

private noncomputable def F_r127 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2)]
private noncomputable def I_r127 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 782193770), (782193772, 782193774), (782193776, 782193788), (782193792, 782193793), (782193795, 782193798), (782193800, 782193801), (879444735, 879444736), (879444738, 879444741), (879444743, 879444744), (879444748, 879444760), (879444762, 879444764), (879444766, 1661638505), (1661638507, 1661638509), (1661638511, 1661638523), (1661638527, 1661638528), (1661638530, 1661638533), (1661638535, 1661638536)]
private noncomputable def V_r127 : PLift (RootS F_r127 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2)] I_r127 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w144 : PLift ((goW PATS 4 F_r127 (pp F_r127) (ps F_r127) 39 41 I_r127 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r128 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 1)]
private noncomputable def I_r128 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 33731584346), (33731584348, 33731584350), (33731584352, 33731584364), (33731584368, 33731584369), (33731584371, 33731584374), (33731584376, 33731584377), (36057234135, 36057234136), (36057234138, 36057234141), (36057234143, 36057234144), (36057234148, 36057234160), (36057234162, 36057234164), (36057234166, 69788818481), (69788818483, 69788818485), (69788818487, 69788818499), (69788818503, 69788818504), (69788818506, 69788818509), (69788818511, 69788818512)]
private noncomputable def V_r128 : PLift (RootS F_r128 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 1)] I_r128 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w145 : PLift ((goW PATS 3 F_r128 (pp F_r128) (ps F_r128) 43 0 I_r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r128 43 0 3 :=
  (runS hP V_r128.down c_w145.down (by decide) (by decide))

private noncomputable def F_r129 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 2)]
private noncomputable def I_r129 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1384656597962), (1384656597964, 1384656597966), (1384656597968, 1384656597980), (1384656597984, 1384656597985), (1384656597987, 1384656597990), (1384656597992, 1384656597993), (1478346599535, 1478346599536), (1478346599538, 1478346599541), (1478346599543, 1478346599544), (1478346599548, 1478346599560), (1478346599562, 1478346599564), (1478346599566, 2863003197497), (2863003197499, 2863003197501), (2863003197503, 2863003197515), (2863003197519, 2863003197520), (2863003197522, 2863003197525), (2863003197527, 2863003197528)]
private noncomputable def V_r129 : PLift (RootS F_r129 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 2)] I_r129 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w146 : PLift ((goW PATS 3 F_r129 (pp F_r129) (ps F_r129) 43 0 I_r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r129 43 0 3 :=
  (runS hP V_r129.down c_w146.down (by decide) (by decide))

private noncomputable def F_r130 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 3)]
private noncomputable def I_r130 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 56772582156218), (56772582156220, 56772582156222), (56772582156224, 56772582156236), (56772582156240, 56772582156241), (56772582156243, 56772582156246), (56772582156248, 56772582156249), (60612210580935, 60612210580936), (60612210580938, 60612210580941), (60612210580943, 60612210580944), (60612210580948, 60612210580960), (60612210580962, 60612210580964), (60612210580966, 117384792737153), (117384792737155, 117384792737157), (117384792737159, 117384792737171), (117384792737175, 117384792737176), (117384792737178, 117384792737181), (117384792737183, 117384792737184)]
private noncomputable def V_r130 : PLift (RootS F_r130 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 3)] I_r130 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w147 : PLift ((goW PATS 3 F_r130 (pp F_r130) (ps F_r130) 43 0 I_r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r130 43 0 3 :=
  (runS hP V_r130.down c_w147.down (by decide) (by decide))

private noncomputable def F_r131 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 4)]
private noncomputable def I_r131 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 56772582156218), (56772582156220, 56772582156222), (56772582156224, 56772582156236), (56772582156240, 56772582156241), (56772582156243, 56772582156246), (56772582156248, 56772582156249), (60612210580935, 60612210580936), (60612210580938, 60612210580941), (60612210580943, 60612210580944), (60612210580948, 60612210580960), (60612210580962, 60612210580964), (60612210580966, 117384792737153), (117384792737155, 117384792737157), (117384792737159, 117384792737171), (117384792737175, 117384792737176), (117384792737178, 117384792737181), (117384792737183, 117384792737184)]
private noncomputable def V_r131 : PLift (RootS F_r131 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (41, 3)] I_r131 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w148 : PLift ((goW PATS 3 F_r131 (pp F_r131) (ps F_r131) 43 0 I_r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r131 43 0 3 :=
  (runS hP V_r131.down c_w148.down (by decide) (by decide))

private noncomputable def F_r132 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 1)]
private noncomputable def I_r132 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 35295971948), (35295971950, 35295971952), (35295971954, 35295971966), (35295971970, 35295971971), (35295971973, 35295971976), (35295971978, 35295971979), (37816123605, 37816123606), (37816123608, 37816123611), (37816123613, 37816123614), (37816123618, 37816123630), (37816123632, 37816123634), (37816123636, 73112095553), (73112095555, 73112095557), (73112095559, 73112095571), (73112095575, 73112095576), (73112095578, 73112095581), (73112095583, 73112095584)]
private noncomputable def V_r132 : PLift (RootS F_r132 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 1)] I_r132 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w149 : PLift ((goW PATS 3 F_r132 (pp F_r132) (ps F_r132) 45 0 I_r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r132 45 0 3 :=
  (runS hP V_r132.down c_w149.down (by decide) (by decide))

private noncomputable def F_r133 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 2)]
private noncomputable def I_r133 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1519388433602), (1519388433604, 1519388433606), (1519388433608, 1519388433620), (1519388433624, 1519388433625), (1519388433627, 1519388433630), (1519388433632, 1519388433633), (1626093315015, 1626093315016), (1626093315018, 1626093315021), (1626093315023, 1626093315024), (1626093315028, 1626093315040), (1626093315042, 1626093315044), (1626093315046, 3145481748617), (3145481748619, 3145481748621), (3145481748623, 3145481748635), (3145481748639, 3145481748640), (3145481748642, 3145481748645), (3145481748647, 3145481748648)]
private noncomputable def V_r133 : PLift (RootS F_r133 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 2)] I_r133 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w150 : PLift ((goW PATS 3 F_r133 (pp F_r133) (ps F_r133) 45 0 I_r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r133 45 0 3 :=
  (runS hP V_r133.down c_w150.down (by decide) (by decide))

private noncomputable def F_r134 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 3)]
private noncomputable def I_r134 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 65335364284724), (65335364284726, 65335364284728), (65335364284730, 65335364284742), (65335364284746, 65335364284747), (65335364284749, 65335364284752), (65335364284754, 65335364284755), (69922012545645, 69922012545646), (69922012545648, 69922012545651), (69922012545653, 69922012545654), (69922012545658, 69922012545670), (69922012545672, 69922012545674), (69922012545676, 135257376830369), (135257376830371, 135257376830373), (135257376830375, 135257376830387), (135257376830391, 135257376830392), (135257376830394, 135257376830397), (135257376830399, 135257376830400)]
private noncomputable def V_r134 : PLift (RootS F_r134 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 3)] I_r134 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w151 : PLift ((goW PATS 3 F_r134 (pp F_r134) (ps F_r134) 45 0 I_r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r134 45 0 3 :=
  (runS hP V_r134.down c_w151.down (by decide) (by decide))

private noncomputable def F_r135 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 4)]
private noncomputable def I_r135 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 65335364284724), (65335364284726, 65335364284728), (65335364284730, 65335364284742), (65335364284746, 65335364284747), (65335364284749, 65335364284752), (65335364284754, 65335364284755), (69922012545645, 69922012545646), (69922012545648, 69922012545651), (69922012545653, 69922012545654), (69922012545658, 69922012545670), (69922012545672, 69922012545674), (69922012545676, 135257376830369), (135257376830371, 135257376830373), (135257376830375, 135257376830387), (135257376830391, 135257376830392), (135257376830394, 135257376830397), (135257376830399, 135257376830400)]
private noncomputable def V_r135 : PLift (RootS F_r135 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 2), (43, 3)] I_r135 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w152 : PLift ((goW PATS 3 F_r135 (pp F_r135) (ps F_r135) 45 0 I_r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r135 45 0 3 :=
  (runS hP V_r135.down c_w152.down (by decide) (by decide))

private noncomputable def c_w153 : PLift ((goW PATS 4 F_r127 (pp F_r127) (ps F_r127) 45 0 I_r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r127 39 0 4 :=
  (ext_split (ext_split (runS hP V_r127.down c_w144.down (by decide) (by decide)) (ext_peel (fs := F_r127) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r127) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n127 hP, n128 hP, n129 hP, n130 hP]) (by decide))) (ext_split (ext_peel (fs := F_r127) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r127) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n131 hP, n132 hP, n133 hP, n134 hP]) (by decide)) (runS hP V_r127.down c_w153.down (by decide) (by decide))))

private noncomputable def F_r136 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 3)]
private noncomputable def I_r136 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 24249681152), (24249681154, 24249681156), (24249681158, 24249681170), (24249681174, 24249681175), (24249681177, 24249681180), (24249681182, 24249681183), (27262786785, 27262786786), (27262786788, 27262786791), (27262786793, 27262786794), (27262786798, 27262786810), (27262786812, 27262786814), (27262786816, 51512467937), (51512467939, 51512467941), (51512467943, 51512467955), (51512467959, 51512467960), (51512467962, 51512467965), (51512467967, 51512467968)]
private noncomputable def V_r136 : PLift (RootS F_r136 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 3)] I_r136 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w154 : PLift ((goW PATS 4 F_r136 (pp F_r136) (ps F_r136) 39 43 I_r136 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w155 : PLift ((goW PATS 4 F_r136 (pp F_r136) (ps F_r136) 43 0 I_r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r136 39 0 4 :=
  (ext_split (runS hP V_r136.down c_w154.down (by decide) (by decide)) (runS hP V_r136.down c_w155.down (by decide) (by decide)))

private noncomputable def F_r137 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 4)]
private noncomputable def I_r137 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 751741789994), (751741789996, 751741789998), (751741790000, 751741790012), (751741790016, 751741790017), (751741790019, 751741790022), (751741790024, 751741790025), (845146390335, 845146390336), (845146390338, 845146390341), (845146390343, 845146390344), (845146390348, 845146390360), (845146390362, 845146390364), (845146390366, 1596888180329), (1596888180331, 1596888180333), (1596888180335, 1596888180347), (1596888180351, 1596888180352), (1596888180354, 1596888180357), (1596888180359, 1596888180360)]
private noncomputable def V_r137 : PLift (RootS F_r137 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 4)] I_r137 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w156 : PLift ((goW PATS 4 F_r137 (pp F_r137) (ps F_r137) 39 0 I_r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r137 39 0 4 :=
  (runS hP V_r137.down c_w156.down (by decide) (by decide))

private noncomputable def F_r138 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 5)]
private noncomputable def I_r138 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 23303997164096), (23303997164098, 23303997164100), (23303997164102, 23303997164114), (23303997164118, 23303997164119), (23303997164121, 23303997164124), (23303997164126, 23303997164127), (26199538100385, 26199538100386), (26199538100388, 26199538100391), (26199538100393, 26199538100394), (26199538100398, 26199538100410), (26199538100412, 26199538100414), (26199538100416, 49503535264481), (49503535264483, 49503535264485), (49503535264487, 49503535264499), (49503535264503, 49503535264504), (49503535264506, 49503535264509), (49503535264511, 49503535264512)]
private noncomputable def V_r138 : PLift (RootS F_r138 [(3, 1), (5, 1), (13, 2), (19, 2), (31, 5)] I_r138 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w157 : PLift ((goW PATS 4 F_r138 (pp F_r138) (ps F_r138) 39 0 I_r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r138 39 0 4 :=
  (runS hP V_r138.down c_w157.down (by decide) (by decide))

private noncomputable def F_r139 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1)]
private noncomputable def I_r139 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 478524014), (478524016, 478524018), (478524020, 478524032), (478524036, 478524037), (478524039, 478524042), (478524044, 478524045), (539014515, 539014516), (539014518, 539014521), (539014523, 539014524), (539014528, 539014540), (539014542, 539014544), (539014546, 1017538529), (1017538531, 1017538533), (1017538535, 1017538547), (1017538551, 1017538552), (1017538554, 1017538557), (1017538559, 1017538560)]
private noncomputable def V_r139 : PLift (RootS F_r139 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1)] I_r139 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w158 : PLift ((goW PATS 4 F_r139 (pp F_r139) (ps F_r139) 39 41 I_r139 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r140 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 1)]
private noncomputable def I_r140 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 20637024374), (20637024376, 20637024378), (20637024380, 20637024392), (20637024396, 20637024397), (20637024399, 20637024402), (20637024404, 20637024405), (22099595115, 22099595116), (22099595118, 22099595121), (22099595123, 22099595124), (22099595128, 22099595140), (22099595142, 22099595144), (22099595146, 42736619489), (42736619491, 42736619493), (42736619495, 42736619507), (42736619511, 42736619512), (42736619514, 42736619517), (42736619519, 42736619520)]
private noncomputable def V_r140 : PLift (RootS F_r140 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 1)] I_r140 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w159 : PLift ((goW PATS 3 F_r140 (pp F_r140) (ps F_r140) 43 0 I_r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r140 43 0 3 :=
  (runS hP V_r140.down c_w159.down (by decide) (by decide))

private noncomputable def F_r141 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 2)]
private noncomputable def I_r141 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 847135539134), (847135539136, 847135539138), (847135539140, 847135539152), (847135539156, 847135539157), (847135539159, 847135539162), (847135539164, 847135539165), (906083399715, 906083399716), (906083399718, 906083399721), (906083399723, 906083399724), (906083399728, 906083399740), (906083399742, 906083399744), (906083399746, 1753218938849), (1753218938851, 1753218938853), (1753218938855, 1753218938867), (1753218938871, 1753218938872), (1753218938874, 1753218938877), (1753218938879, 1753218938880)]
private noncomputable def V_r141 : PLift (RootS F_r141 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 2)] I_r141 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w160 : PLift ((goW PATS 3 F_r141 (pp F_r141) (ps F_r141) 43 0 I_r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r141 43 0 3 :=
  (runS hP V_r141.down c_w160.down (by decide) (by decide))

private noncomputable def F_r142 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 3)]
private noncomputable def I_r142 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 34733574644294), (34733574644296, 34733574644298), (34733574644300, 34733574644312), (34733574644316, 34733574644317), (34733574644319, 34733574644322), (34733574644324, 34733574644325), (37149419388315, 37149419388316), (37149419388318, 37149419388321), (37149419388323, 37149419388324), (37149419388328, 37149419388340), (37149419388342, 37149419388344), (37149419388346, 71882994032609), (71882994032611, 71882994032613), (71882994032615, 71882994032627), (71882994032631, 71882994032632), (71882994032634, 71882994032637), (71882994032639, 71882994032640)]
private noncomputable def V_r142 : PLift (RootS F_r142 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 3)] I_r142 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w161 : PLift ((goW PATS 3 F_r142 (pp F_r142) (ps F_r142) 43 0 I_r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r142 43 0 3 :=
  (runS hP V_r142.down c_w161.down (by decide) (by decide))

private noncomputable def F_r143 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 4)]
private noncomputable def I_r143 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 34733574644294), (34733574644296, 34733574644298), (34733574644300, 34733574644312), (34733574644316, 34733574644317), (34733574644319, 34733574644322), (34733574644324, 34733574644325), (37149419388315, 37149419388316), (37149419388318, 37149419388321), (37149419388323, 37149419388324), (37149419388328, 37149419388340), (37149419388342, 37149419388344), (37149419388346, 71882994032609), (71882994032611, 71882994032613), (71882994032615, 71882994032627), (71882994032631, 71882994032632), (71882994032634, 71882994032637), (71882994032639, 71882994032640)]
private noncomputable def V_r143 : PLift (RootS F_r143 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (41, 3)] I_r143 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w162 : PLift ((goW PATS 3 F_r143 (pp F_r143) (ps F_r143) 43 0 I_r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r143 43 0 3 :=
  (runS hP V_r143.down c_w162.down (by decide) (by decide))

private noncomputable def F_r144 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 1)]
private noncomputable def I_r144 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 21594072464), (21594072466, 21594072468), (21594072470, 21594072482), (21594072486, 21594072487), (21594072489, 21594072492), (21594072494, 21594072495), (23177624145, 23177624146), (23177624148, 23177624151), (23177624153, 23177624154), (23177624158, 23177624170), (23177624172, 23177624174), (23177624176, 44771696609), (44771696611, 44771696613), (44771696615, 44771696627), (44771696631, 44771696632), (44771696634, 44771696637), (44771696639, 44771696640)]
private noncomputable def V_r144 : PLift (RootS F_r144 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 1)] I_r144 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w163 : PLift ((goW PATS 3 F_r144 (pp F_r144) (ps F_r144) 45 0 I_r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r144 45 0 3 :=
  (runS hP V_r144.down c_w163.down (by decide) (by decide))

private noncomputable def F_r145 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 2)]
private noncomputable def I_r145 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 929562655814), (929562655816, 929562655818), (929562655820, 929562655832), (929562655836, 929562655837), (929562655839, 929562655842), (929562655844, 929562655845), (996637838235, 996637838236), (996637838238, 996637838241), (996637838243, 996637838244), (996637838248, 996637838260), (996637838262, 996637838264), (996637838266, 1926200494049), (1926200494051, 1926200494053), (1926200494055, 1926200494067), (1926200494071, 1926200494072), (1926200494074, 1926200494077), (1926200494079, 1926200494080)]
private noncomputable def V_r145 : PLift (RootS F_r145 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 2)] I_r145 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w164 : PLift ((goW PATS 3 F_r145 (pp F_r145) (ps F_r145) 45 0 I_r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r145 45 0 3 :=
  (runS hP V_r145.down c_w164.down (by decide) (by decide))

private noncomputable def F_r146 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 3)]
private noncomputable def I_r146 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 39972211739864), (39972211739866, 39972211739868), (39972211739870, 39972211739882), (39972211739886, 39972211739887), (39972211739889, 39972211739892), (39972211739894, 39972211739895), (42855427044105, 42855427044106), (42855427044108, 42855427044111), (42855427044113, 42855427044114), (42855427044118, 42855427044130), (42855427044132, 42855427044134), (42855427044136, 82827638783969), (82827638783971, 82827638783973), (82827638783975, 82827638783987), (82827638783991, 82827638783992), (82827638783994, 82827638783997), (82827638783999, 82827638784000)]
private noncomputable def V_r146 : PLift (RootS F_r146 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 3)] I_r146 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w165 : PLift ((goW PATS 3 F_r146 (pp F_r146) (ps F_r146) 45 0 I_r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r146 45 0 3 :=
  (runS hP V_r146.down c_w165.down (by decide) (by decide))

private noncomputable def F_r147 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 4)]
private noncomputable def I_r147 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 39972211739864), (39972211739866, 39972211739868), (39972211739870, 39972211739882), (39972211739886, 39972211739887), (39972211739889, 39972211739892), (39972211739894, 39972211739895), (42855427044105, 42855427044106), (42855427044108, 42855427044111), (42855427044113, 42855427044114), (42855427044118, 42855427044130), (42855427044132, 42855427044134), (42855427044136, 82827638783969), (82827638783971, 82827638783973), (82827638783975, 82827638783987), (82827638783991, 82827638783992), (82827638783994, 82827638783997), (82827638783999, 82827638784000)]
private noncomputable def V_r147 : PLift (RootS F_r147 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 1), (43, 3)] I_r147 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w166 : PLift ((goW PATS 3 F_r147 (pp F_r147) (ps F_r147) 45 0 I_r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r147 45 0 3 :=
  (runS hP V_r147.down c_w166.down (by decide) (by decide))

private noncomputable def c_w167 : PLift ((goW PATS 4 F_r139 (pp F_r139) (ps F_r139) 45 0 I_r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r139 39 0 4 :=
  (ext_split (ext_split (runS hP V_r139.down c_w158.down (by decide) (by decide)) (ext_peel (fs := F_r139) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r139) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n139 hP, n140 hP, n141 hP, n142 hP]) (by decide))) (ext_split (ext_peel (fs := F_r139) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r139) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n143 hP, n144 hP, n145 hP, n146 hP]) (by decide)) (runS hP V_r139.down c_w167.down (by decide) (by decide))))

private noncomputable def F_r148 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 2)]
private noncomputable def I_r148 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 14866043444), (14866043446, 14866043448), (14866043450, 14866043462), (14866043466, 14866043467), (14866043469, 14866043472), (14866043474, 14866043475), (16709449965, 16709449966), (16709449968, 16709449971), (16709449973, 16709449974), (16709449978, 16709449990), (16709449992, 16709449994), (16709449996, 31575493409), (31575493411, 31575493413), (31575493415, 31575493427), (31575493431, 31575493432), (31575493434, 31575493437), (31575493439, 31575493440)]
private noncomputable def V_r148 : PLift (RootS F_r148 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 2)] I_r148 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w168 : PLift ((goW PATS 4 F_r148 (pp F_r148) (ps F_r148) 39 43 I_r148 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w169 : PLift ((goW PATS 4 F_r148 (pp F_r148) (ps F_r148) 43 0 I_r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r148 39 0 4 :=
  (ext_split (runS hP V_r148.down c_w168.down (by decide) (by decide)) (runS hP V_r148.down c_w169.down (by decide) (by decide)))

private noncomputable def F_r149 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 3)]
private noncomputable def I_r149 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 460879145774), (460879145776, 460879145778), (460879145780, 460879145792), (460879145796, 460879145797), (460879145799, 460879145802), (460879145804, 460879145805), (517992948915, 517992948916), (517992948918, 517992948921), (517992948923, 517992948924), (517992948928, 517992948940), (517992948942, 517992948944), (517992948946, 978872094689), (978872094691, 978872094693), (978872094695, 978872094707), (978872094711, 978872094712), (978872094714, 978872094717), (978872094719, 978872094720)]
private noncomputable def V_r149 : PLift (RootS F_r149 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 3)] I_r149 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w170 : PLift ((goW PATS 4 F_r149 (pp F_r149) (ps F_r149) 39 0 I_r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r149 39 0 4 :=
  (runS hP V_r149.down c_w170.down (by decide) (by decide))

private noncomputable def F_r150 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 4)]
private noncomputable def I_r150 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 14287285318004), (14287285318006, 14287285318008), (14287285318010, 14287285318022), (14287285318026, 14287285318027), (14287285318029, 14287285318032), (14287285318034, 14287285318035), (16057781416365, 16057781416366), (16057781416368, 16057781416371), (16057781416373, 16057781416374), (16057781416378, 16057781416390), (16057781416392, 16057781416394), (16057781416396, 30345066734369), (30345066734371, 30345066734373), (30345066734375, 30345066734387), (30345066734391, 30345066734392), (30345066734394, 30345066734397), (30345066734399, 30345066734400)]
private noncomputable def V_r150 : PLift (RootS F_r150 [(3, 1), (5, 1), (13, 2), (19, 3), (31, 4)] I_r150 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w171 : PLift ((goW PATS 4 F_r150 (pp F_r150) (ps F_r150) 39 0 I_r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r150 39 0 4 :=
  (runS hP V_r150.down c_w171.down (by decide) (by decide))

private noncomputable def F_r151 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 4), (31, 1)]
private noncomputable def I_r151 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9092097368), (9092097370, 9092097372), (9092097374, 9092097386), (9092097390, 9092097391), (9092097393, 9092097396), (9092097398, 9092097399), (10241275785, 10241275786), (10241275788, 10241275791), (10241275793, 10241275794), (10241275798, 10241275810), (10241275812, 10241275814), (10241275816, 19333373153), (19333373155, 19333373157), (19333373159, 19333373171), (19333373175, 19333373176), (19333373178, 19333373181), (19333373183, 19333373184)]
private noncomputable def V_r151 : PLift (RootS F_r151 [(3, 1), (5, 1), (13, 2), (19, 4), (31, 1)] I_r151 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w172 : PLift ((goW PATS 4 F_r151 (pp F_r151) (ps F_r151) 39 43 I_r151 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w173 : PLift ((goW PATS 4 F_r151 (pp F_r151) (ps F_r151) 43 0 I_r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r151 39 0 4 :=
  (ext_split (runS hP V_r151.down c_w172.down (by decide) (by decide)) (runS hP V_r151.down c_w173.down (by decide) (by decide)))

private noncomputable def F_r152 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 4), (31, 2)]
private noncomputable def I_r152 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 282459187250), (282459187252, 282459187254), (282459187256, 282459187268), (282459187272, 282459187273), (282459187275, 282459187278), (282459187280, 282459187281), (317479549335, 317479549336), (317479549338, 317479549341), (317479549343, 317479549344), (317479549348, 317479549360), (317479549362, 317479549364), (317479549366, 599938736585), (599938736587, 599938736589), (599938736591, 599938736603), (599938736607, 599938736608), (599938736610, 599938736613), (599938736615, 599938736616)]
private noncomputable def V_r152 : PLift (RootS F_r152 [(3, 1), (5, 1), (13, 2), (19, 4), (31, 2)] I_r152 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w174 : PLift ((goW PATS 4 F_r152 (pp F_r152) (ps F_r152) 39 0 I_r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r152 39 0 4 :=
  (runS hP V_r152.down c_w174.down (by decide) (by decide))

private noncomputable def F_r153 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 4), (31, 3)]
private noncomputable def I_r153 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 8756838973592), (8756838973594, 8756838973596), (8756838973598, 8756838973610), (8756838973614, 8756838973615), (8756838973617, 8756838973620), (8756838973622, 8756838973623), (9841866029385, 9841866029386), (9841866029388, 9841866029391), (9841866029393, 9841866029394), (9841866029398, 9841866029410), (9841866029412, 9841866029414), (9841866029416, 18598705002977), (18598705002979, 18598705002981), (18598705002983, 18598705002995), (18598705002999, 18598705003000), (18598705003002, 18598705003005), (18598705003007, 18598705003008)]
private noncomputable def V_r153 : PLift (RootS F_r153 [(3, 1), (5, 1), (13, 2), (19, 4), (31, 3)] I_r153 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w175 : PLift ((goW PATS 4 F_r153 (pp F_r153) (ps F_r153) 39 0 I_r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r153 39 0 4 :=
  (runS hP V_r153.down c_w175.down (by decide) (by decide))

private noncomputable def F_r154 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 4), (31, 4)]
private noncomputable def I_r154 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 271462612350194), (271462612350196, 271462612350198), (271462612350200, 271462612350212), (271462612350216, 271462612350217), (271462612350219, 271462612350222), (271462612350224, 271462612350225), (305097846910935, 305097846910936), (305097846910938, 305097846910941), (305097846910943, 305097846910944), (305097846910948, 305097846910960), (305097846910962, 305097846910964), (305097846910966, 576560459261129), (576560459261131, 576560459261133), (576560459261135, 576560459261147), (576560459261151, 576560459261152), (576560459261154, 576560459261157), (576560459261159, 576560459261160)]
private noncomputable def V_r154 : PLift (RootS F_r154 [(3, 1), (5, 1), (13, 2), (19, 4), (31, 4)] I_r154 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w176 : PLift ((goW PATS 4 F_r154 (pp F_r154) (ps F_r154) 39 0 I_r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r154 39 0 4 :=
  (runS hP V_r154.down c_w176.down (by decide) (by decide))

private noncomputable def F_r155 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 5), (31, 1)]
private noncomputable def I_r155 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 172749991094), (172749991096, 172749991098), (172749991100, 172749991112), (172749991116, 172749991117), (172749991119, 172749991122), (172749991124, 172749991125), (194584239915, 194584239916), (194584239918, 194584239921), (194584239923, 194584239924), (194584239928, 194584239940), (194584239942, 194584239944), (194584239946, 367334231009), (367334231011, 367334231013), (367334231015, 367334231027), (367334231031, 367334231032), (367334231034, 367334231037), (367334231039, 367334231040)]
private noncomputable def V_r155 : PLift (RootS F_r155 [(3, 1), (5, 1), (13, 2), (19, 5), (31, 1)] I_r155 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w177 : PLift ((goW PATS 4 F_r155 (pp F_r155) (ps F_r155) 39 0 I_r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r155 39 0 4 :=
  (runS hP V_r155.down c_w177.down (by decide) (by decide))

private noncomputable def F_r156 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 5), (31, 2)]
private noncomputable def I_r156 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 5366728919564), (5366728919566, 5366728919568), (5366728919570, 5366728919582), (5366728919586, 5366728919587), (5366728919589, 5366728919592), (5366728919594, 5366728919595), (6032111437365, 6032111437366), (6032111437368, 6032111437371), (6032111437373, 6032111437374), (6032111437378, 6032111437390), (6032111437392, 6032111437394), (6032111437396, 11398840356929), (11398840356931, 11398840356933), (11398840356935, 11398840356947), (11398840356951, 11398840356952), (11398840356954, 11398840356957), (11398840356959, 11398840356960)]
private noncomputable def V_r156 : PLift (RootS F_r156 [(3, 1), (5, 1), (13, 2), (19, 5), (31, 2)] I_r156 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w178 : PLift ((goW PATS 4 F_r156 (pp F_r156) (ps F_r156) 39 0 I_r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r156 39 0 4 :=
  (runS hP V_r156.down c_w178.down (by decide) (by decide))

private noncomputable def F_r157 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 5), (31, 3)]
private noncomputable def I_r157 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 166380075702134), (166380075702136, 166380075702138), (166380075702140, 166380075702152), (166380075702156, 166380075702157), (166380075702159, 166380075702162), (166380075702164, 166380075702165), (186995454558315, 186995454558316), (186995454558318, 186995454558321), (186995454558323, 186995454558324), (186995454558328, 186995454558340), (186995454558342, 186995454558344), (186995454558346, 353375530260449), (353375530260451, 353375530260453), (353375530260455, 353375530260467), (353375530260471, 353375530260472), (353375530260474, 353375530260477), (353375530260479, 353375530260480)]
private noncomputable def V_r157 : PLift (RootS F_r157 [(3, 1), (5, 1), (13, 2), (19, 5), (31, 3)] I_r157 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w179 : PLift ((goW PATS 4 F_r157 (pp F_r157) (ps F_r157) 39 0 I_r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r157 39 0 4 :=
  (runS hP V_r157.down c_w179.down (by decide) (by decide))

private noncomputable def F_r158 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 6), (31, 1)]
private noncomputable def I_r158 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3282249971888), (3282249971890, 3282249971892), (3282249971894, 3282249971906), (3282249971910, 3282249971911), (3282249971913, 3282249971916), (3282249971918, 3282249971919), (3697100558385, 3697100558386), (3697100558388, 3697100558391), (3697100558393, 3697100558394), (3697100558398, 3697100558410), (3697100558412, 3697100558414), (3697100558416, 6979350530273), (6979350530275, 6979350530277), (6979350530279, 6979350530291), (6979350530295, 6979350530296), (6979350530298, 6979350530301), (6979350530303, 6979350530304)]
private noncomputable def V_r158 : PLift (RootS F_r158 [(3, 1), (5, 1), (13, 2), (19, 6), (31, 1)] I_r158 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w180 : PLift ((goW PATS 4 F_r158 (pp F_r158) (ps F_r158) 39 0 I_r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r158 39 0 4 :=
  (runS hP V_r158.down c_w180.down (by decide) (by decide))

private noncomputable def F_r159 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 6), (31, 2)]
private noncomputable def I_r159 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 101967853833530), (101967853833532, 101967853833534), (101967853833536, 101967853833548), (101967853833552, 101967853833553), (101967853833555, 101967853833558), (101967853833560, 101967853833561), (114610117309935, 114610117309936), (114610117309938, 114610117309941), (114610117309943, 114610117309944), (114610117309948, 114610117309960), (114610117309962, 114610117309964), (114610117309966, 216577971143465), (216577971143467, 216577971143469), (216577971143471, 216577971143483), (216577971143487, 216577971143488), (216577971143490, 216577971143493), (216577971143495, 216577971143496)]
private noncomputable def V_r159 : PLift (RootS F_r159 [(3, 1), (5, 1), (13, 2), (19, 6), (31, 2)] I_r159 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w181 : PLift ((goW PATS 4 F_r159 (pp F_r159) (ps F_r159) 39 0 I_r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r159 39 0 4 :=
  (runS hP V_r159.down c_w181.down (by decide) (by decide))

private noncomputable def F_r160 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (19, 7), (31, 1)]
private noncomputable def I_r160 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 62362749606974), (62362749606976, 62362749606978), (62362749606980, 62362749606992), (62362749606996, 62362749606997), (62362749606999, 62362749607002), (62362749607004, 62362749607005), (70244910609315, 70244910609316), (70244910609318, 70244910609321), (70244910609323, 70244910609324), (70244910609328, 70244910609340), (70244910609342, 70244910609344), (70244910609346, 132607660216289), (132607660216291, 132607660216293), (132607660216295, 132607660216307), (132607660216311, 132607660216312), (132607660216314, 132607660216317), (132607660216319, 132607660216320)]
private noncomputable def V_r160 : PLift (RootS F_r160 [(3, 1), (5, 1), (13, 2), (19, 7), (31, 1)] I_r160 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w182 : PLift ((goW PATS 4 F_r160 (pp F_r160) (ps F_r160) 39 0 I_r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r160 39 0 4 :=
  (runS hP V_r160.down c_w182.down (by decide) (by decide))

private noncomputable def F_r161 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1)]
private noncomputable def I_r161 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 17146274), (17146276, 17146278), (17146280, 17146292), (17146296, 17146297), (17146299, 17146302), (17146304, 17146305), (19410495, 19410496), (19410498, 19410501), (19410503, 19410504), (19410508, 19410520), (19410522, 19410524), (19410526, 36556769), (36556771, 36556773), (36556775, 36556787), (36556791, 36556792), (36556794, 36556797), (36556799, 36556800)]
private noncomputable def V_r161 : PLift (RootS F_r161 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1)] I_r161 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w183 : PLift ((goW PATS 4 F_r161 (pp F_r161) (ps F_r161) 39 41 I_r161 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r162 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 1)]
private noncomputable def I_r162 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 739555274), (739555276, 739555278), (739555280, 739555292), (739555296, 739555297), (739555299, 739555302), (739555304, 739555305), (795830295, 795830296), (795830298, 795830301), (795830303, 795830304), (795830308, 795830320), (795830322, 795830324), (795830326, 1535385569), (1535385571, 1535385573), (1535385575, 1535385587), (1535385591, 1535385592), (1535385594, 1535385597), (1535385599, 1535385600)]
private noncomputable def V_r162 : PLift (RootS F_r162 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 1)] I_r162 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w184 : PLift ((goW PATS 3 F_r162 (pp F_r162) (ps F_r162) 43 0 I_r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r162 43 0 3 :=
  (runS hP V_r162.down c_w184.down (by decide) (by decide))

private noncomputable def F_r163 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 2)]
private noncomputable def I_r163 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 30358324274), (30358324276, 30358324278), (30358324280, 30358324292), (30358324296, 30358324297), (30358324299, 30358324302), (30358324304, 30358324305), (32629042095, 32629042096), (32629042098, 32629042101), (32629042103, 32629042104), (32629042108, 32629042120), (32629042122, 32629042124), (32629042126, 62987366369), (62987366371, 62987366373), (62987366375, 62987366387), (62987366391, 62987366392), (62987366394, 62987366397), (62987366399, 62987366400)]
private noncomputable def V_r163 : PLift (RootS F_r163 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 2)] I_r163 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w185 : PLift ((goW PATS 3 F_r163 (pp F_r163) (ps F_r163) 43 0 I_r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r163 43 0 3 :=
  (runS hP V_r163.down c_w185.down (by decide) (by decide))

private noncomputable def F_r164 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 3)]
private noncomputable def I_r164 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1244727853274), (1244727853276, 1244727853278), (1244727853280, 1244727853292), (1244727853296, 1244727853297), (1244727853299, 1244727853302), (1244727853304, 1244727853305), (1337790725895, 1337790725896), (1337790725898, 1337790725901), (1337790725903, 1337790725904), (1337790725908, 1337790725920), (1337790725922, 1337790725924), (1337790725926, 2582518579169), (2582518579171, 2582518579173), (2582518579175, 2582518579187), (2582518579191, 2582518579192), (2582518579194, 2582518579197), (2582518579199, 2582518579200)]
private noncomputable def V_r164 : PLift (RootS F_r164 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 3)] I_r164 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w186 : PLift ((goW PATS 3 F_r164 (pp F_r164) (ps F_r164) 43 0 I_r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r164 43 0 3 :=
  (runS hP V_r164.down c_w186.down (by decide) (by decide))

private noncomputable def F_r165 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 4)]
private noncomputable def I_r165 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 51033878542274), (51033878542276, 51033878542278), (51033878542280, 51033878542292), (51033878542296, 51033878542297), (51033878542299, 51033878542302), (51033878542304, 51033878542305), (54849419761695, 54849419761696), (54849419761698, 54849419761701), (54849419761703, 54849419761704), (54849419761708, 54849419761720), (54849419761722, 54849419761724), (54849419761726, 105883298303969), (105883298303971, 105883298303973), (105883298303975, 105883298303987), (105883298303991, 105883298303992), (105883298303994, 105883298303997), (105883298303999, 105883298304000)]
private noncomputable def V_r165 : PLift (RootS F_r165 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 4)] I_r165 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w187 : PLift ((goW PATS 3 F_r165 (pp F_r165) (ps F_r165) 43 0 I_r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r165 43 0 3 :=
  (runS hP V_r165.down c_w187.down (by decide) (by decide))

private noncomputable def F_r166 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 5)]
private noncomputable def I_r166 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2092389056791274), (2092389056791276, 2092389056791278), (2092389056791280, 2092389056791292), (2092389056791296, 2092389056791297), (2092389056791299, 2092389056791302), (2092389056791304, 2092389056791305), (2248826210229495, 2248826210229496), (2248826210229498, 2248826210229501), (2248826210229503, 2248826210229504), (2248826210229508, 2248826210229520), (2248826210229522, 2248826210229524), (2248826210229526, 4341215267020769), (4341215267020771, 4341215267020773), (4341215267020775, 4341215267020787), (4341215267020791, 4341215267020792), (4341215267020794, 4341215267020797), (4341215267020799, 4341215267020800)]
private noncomputable def V_r166 : PLift (RootS F_r166 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (41, 5)] I_r166 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w188 : PLift ((goW PATS 3 F_r166 (pp F_r166) (ps F_r166) 43 0 I_r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r166 43 0 3 :=
  (runS hP V_r166.down c_w188.down (by decide) (by decide))

private noncomputable def F_r167 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 1)]
private noncomputable def I_r167 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 773847884), (773847886, 773847888), (773847890, 773847902), (773847906, 773847907), (773847909, 773847912), (773847914, 773847915), (834651285, 834651286), (834651288, 834651291), (834651293, 834651294), (834651298, 834651310), (834651312, 834651314), (834651316, 1608499169), (1608499171, 1608499173), (1608499175, 1608499187), (1608499191, 1608499192), (1608499194, 1608499197), (1608499199, 1608499200)]
private noncomputable def V_r167 : PLift (RootS F_r167 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 1)] I_r167 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w189 : PLift ((goW PATS 3 F_r167 (pp F_r167) (ps F_r167) 45 0 I_r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r167 45 0 3 :=
  (runS hP V_r167.down c_w189.down (by decide) (by decide))

private noncomputable def F_r168 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 2)]
private noncomputable def I_r168 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 33312017114), (33312017116, 33312017118), (33312017120, 33312017132), (33312017136, 33312017137), (33312017139, 33312017142), (33312017144, 33312017145), (35890005255, 35890005256), (35890005258, 35890005261), (35890005263, 35890005264), (35890005268, 35890005280), (35890005282, 35890005284), (35890005286, 69202022369), (69202022371, 69202022373), (69202022375, 69202022387), (69202022391, 69202022392), (69202022394, 69202022397), (69202022399, 69202022400)]
private noncomputable def V_r168 : PLift (RootS F_r168 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 2)] I_r168 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w190 : PLift ((goW PATS 3 F_r168 (pp F_r168) (ps F_r168) 45 0 I_r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r168 45 0 3 :=
  (runS hP V_r168.down c_w190.down (by decide) (by decide))

private noncomputable def F_r169 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 3)]
private noncomputable def I_r169 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1432453294004), (1432453294006, 1432453294008), (1432453294010, 1432453294022), (1432453294026, 1432453294027), (1432453294029, 1432453294032), (1432453294034, 1432453294035), (1543270225965, 1543270225966), (1543270225968, 1543270225971), (1543270225973, 1543270225974), (1543270225978, 1543270225990), (1543270225992, 1543270225994), (1543270225996, 2975723519969), (2975723519971, 2975723519973), (2975723519975, 2975723519987), (2975723519991, 2975723519992), (2975723519994, 2975723519997), (2975723519999, 2975723520000)]
private noncomputable def V_r169 : PLift (RootS F_r169 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 3)] I_r169 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w191 : PLift ((goW PATS 3 F_r169 (pp F_r169) (ps F_r169) 45 0 I_r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r169 45 0 3 :=
  (runS hP V_r169.down c_w191.down (by decide) (by decide))

private noncomputable def F_r170 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 4)]
private noncomputable def I_r170 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 61595528200274), (61595528200276, 61595528200278), (61595528200280, 61595528200292), (61595528200296, 61595528200297), (61595528200299, 61595528200302), (61595528200304, 61595528200305), (66360619716495, 66360619716496), (66360619716498, 66360619716501), (66360619716503, 66360619716504), (66360619716508, 66360619716520), (66360619716522, 66360619716524), (66360619716526, 127956147916769), (127956147916771, 127956147916773), (127956147916775, 127956147916787), (127956147916791, 127956147916792), (127956147916794, 127956147916797), (127956147916799, 127956147916800)]
private noncomputable def V_r170 : PLift (RootS F_r170 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 4)] I_r170 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w192 : PLift ((goW PATS 3 F_r170 (pp F_r170) (ps F_r170) 45 0 I_r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r170 45 0 3 :=
  (runS hP V_r170.down c_w192.down (by decide) (by decide))

private noncomputable def F_r171 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 5)]
private noncomputable def I_r171 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2648607749169884), (2648607749169886, 2648607749169888), (2648607749169890, 2648607749169902), (2648607749169906, 2648607749169907), (2648607749169909, 2648607749169912), (2648607749169914, 2648607749169915), (2853506647809285, 2853506647809286), (2853506647809288, 2853506647809291), (2853506647809293, 2853506647809294), (2853506647809298, 2853506647809310), (2853506647809312, 2853506647809314), (2853506647809316, 5502114396979169), (5502114396979171, 5502114396979173), (5502114396979175, 5502114396979187), (5502114396979191, 5502114396979192), (5502114396979194, 5502114396979197), (5502114396979199, 5502114396979200)]
private noncomputable def V_r171 : PLift (RootS F_r171 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 1), (43, 5)] I_r171 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w193 : PLift ((goW PATS 3 F_r171 (pp F_r171) (ps F_r171) 45 0 I_r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r171 45 0 3 :=
  (runS hP V_r171.down c_w193.down (by decide) (by decide))

private noncomputable def c_w194 : PLift ((goW PATS 4 F_r161 (pp F_r161) (ps F_r161) 45 0 I_r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r161 39 0 4 :=
  (ext_split (ext_split (runS hP V_r161.down c_w183.down (by decide) (by decide)) (ext_peel (fs := F_r161) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r161) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n161 hP, n162 hP, n163 hP, n164 hP, n165 hP]) (by decide))) (ext_split (ext_peel (fs := F_r161) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r161) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n166 hP, n167 hP, n168 hP, n169 hP, n170 hP]) (by decide)) (runS hP V_r161.down c_w194.down (by decide) (by decide))))

private noncomputable def F_r172 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2)]
private noncomputable def I_r172 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 532677824), (532677826, 532677828), (532677830, 532677842), (532677846, 532677847), (532677849, 532677852), (532677854, 532677855), (601725345, 601725346), (601725348, 601725351), (601725353, 601725354), (601725358, 601725370), (601725372, 601725374), (601725376, 1134403169), (1134403171, 1134403173), (1134403175, 1134403187), (1134403191, 1134403192), (1134403194, 1134403197), (1134403199, 1134403200)]
private noncomputable def V_r172 : PLift (RootS F_r172 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2)] I_r172 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w195 : PLift ((goW PATS 4 F_r172 (pp F_r172) (ps F_r172) 39 41 I_r172 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r173 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 1)]
private noncomputable def I_r173 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 22974195224), (22974195226, 22974195228), (22974195230, 22974195242), (22974195246, 22974195247), (22974195249, 22974195252), (22974195254, 22974195255), (24670739145, 24670739146), (24670739148, 24670739151), (24670739153, 24670739154), (24670739158, 24670739170), (24670739172, 24670739174), (24670739176, 47644934369), (47644934371, 47644934373), (47644934375, 47644934387), (47644934391, 47644934392), (47644934394, 47644934397), (47644934399, 47644934400)]
private noncomputable def V_r173 : PLift (RootS F_r173 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 1)] I_r173 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w196 : PLift ((goW PATS 3 F_r173 (pp F_r173) (ps F_r173) 43 0 I_r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r173 43 0 3 :=
  (runS hP V_r173.down c_w196.down (by decide) (by decide))

private noncomputable def F_r174 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 2)]
private noncomputable def I_r174 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 943076408624), (943076408626, 943076408628), (943076408630, 943076408642), (943076408646, 943076408647), (943076408649, 943076408652), (943076408654, 943076408655), (1011500304945, 1011500304946), (1011500304948, 1011500304951), (1011500304953, 1011500304954), (1011500304958, 1011500304970), (1011500304972, 1011500304974), (1011500304976, 1954576713569), (1954576713571, 1954576713573), (1954576713575, 1954576713587), (1954576713591, 1954576713592), (1954576713594, 1954576713597), (1954576713599, 1954576713600)]
private noncomputable def V_r174 : PLift (RootS F_r174 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 2)] I_r174 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w197 : PLift ((goW PATS 3 F_r174 (pp F_r174) (ps F_r174) 43 0 I_r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r174 43 0 3 :=
  (runS hP V_r174.down c_w197.down (by decide) (by decide))

private noncomputable def F_r175 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 3)]
private noncomputable def I_r175 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 38667267158024), (38667267158026, 38667267158028), (38667267158030, 38667267158042), (38667267158046, 38667267158047), (38667267158049, 38667267158052), (38667267158054, 38667267158055), (41471512502745, 41471512502746), (41471512502748, 41471512502751), (41471512502753, 41471512502754), (41471512502758, 41471512502770), (41471512502772, 41471512502774), (41471512502776, 80138779660769), (80138779660771, 80138779660773), (80138779660775, 80138779660787), (80138779660791, 80138779660792), (80138779660794, 80138779660797), (80138779660799, 80138779660800)]
private noncomputable def V_r175 : PLift (RootS F_r175 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 3)] I_r175 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w198 : PLift ((goW PATS 3 F_r175 (pp F_r175) (ps F_r175) 43 0 I_r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r175 43 0 3 :=
  (runS hP V_r175.down c_w198.down (by decide) (by decide))

private noncomputable def F_r176 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 4)]
private noncomputable def I_r176 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 38667267158024), (38667267158026, 38667267158028), (38667267158030, 38667267158042), (38667267158046, 38667267158047), (38667267158049, 38667267158052), (38667267158054, 38667267158055), (41471512502745, 41471512502746), (41471512502748, 41471512502751), (41471512502753, 41471512502754), (41471512502758, 41471512502770), (41471512502772, 41471512502774), (41471512502776, 80138779660769), (80138779660771, 80138779660773), (80138779660775, 80138779660787), (80138779660791, 80138779660792), (80138779660794, 80138779660797), (80138779660799, 80138779660800)]
private noncomputable def V_r176 : PLift (RootS F_r176 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (41, 3)] I_r176 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w199 : PLift ((goW PATS 3 F_r176 (pp F_r176) (ps F_r176) 43 0 I_r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r176 43 0 3 :=
  (runS hP V_r176.down c_w199.down (by decide) (by decide))

private noncomputable def F_r177 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 1)]
private noncomputable def I_r177 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 24039550934), (24039550936, 24039550938), (24039550940, 24039550952), (24039550956, 24039550957), (24039550959, 24039550962), (24039550964, 24039550965), (25874189835, 25874189836), (25874189838, 25874189841), (25874189843, 25874189844), (25874189848, 25874189860), (25874189862, 25874189864), (25874189866, 49913740769), (49913740771, 49913740773), (49913740775, 49913740787), (49913740791, 49913740792), (49913740794, 49913740797), (49913740799, 49913740800)]
private noncomputable def V_r177 : PLift (RootS F_r177 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 1)] I_r177 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w200 : PLift ((goW PATS 3 F_r177 (pp F_r177) (ps F_r177) 45 0 I_r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r177 45 0 3 :=
  (runS hP V_r177.down c_w200.down (by decide) (by decide))

private noncomputable def F_r178 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 2)]
private noncomputable def I_r178 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1034835094664), (1034835094666, 1034835094668), (1034835094670, 1034835094682), (1034835094686, 1034835094687), (1034835094689, 1034835094692), (1034835094694, 1034835094695), (1112590162905, 1112590162906), (1112590162908, 1112590162911), (1112590162913, 1112590162914), (1112590162918, 1112590162930), (1112590162932, 1112590162934), (1112590162936, 2147425257569), (2147425257571, 2147425257573), (2147425257575, 2147425257587), (2147425257591, 2147425257592), (2147425257594, 2147425257597), (2147425257599, 2147425257600)]
private noncomputable def V_r178 : PLift (RootS F_r178 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 2)] I_r178 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w201 : PLift ((goW PATS 3 F_r178 (pp F_r178) (ps F_r178) 45 0 I_r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r178 45 0 3 :=
  (runS hP V_r178.down c_w201.down (by decide) (by decide))

private noncomputable def F_r179 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 3)]
private noncomputable def I_r179 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 44499043475054), (44499043475056, 44499043475058), (44499043475060, 44499043475072), (44499043475076, 44499043475077), (44499043475079, 44499043475082), (44499043475084, 44499043475085), (47841377004915, 47841377004916), (47841377004918, 47841377004921), (47841377004923, 47841377004924), (47841377004928, 47841377004940), (47841377004942, 47841377004944), (47841377004946, 92340420479969), (92340420479971, 92340420479973), (92340420479975, 92340420479987), (92340420479991, 92340420479992), (92340420479994, 92340420479997), (92340420479999, 92340420480000)]
private noncomputable def V_r179 : PLift (RootS F_r179 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 3)] I_r179 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w202 : PLift ((goW PATS 3 F_r179 (pp F_r179) (ps F_r179) 45 0 I_r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r179 45 0 3 :=
  (runS hP V_r179.down c_w202.down (by decide) (by decide))

private noncomputable def F_r180 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 4)]
private noncomputable def I_r180 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 44499043475054), (44499043475056, 44499043475058), (44499043475060, 44499043475072), (44499043475076, 44499043475077), (44499043475079, 44499043475082), (44499043475084, 44499043475085), (47841377004915, 47841377004916), (47841377004918, 47841377004921), (47841377004923, 47841377004924), (47841377004928, 47841377004940), (47841377004942, 47841377004944), (47841377004946, 92340420479969), (92340420479971, 92340420479973), (92340420479975, 92340420479987), (92340420479991, 92340420479992), (92340420479994, 92340420479997), (92340420479999, 92340420480000)]
private noncomputable def V_r180 : PLift (RootS F_r180 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 2), (43, 3)] I_r180 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w203 : PLift ((goW PATS 3 F_r180 (pp F_r180) (ps F_r180) 45 0 I_r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r180 45 0 3 :=
  (runS hP V_r180.down c_w203.down (by decide) (by decide))

private noncomputable def c_w204 : PLift ((goW PATS 4 F_r172 (pp F_r172) (ps F_r172) 45 0 I_r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r172 39 0 4 :=
  (ext_split (ext_split (runS hP V_r172.down c_w195.down (by decide) (by decide)) (ext_peel (fs := F_r172) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r172) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n172 hP, n173 hP, n174 hP, n175 hP]) (by decide))) (ext_split (ext_peel (fs := F_r172) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r172) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n176 hP, n177 hP, n178 hP, n179 hP]) (by decide)) (runS hP V_r172.down c_w204.down (by decide) (by decide))))

private noncomputable def F_r181 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 3)]
private noncomputable def I_r181 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 16514155874), (16514155876, 16514155878), (16514155880, 16514155892), (16514155896, 16514155897), (16514155899, 16514155902), (16514155904, 16514155905), (18653485695, 18653485696), (18653485698, 18653485701), (18653485703, 18653485704), (18653485708, 18653485720), (18653485722, 18653485724), (18653485726, 35167641569), (35167641571, 35167641573), (35167641575, 35167641587), (35167641591, 35167641592), (35167641594, 35167641597), (35167641599, 35167641600)]
private noncomputable def V_r181 : PLift (RootS F_r181 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 3)] I_r181 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w205 : PLift ((goW PATS 4 F_r181 (pp F_r181) (ps F_r181) 39 43 I_r181 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w206 : PLift ((goW PATS 4 F_r181 (pp F_r181) (ps F_r181) 43 0 I_r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r181 39 0 4 :=
  (ext_split (runS hP V_r181.down c_w205.down (by decide) (by decide)) (runS hP V_r181.down c_w206.down (by decide) (by decide)))

private noncomputable def F_r182 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 4)]
private noncomputable def I_r182 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 511939975424), (511939975426, 511939975428), (511939975430, 511939975442), (511939975446, 511939975447), (511939975449, 511939975452), (511939975454, 511939975455), (578258056545, 578258056546), (578258056548, 578258056551), (578258056553, 578258056554), (578258056558, 578258056570), (578258056572, 578258056574), (578258056576, 1090198031969), (1090198031971, 1090198031973), (1090198031975, 1090198031987), (1090198031991, 1090198031992), (1090198031994, 1090198031997), (1090198031999, 1090198032000)]
private noncomputable def V_r182 : PLift (RootS F_r182 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 4)] I_r182 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w207 : PLift ((goW PATS 4 F_r182 (pp F_r182) (ps F_r182) 39 0 I_r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r182 39 0 4 :=
  (runS hP V_r182.down c_w207.down (by decide) (by decide))

private noncomputable def F_r183 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 5)]
private noncomputable def I_r183 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 15870140381474), (15870140381476, 15870140381478), (15870140381480, 15870140381492), (15870140381496, 15870140381497), (15870140381499, 15870140381502), (15870140381504, 15870140381505), (17925999752895, 17925999752896), (17925999752898, 17925999752901), (17925999752903, 17925999752904), (17925999752908, 17925999752920), (17925999752922, 17925999752924), (17925999752926, 33796140134369), (33796140134371, 33796140134373), (33796140134375, 33796140134387), (33796140134391, 33796140134392), (33796140134394, 33796140134397), (33796140134399, 33796140134400)]
private noncomputable def V_r183 : PLift (RootS F_r183 [(3, 1), (5, 1), (13, 3), (19, 1), (31, 5)] I_r183 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w208 : PLift ((goW PATS 4 F_r183 (pp F_r183) (ps F_r183) 39 0 I_r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r183 39 0 4 :=
  (runS hP V_r183.down c_w208.down (by decide) (by decide))

private noncomputable def F_r184 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1)]
private noncomputable def I_r184 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 327607604), (327607606, 327607608), (327607610, 327607622), (327607626, 327607627), (327607629, 327607632), (327607634, 327607635), (368799405, 368799406), (368799408, 368799411), (368799413, 368799414), (368799418, 368799430), (368799432, 368799434), (368799436, 696407009), (696407011, 696407013), (696407015, 696407027), (696407031, 696407032), (696407034, 696407037), (696407039, 696407040)]
private noncomputable def V_r184 : PLift (RootS F_r184 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1)] I_r184 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w209 : PLift ((goW PATS 4 F_r184 (pp F_r184) (ps F_r184) 39 41 I_r184 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r185 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 1)]
private noncomputable def I_r185 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 14128320044), (14128320046, 14128320048), (14128320050, 14128320062), (14128320066, 14128320067), (14128320069, 14128320072), (14128320074, 14128320075), (15120775605, 15120775606), (15120775608, 15120775611), (15120775613, 15120775614), (15120775618, 15120775630), (15120775632, 15120775634), (15120775636, 29249095649), (29249095651, 29249095653), (29249095655, 29249095667), (29249095671, 29249095672), (29249095674, 29249095677), (29249095679, 29249095680)]
private noncomputable def V_r185 : PLift (RootS F_r185 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 1)] I_r185 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w210 : PLift ((goW PATS 3 F_r185 (pp F_r185) (ps F_r185) 43 0 I_r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r185 43 0 3 :=
  (runS hP V_r185.down c_w210.down (by decide) (by decide))

private noncomputable def F_r186 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 2)]
private noncomputable def I_r186 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 579957530084), (579957530086, 579957530088), (579957530090, 579957530102), (579957530106, 579957530107), (579957530109, 579957530112), (579957530114, 579957530115), (619951799805, 619951799806), (619951799808, 619951799811), (619951799813, 619951799814), (619951799818, 619951799830), (619951799832, 619951799834), (619951799836, 1199909329889), (1199909329891, 1199909329893), (1199909329895, 1199909329907), (1199909329911, 1199909329912), (1199909329914, 1199909329917), (1199909329919, 1199909329920)]
private noncomputable def V_r186 : PLift (RootS F_r186 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 2)] I_r186 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w211 : PLift ((goW PATS 3 F_r186 (pp F_r186) (ps F_r186) 43 0 I_r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r186 43 0 3 :=
  (runS hP V_r186.down c_w211.down (by decide) (by decide))

private noncomputable def F_r187 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 3)]
private noncomputable def I_r187 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 23778955141724), (23778955141726, 23778955141728), (23778955141730, 23778955141742), (23778955141746, 23778955141747), (23778955141749, 23778955141752), (23778955141754, 23778955141755), (25418023792005, 25418023792006), (25418023792008, 25418023792011), (25418023792013, 25418023792014), (25418023792018, 25418023792030), (25418023792032, 25418023792034), (25418023792036, 49196978933729), (49196978933731, 49196978933733), (49196978933735, 49196978933747), (49196978933751, 49196978933752), (49196978933754, 49196978933757), (49196978933759, 49196978933760)]
private noncomputable def V_r187 : PLift (RootS F_r187 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 3)] I_r187 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w212 : PLift ((goW PATS 3 F_r187 (pp F_r187) (ps F_r187) 43 0 I_r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r187 43 0 3 :=
  (runS hP V_r187.down c_w212.down (by decide) (by decide))

private noncomputable def F_r188 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 4)]
private noncomputable def I_r188 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 23778955141724), (23778955141726, 23778955141728), (23778955141730, 23778955141742), (23778955141746, 23778955141747), (23778955141749, 23778955141752), (23778955141754, 23778955141755), (25418023792005, 25418023792006), (25418023792008, 25418023792011), (25418023792013, 25418023792014), (25418023792018, 25418023792030), (25418023792032, 25418023792034), (25418023792036, 49196978933729), (49196978933731, 49196978933733), (49196978933735, 49196978933747), (49196978933751, 49196978933752), (49196978933754, 49196978933757), (49196978933759, 49196978933760)]
private noncomputable def V_r188 : PLift (RootS F_r188 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 3)] I_r188 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w213 : PLift ((goW PATS 3 F_r188 (pp F_r188) (ps F_r188) 43 0 I_r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r188 43 0 3 :=
  (runS hP V_r188.down c_w213.down (by decide) (by decide))

private noncomputable def F_r189 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 1)]
private noncomputable def I_r189 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 14783535314), (14783535316, 14783535318), (14783535320, 14783535332), (14783535336, 14783535337), (14783535339, 14783535342), (14783535344, 14783535345), (15858374415, 15858374416), (15858374418, 15858374421), (15858374423, 15858374424), (15858374428, 15858374440), (15858374442, 15858374444), (15858374446, 30641909729), (30641909731, 30641909733), (30641909735, 30641909747), (30641909751, 30641909752), (30641909754, 30641909757), (30641909759, 30641909760)]
private noncomputable def V_r189 : PLift (RootS F_r189 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 1)] I_r189 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w214 : PLift ((goW PATS 3 F_r189 (pp F_r189) (ps F_r189) 45 0 I_r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r189 45 0 3 :=
  (runS hP V_r189.down c_w214.down (by decide) (by decide))

private noncomputable def F_r190 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 2)]
private noncomputable def I_r190 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 636388426844), (636388426846, 636388426848), (636388426850, 636388426862), (636388426866, 636388426867), (636388426869, 636388426872), (636388426874, 636388426875), (681910099845, 681910099846), (681910099848, 681910099851), (681910099853, 681910099854), (681910099858, 681910099870), (681910099872, 681910099874), (681910099876, 1318298526689), (1318298526691, 1318298526693), (1318298526695, 1318298526707), (1318298526711, 1318298526712), (1318298526714, 1318298526717), (1318298526719, 1318298526720)]
private noncomputable def V_r190 : PLift (RootS F_r190 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 2)] I_r190 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w215 : PLift ((goW PATS 3 F_r190 (pp F_r190) (ps F_r190) 45 0 I_r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r190 45 0 3 :=
  (runS hP V_r190.down c_w215.down (by decide) (by decide))

private noncomputable def F_r191 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 3)]
private noncomputable def I_r191 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 27365398762634), (27365398762636, 27365398762638), (27365398762640, 27365398762652), (27365398762656, 27365398762657), (27365398762659, 27365398762662), (27365398762664, 27365398762665), (29322134293335, 29322134293336), (29322134293338, 29322134293341), (29322134293343, 29322134293344), (29322134293348, 29322134293360), (29322134293362, 29322134293364), (29322134293366, 56687533055969), (56687533055971, 56687533055973), (56687533055975, 56687533055987), (56687533055991, 56687533055992), (56687533055994, 56687533055997), (56687533055999, 56687533056000)]
private noncomputable def V_r191 : PLift (RootS F_r191 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 3)] I_r191 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w216 : PLift ((goW PATS 3 F_r191 (pp F_r191) (ps F_r191) 45 0 I_r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r191 45 0 3 :=
  (runS hP V_r191.down c_w216.down (by decide) (by decide))

private noncomputable def F_r192 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 4)]
private noncomputable def I_r192 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 27365398762634), (27365398762636, 27365398762638), (27365398762640, 27365398762652), (27365398762656, 27365398762657), (27365398762659, 27365398762662), (27365398762664, 27365398762665), (29322134293335, 29322134293336), (29322134293338, 29322134293341), (29322134293343, 29322134293344), (29322134293348, 29322134293360), (29322134293362, 29322134293364), (29322134293366, 56687533055969), (56687533055971, 56687533055973), (56687533055975, 56687533055987), (56687533055991, 56687533055992), (56687533055994, 56687533055997), (56687533055999, 56687533056000)]
private noncomputable def V_r192 : PLift (RootS F_r192 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (43, 3)] I_r192 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w217 : PLift ((goW PATS 3 F_r192 (pp F_r192) (ps F_r192) 45 0 I_r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r192 45 0 3 :=
  (runS hP V_r192.down c_w217.down (by decide) (by decide))

private noncomputable def c_w218 : PLift ((goW PATS 4 F_r184 (pp F_r184) (ps F_r184) 45 0 I_r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r184 39 0 4 :=
  (ext_split (ext_split (runS hP V_r184.down c_w209.down (by decide) (by decide)) (ext_peel (fs := F_r184) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r184) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n184 hP, n185 hP, n186 hP, n187 hP]) (by decide))) (ext_split (ext_peel (fs := F_r184) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r184) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n188 hP, n189 hP, n190 hP, n191 hP]) (by decide)) (runS hP V_r184.down c_w218.down (by decide) (by decide))))

private noncomputable def F_r193 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 2)]
private noncomputable def I_r193 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 10177599374), (10177599376, 10177599378), (10177599380, 10177599392), (10177599396, 10177599397), (10177599399, 10177599402), (10177599404, 10177599405), (11432781555, 11432781556), (11432781558, 11432781561), (11432781563, 11432781564), (11432781568, 11432781580), (11432781582, 11432781584), (11432781586, 21610380929), (21610380931, 21610380933), (21610380935, 21610380947), (21610380951, 21610380952), (21610380954, 21610380957), (21610380959, 21610380960)]
private noncomputable def V_r193 : PLift (RootS F_r193 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 2)] I_r193 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w219 : PLift ((goW PATS 4 F_r193 (pp F_r193) (ps F_r193) 39 43 I_r193 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w220 : PLift ((goW PATS 4 F_r193 (pp F_r193) (ps F_r193) 43 0 I_r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r193 39 0 4 :=
  (ext_split (runS hP V_r193.down c_w219.down (by decide) (by decide)) (runS hP V_r193.down c_w220.down (by decide) (by decide)))

private noncomputable def F_r194 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 3)]
private noncomputable def I_r194 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 315527344244), (315527344246, 315527344248), (315527344250, 315527344262), (315527344266, 315527344267), (315527344269, 315527344272), (315527344274, 315527344275), (354416228205, 354416228206), (354416228208, 354416228211), (354416228213, 354416228214), (354416228218, 354416228230), (354416228232, 354416228234), (354416228236, 669943572449), (669943572451, 669943572453), (669943572455, 669943572467), (669943572471, 669943572472), (669943572474, 669943572477), (669943572479, 669943572480)]
private noncomputable def V_r194 : PLift (RootS F_r194 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 3)] I_r194 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w221 : PLift ((goW PATS 4 F_r194 (pp F_r194) (ps F_r194) 39 0 I_r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r194 39 0 4 :=
  (runS hP V_r194.down c_w221.down (by decide) (by decide))

private noncomputable def F_r195 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 4)]
private noncomputable def I_r195 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9781369435214), (9781369435216, 9781369435218), (9781369435220, 9781369435232), (9781369435236, 9781369435237), (9781369435239, 9781369435242), (9781369435244, 9781369435245), (10986903074355, 10986903074356), (10986903074358, 10986903074361), (10986903074363, 10986903074364), (10986903074368, 10986903074380), (10986903074382, 10986903074384), (10986903074386, 20768272509569), (20768272509571, 20768272509573), (20768272509575, 20768272509587), (20768272509591, 20768272509592), (20768272509594, 20768272509597), (20768272509599, 20768272509600)]
private noncomputable def V_r195 : PLift (RootS F_r195 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 4)] I_r195 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w222 : PLift ((goW PATS 4 F_r195 (pp F_r195) (ps F_r195) 39 0 I_r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r195 39 0 4 :=
  (runS hP V_r195.down c_w222.down (by decide) (by decide))

private noncomputable def F_r196 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 5)]
private noncomputable def I_r196 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 303222474255284), (303222474255286, 303222474255288), (303222474255290, 303222474255302), (303222474255306, 303222474255307), (303222474255309, 303222474255312), (303222474255314, 303222474255315), (340593995305005, 340593995305006), (340593995305008, 340593995305011), (340593995305013, 340593995305014), (340593995305018, 340593995305030), (340593995305032, 340593995305034), (340593995305036, 643816469560289), (643816469560291, 643816469560293), (643816469560295, 643816469560307), (643816469560311, 643816469560312), (643816469560314, 643816469560317), (643816469560319, 643816469560320)]
private noncomputable def V_r196 : PLift (RootS F_r196 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 5)] I_r196 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w223 : PLift ((goW PATS 4 F_r196 (pp F_r196) (ps F_r196) 39 0 I_r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r196 39 0 4 :=
  (runS hP V_r196.down c_w223.down (by decide) (by decide))

private noncomputable def F_r197 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1)]
private noncomputable def I_r197 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6226372874), (6226372876, 6226372878), (6226372880, 6226372892), (6226372896, 6226372897), (6226372899, 6226372902), (6226372904, 6226372905), (7007188695, 7007188696), (7007188698, 7007188701), (7007188703, 7007188704), (7007188708, 7007188720), (7007188722, 7007188724), (7007188726, 13233561569), (13233561571, 13233561573), (13233561575, 13233561587), (13233561591, 13233561592), (13233561594, 13233561597), (13233561599, 13233561600)]
private noncomputable def V_r197 : PLift (RootS F_r197 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1)] I_r197 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w224 : PLift ((goW PATS 4 F_r197 (pp F_r197) (ps F_r197) 39 41 I_r197 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r198 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1), (41, 1)]
private noncomputable def I_r198 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 268514850674), (268514850676, 268514850678), (268514850680, 268514850692), (268514850696, 268514850697), (268514850699, 268514850702), (268514850704, 268514850705), (287294736495, 287294736496), (287294736498, 287294736501), (287294736503, 287294736504), (287294736508, 287294736520), (287294736522, 287294736524), (287294736526, 555809587169), (555809587171, 555809587173), (555809587175, 555809587187), (555809587191, 555809587192), (555809587194, 555809587197), (555809587199, 555809587200)]
private noncomputable def V_r198 : PLift (RootS F_r198 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1), (41, 1)] I_r198 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w225 : PLift ((goW PATS 3 F_r198 (pp F_r198) (ps F_r198) 43 0 I_r198 [[2040, 1784, 1931, 694, 1668, 264, 130, 3, 4, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r198 43 0 3 :=
  (runS hP V_r198.down c_w225.down (by decide) (by decide))

private noncomputable def F_r199 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1), (41, 2)]
private noncomputable def I_r199 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 11022342440474), (11022342440476, 11022342440478), (11022342440480, 11022342440492), (11022342440496, 11022342440497), (11022342440499, 11022342440502), (11022342440504, 11022342440505), (11779084196295, 11779084196296), (11779084196298, 11779084196301), (11779084196303, 11779084196304), (11779084196308, 11779084196320), (11779084196322, 11779084196324), (11779084196326, 22801426636769), (22801426636771, 22801426636773), (22801426636775, 22801426636787), (22801426636791, 22801426636792), (22801426636794, 22801426636797), (22801426636799, 22801426636800)]
private noncomputable def V_r199 : PLift (RootS F_r199 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1), (41, 2)] I_r199 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w226 : PLift ((goW PATS 3 F_r199 (pp F_r199) (ps F_r199) 43 0 I_r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r199 43 0 3 :=
  (runS hP V_r199.down c_w226.down (by decide) (by decide))

private noncomputable def F_r200 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1), (41, 3)]
private noncomputable def I_r200 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 11022342440474), (11022342440476, 11022342440478), (11022342440480, 11022342440492), (11022342440496, 11022342440497), (11022342440499, 11022342440502), (11022342440504, 11022342440505), (11779084196295, 11779084196296), (11779084196298, 11779084196301), (11779084196303, 11779084196304), (11779084196308, 11779084196320), (11779084196322, 11779084196324), (11779084196326, 22801426636769), (22801426636771, 22801426636773), (22801426636775, 22801426636787), (22801426636791, 22801426636792), (22801426636794, 22801426636797), (22801426636799, 22801426636800)]
private noncomputable def V_r200 : PLift (RootS F_r200 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 1), (41, 2)] I_r200 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w227 : PLift ((goW PATS 3 F_r200 (pp F_r200) (ps F_r200) 43 0 I_r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r200 43 0 3 :=
  (runS hP V_r200.down c_w227.down (by decide) (by decide))

private noncomputable def c_w228 : PLift ((goW PATS 4 F_r197 (pp F_r197) (ps F_r197) 43 0 I_r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r197 39 0 4 :=
  (ext_split (runS hP V_r197.down c_w224.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r197) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r197) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n197 hP, n198 hP, n199 hP]) (by decide)) (runS hP V_r197.down c_w228.down (by decide) (by decide))))

private noncomputable def F_r201 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 2)]
private noncomputable def I_r201 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 193431108824), (193431108826, 193431108828), (193431108830, 193431108842), (193431108846, 193431108847), (193431108849, 193431108852), (193431108854, 193431108855), (217222849545, 217222849546), (217222849548, 217222849551), (217222849553, 217222849554), (217222849558, 217222849570), (217222849572, 217222849574), (217222849576, 410653958369), (410653958371, 410653958373), (410653958375, 410653958387), (410653958391, 410653958392), (410653958394, 410653958397), (410653958399, 410653958400)]
private noncomputable def V_r201 : PLift (RootS F_r201 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 2)] I_r201 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w229 : PLift ((goW PATS 4 F_r201 (pp F_r201) (ps F_r201) 39 0 I_r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n201 (hP : PatsOK PATS) : Ext F_r201 39 0 4 :=
  (runS hP V_r201.down c_w229.down (by decide) (by decide))

private noncomputable def F_r202 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 3)]
private noncomputable def I_r202 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 5996777923274), (5996777923276, 5996777923278), (5996777923280, 5996777923292), (5996777923296, 5996777923297), (5996777923299, 5996777923302), (5996777923304, 5996777923305), (6733908335895, 6733908335896), (6733908335898, 6733908335901), (6733908335903, 6733908335904), (6733908335908, 6733908335920), (6733908335922, 6733908335924), (6733908335926, 12730686259169), (12730686259171, 12730686259173), (12730686259175, 12730686259187), (12730686259191, 12730686259192), (12730686259194, 12730686259197), (12730686259199, 12730686259200)]
private noncomputable def V_r202 : PLift (RootS F_r202 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 3)] I_r202 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w230 : PLift ((goW PATS 4 F_r202 (pp F_r202) (ps F_r202) 39 0 I_r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n202 (hP : PatsOK PATS) : Ext F_r202 39 0 4 :=
  (runS hP V_r202.down c_w230.down (by decide) (by decide))

private noncomputable def F_r203 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 4)]
private noncomputable def I_r203 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 185900529171224), (185900529171226, 185900529171228), (185900529171230, 185900529171242), (185900529171246, 185900529171247), (185900529171249, 185900529171252), (185900529171254, 185900529171255), (208751158412745, 208751158412746), (208751158412748, 208751158412751), (208751158412753, 208751158412754), (208751158412758, 208751158412770), (208751158412772, 208751158412774), (208751158412776, 394651687583969), (394651687583971, 394651687583973), (394651687583975, 394651687583987), (394651687583991, 394651687583992), (394651687583994, 394651687583997), (394651687583999, 394651687584000)]
private noncomputable def V_r203 : PLift (RootS F_r203 [(3, 1), (5, 1), (13, 3), (19, 3), (31, 4)] I_r203 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w231 : PLift ((goW PATS 4 F_r203 (pp F_r203) (ps F_r203) 39 0 I_r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n203 (hP : PatsOK PATS) : Ext F_r203 39 0 4 :=
  (runS hP V_r203.down c_w231.down (by decide) (by decide))

private noncomputable def F_r204 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 4), (31, 1)]
private noncomputable def I_r204 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 118302913004), (118302913006, 118302913008), (118302913010, 118302913022), (118302913026, 118302913027), (118302913029, 118302913032), (118302913034, 118302913035), (133136585205, 133136585206), (133136585208, 133136585211), (133136585213, 133136585214), (133136585218, 133136585230), (133136585232, 133136585234), (133136585236, 251439498209), (251439498211, 251439498213), (251439498215, 251439498227), (251439498231, 251439498232), (251439498234, 251439498237), (251439498239, 251439498240)]
private noncomputable def V_r204 : PLift (RootS F_r204 [(3, 1), (5, 1), (13, 3), (19, 4), (31, 1)] I_r204 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w232 : PLift ((goW PATS 4 F_r204 (pp F_r204) (ps F_r204) 39 0 I_r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n204 (hP : PatsOK PATS) : Ext F_r204 39 0 4 :=
  (runS hP V_r204.down c_w232.down (by decide) (by decide))

private noncomputable def F_r205 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 4), (31, 2)]
private noncomputable def I_r205 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 3675247788374), (3675247788376, 3675247788378), (3675247788380, 3675247788392), (3675247788396, 3675247788397), (3675247788399, 3675247788402), (3675247788404, 3675247788405), (4127234141355, 4127234141356), (4127234141358, 4127234141361), (4127234141363, 4127234141364), (4127234141368, 4127234141380), (4127234141382, 4127234141384), (4127234141386, 7802481929729), (7802481929731, 7802481929733), (7802481929735, 7802481929747), (7802481929751, 7802481929752), (7802481929754, 7802481929757), (7802481929759, 7802481929760)]
private noncomputable def V_r205 : PLift (RootS F_r205 [(3, 1), (5, 1), (13, 3), (19, 4), (31, 2)] I_r205 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w233 : PLift ((goW PATS 4 F_r205 (pp F_r205) (ps F_r205) 39 0 I_r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n205 (hP : PatsOK PATS) : Ext F_r205 39 0 4 :=
  (runS hP V_r205.down c_w233.down (by decide) (by decide))

private noncomputable def F_r206 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 4), (31, 3)]
private noncomputable def I_r206 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 113940538924844), (113940538924846, 113940538924848), (113940538924850, 113940538924862), (113940538924866, 113940538924867), (113940538924869, 113940538924872), (113940538924874, 113940538924875), (127944258382005, 127944258382006), (127944258382008, 127944258382011), (127944258382013, 127944258382014), (127944258382018, 127944258382030), (127944258382032, 127944258382034), (127944258382036, 241884797306849), (241884797306851, 241884797306853), (241884797306855, 241884797306867), (241884797306871, 241884797306872), (241884797306874, 241884797306877), (241884797306879, 241884797306880)]
private noncomputable def V_r206 : PLift (RootS F_r206 [(3, 1), (5, 1), (13, 3), (19, 4), (31, 3)] I_r206 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w234 : PLift ((goW PATS 4 F_r206 (pp F_r206) (ps F_r206) 39 0 I_r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n206 (hP : PatsOK PATS) : Ext F_r206 39 0 4 :=
  (runS hP V_r206.down c_w234.down (by decide) (by decide))

private noncomputable def F_r207 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 5), (31, 1)]
private noncomputable def I_r207 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2247757175474), (2247757175476, 2247757175478), (2247757175480, 2247757175492), (2247757175496, 2247757175497), (2247757175499, 2247757175502), (2247757175504, 2247757175505), (2529595118895, 2529595118896), (2529595118898, 2529595118901), (2529595118903, 2529595118904), (2529595118908, 2529595118920), (2529595118922, 2529595118924), (2529595118926, 4777352294369), (4777352294371, 4777352294373), (4777352294375, 4777352294387), (4777352294391, 4777352294392), (4777352294394, 4777352294397), (4777352294399, 4777352294400)]
private noncomputable def V_r207 : PLift (RootS F_r207 [(3, 1), (5, 1), (13, 3), (19, 5), (31, 1)] I_r207 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w235 : PLift ((goW PATS 4 F_r207 (pp F_r207) (ps F_r207) 39 0 I_r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n207 (hP : PatsOK PATS) : Ext F_r207 39 0 4 :=
  (runS hP V_r207.down c_w235.down (by decide) (by decide))

private noncomputable def F_r208 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 5), (31, 2)]
private noncomputable def I_r208 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 69829764699824), (69829764699826, 69829764699828), (69829764699830, 69829764699842), (69829764699846, 69829764699847), (69829764699849, 69829764699852), (69829764699854, 69829764699855), (78417448685745, 78417448685746), (78417448685748, 78417448685751), (78417448685753, 78417448685754), (78417448685758, 78417448685770), (78417448685772, 78417448685774), (78417448685776, 148247213385569), (148247213385571, 148247213385573), (148247213385575, 148247213385587), (148247213385591, 148247213385592), (148247213385594, 148247213385597), (148247213385599, 148247213385600)]
private noncomputable def V_r208 : PLift (RootS F_r208 [(3, 1), (5, 1), (13, 3), (19, 5), (31, 2)] I_r208 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w236 : PLift ((goW PATS 4 F_r208 (pp F_r208) (ps F_r208) 39 0 I_r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n208 (hP : PatsOK PATS) : Ext F_r208 39 0 4 :=
  (runS hP V_r208.down c_w236.down (by decide) (by decide))

private noncomputable def F_r209 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (19, 6), (31, 1)]
private noncomputable def I_r209 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 42707388162404), (42707388162406, 42707388162408), (42707388162410, 42707388162422), (42707388162426, 42707388162427), (42707388162429, 42707388162432), (42707388162434, 42707388162435), (48062307259005, 48062307259006), (48062307259008, 48062307259011), (48062307259013, 48062307259014), (48062307259018, 48062307259030), (48062307259032, 48062307259034), (48062307259036, 90769695421409), (90769695421411, 90769695421413), (90769695421415, 90769695421427), (90769695421431, 90769695421432), (90769695421434, 90769695421437), (90769695421439, 90769695421440)]
private noncomputable def V_r209 : PLift (RootS F_r209 [(3, 1), (5, 1), (13, 3), (19, 6), (31, 1)] I_r209 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w237 : PLift ((goW PATS 4 F_r209 (pp F_r209) (ps F_r209) 39 0 I_r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n209 (hP : PatsOK PATS) : Ext F_r209 39 0 4 :=
  (runS hP V_r209.down c_w237.down (by decide) (by decide))

private noncomputable def F_r210 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1)]
private noncomputable def I_r210 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 222917294), (222917296, 222917298), (222917300, 222917312), (222917316, 222917317), (222917319, 222917322), (222917324, 222917325), (252336435, 252336436), (252336438, 252336441), (252336443, 252336444), (252336448, 252336460), (252336462, 252336464), (252336466, 475253729), (475253731, 475253733), (475253735, 475253747), (475253751, 475253752), (475253754, 475253757), (475253759, 475253760)]
private noncomputable def V_r210 : PLift (RootS F_r210 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1)] I_r210 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w238 : PLift ((goW PATS 4 F_r210 (pp F_r210) (ps F_r210) 39 41 I_r210 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r211 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 1)]
private noncomputable def I_r211 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9614864054), (9614864056, 9614864058), (9614864060, 9614864072), (9614864076, 9614864077), (9614864079, 9614864082), (9614864084, 9614864085), (10345793835, 10345793836), (10345793838, 10345793841), (10345793843, 10345793844), (10345793848, 10345793860), (10345793862, 10345793864), (10345793866, 19960657889), (19960657891, 19960657893), (19960657895, 19960657907), (19960657911, 19960657912), (19960657914, 19960657917), (19960657919, 19960657920)]
private noncomputable def V_r211 : PLift (RootS F_r211 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 1)] I_r211 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w239 : PLift ((goW PATS 3 F_r211 (pp F_r211) (ps F_r211) 43 0 I_r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n210 (hP : PatsOK PATS) : Ext F_r211 43 0 3 :=
  (runS hP V_r211.down c_w239.down (by decide) (by decide))

private noncomputable def F_r212 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 2)]
private noncomputable def I_r212 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 394684681214), (394684681216, 394684681218), (394684681220, 394684681232), (394684681236, 394684681237), (394684681239, 394684681242), (394684681244, 394684681245), (424177547235, 424177547236), (424177547238, 424177547241), (424177547243, 424177547244), (424177547248, 424177547260), (424177547262, 424177547264), (424177547266, 818862228449), (818862228451, 818862228453), (818862228455, 818862228467), (818862228471, 818862228472), (818862228474, 818862228477), (818862228479, 818862228480)]
private noncomputable def V_r212 : PLift (RootS F_r212 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 2)] I_r212 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w240 : PLift ((goW PATS 3 F_r212 (pp F_r212) (ps F_r212) 43 0 I_r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n211 (hP : PatsOK PATS) : Ext F_r212 43 0 3 :=
  (runS hP V_r212.down c_w240.down (by decide) (by decide))

private noncomputable def F_r213 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 3)]
private noncomputable def I_r213 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 16182547184774), (16182547184776, 16182547184778), (16182547184780, 16182547184792), (16182547184796, 16182547184797), (16182547184799, 16182547184802), (16182547184804, 16182547184805), (17391279436635, 17391279436636), (17391279436638, 17391279436641), (17391279436643, 17391279436644), (17391279436648, 17391279436660), (17391279436662, 17391279436664), (17391279436666, 33573826621409), (33573826621411, 33573826621413), (33573826621415, 33573826621427), (33573826621431, 33573826621432), (33573826621434, 33573826621437), (33573826621439, 33573826621440)]
private noncomputable def V_r213 : PLift (RootS F_r213 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 3)] I_r213 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w241 : PLift ((goW PATS 3 F_r213 (pp F_r213) (ps F_r213) 43 0 I_r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n212 (hP : PatsOK PATS) : Ext F_r213 43 0 3 :=
  (runS hP V_r213.down c_w241.down (by decide) (by decide))

private noncomputable def F_r214 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 4)]
private noncomputable def I_r214 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 663484909830734), (663484909830736, 663484909830738), (663484909830740, 663484909830752), (663484909830756, 663484909830757), (663484909830759, 663484909830762), (663484909830764, 663484909830765), (713042456902035, 713042456902036), (713042456902038, 713042456902041), (713042456902043, 713042456902044), (713042456902048, 713042456902060), (713042456902062, 713042456902064), (713042456902066, 1376527366732769), (1376527366732771, 1376527366732773), (1376527366732775, 1376527366732787), (1376527366732791, 1376527366732792), (1376527366732794, 1376527366732797), (1376527366732799, 1376527366732800)]
private noncomputable def V_r214 : PLift (RootS F_r214 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (41, 4)] I_r214 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w242 : PLift ((goW PATS 3 F_r214 (pp F_r214) (ps F_r214) 43 0 I_r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n213 (hP : PatsOK PATS) : Ext F_r214 43 0 3 :=
  (runS hP V_r214.down c_w242.down (by decide) (by decide))

private noncomputable def F_r215 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 1)]
private noncomputable def I_r215 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 10060698704), (10060698706, 10060698708), (10060698710, 10060698722), (10060698726, 10060698727), (10060698729, 10060698732), (10060698734, 10060698735), (10850466705, 10850466706), (10850466708, 10850466711), (10850466713, 10850466714), (10850466718, 10850466730), (10850466732, 10850466734), (10850466736, 20911165409), (20911165411, 20911165413), (20911165415, 20911165427), (20911165431, 20911165432), (20911165434, 20911165437), (20911165439, 20911165440)]
private noncomputable def V_r215 : PLift (RootS F_r215 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 1)] I_r215 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w243 : PLift ((goW PATS 3 F_r215 (pp F_r215) (ps F_r215) 45 0 I_r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n214 (hP : PatsOK PATS) : Ext F_r215 45 0 3 :=
  (runS hP V_r215.down c_w243.down (by decide) (by decide))

private noncomputable def F_r216 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 2)]
private noncomputable def I_r216 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 433085299334), (433085299336, 433085299338), (433085299340, 433085299352), (433085299356, 433085299357), (433085299359, 433085299362), (433085299364, 433085299365), (466570068315, 466570068316), (466570068318, 466570068321), (466570068323, 466570068324), (466570068328, 466570068340), (466570068342, 466570068344), (466570068346, 899655367649), (899655367651, 899655367653), (899655367655, 899655367667), (899655367671, 899655367672), (899655367674, 899655367677), (899655367679, 899655367680)]
private noncomputable def V_r216 : PLift (RootS F_r216 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 2)] I_r216 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w244 : PLift ((goW PATS 3 F_r216 (pp F_r216) (ps F_r216) 45 0 I_r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n215 (hP : PatsOK PATS) : Ext F_r216 45 0 3 :=
  (runS hP V_r216.down c_w244.down (by decide) (by decide))

private noncomputable def F_r217 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 3)]
private noncomputable def I_r217 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 18623143126424), (18623143126426, 18623143126428), (18623143126430, 18623143126442), (18623143126446, 18623143126447), (18623143126449, 18623143126452), (18623143126454, 18623143126455), (20062512937545, 20062512937546), (20062512937548, 20062512937551), (20062512937553, 20062512937554), (20062512937558, 20062512937570), (20062512937572, 20062512937574), (20062512937576, 38685656063969), (38685656063971, 38685656063973), (38685656063975, 38685656063987), (38685656063991, 38685656063992), (38685656063994, 38685656063997), (38685656063999, 38685656064000)]
private noncomputable def V_r217 : PLift (RootS F_r217 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 3)] I_r217 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w245 : PLift ((goW PATS 3 F_r217 (pp F_r217) (ps F_r217) 45 0 I_r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n216 (hP : PatsOK PATS) : Ext F_r217 45 0 3 :=
  (runS hP V_r217.down c_w245.down (by decide) (by decide))

private noncomputable def F_r218 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 4)]
private noncomputable def I_r218 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 800795629691294), (800795629691296, 800795629691298), (800795629691300, 800795629691312), (800795629691316, 800795629691317), (800795629691319, 800795629691322), (800795629691324, 800795629691325), (862688056314435, 862688056314436), (862688056314438, 862688056314441), (862688056314443, 862688056314444), (862688056314448, 862688056314460), (862688056314462, 862688056314464), (862688056314466, 1663483686005729), (1663483686005731, 1663483686005733), (1663483686005735, 1663483686005747), (1663483686005751, 1663483686005752), (1663483686005754, 1663483686005757), (1663483686005759, 1663483686005760)]
private noncomputable def V_r218 : PLift (RootS F_r218 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 1), (43, 4)] I_r218 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w246 : PLift ((goW PATS 3 F_r218 (pp F_r218) (ps F_r218) 45 0 I_r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n217 (hP : PatsOK PATS) : Ext F_r218 45 0 3 :=
  (runS hP V_r218.down c_w246.down (by decide) (by decide))

private noncomputable def c_w247 : PLift ((goW PATS 4 F_r210 (pp F_r210) (ps F_r210) 45 0 I_r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n218 (hP : PatsOK PATS) : Ext F_r210 39 0 4 :=
  (ext_split (ext_split (runS hP V_r210.down c_w238.down (by decide) (by decide)) (ext_peel (fs := F_r210) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r210) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n210 hP, n211 hP, n212 hP, n213 hP]) (by decide))) (ext_split (ext_peel (fs := F_r210) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r210) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n214 hP, n215 hP, n216 hP, n217 hP]) (by decide)) (runS hP V_r210.down c_w247.down (by decide) (by decide))))

private noncomputable def F_r219 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 2)]
private noncomputable def I_r219 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6925288724), (6925288726, 6925288728), (6925288730, 6925288742), (6925288746, 6925288747), (6925288749, 6925288752), (6925288754, 6925288755), (7822429485, 7822429486), (7822429488, 7822429491), (7822429493, 7822429494), (7822429498, 7822429510), (7822429512, 7822429514), (7822429516, 14747718209), (14747718211, 14747718213), (14747718215, 14747718227), (14747718231, 14747718232), (14747718234, 14747718237), (14747718239, 14747718240)]
private noncomputable def V_r219 : PLift (RootS F_r219 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 2)] I_r219 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w248 : PLift ((goW PATS 4 F_r219 (pp F_r219) (ps F_r219) 39 43 I_r219 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w249 : PLift ((goW PATS 4 F_r219 (pp F_r219) (ps F_r219) 43 0 I_r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n219 (hP : PatsOK PATS) : Ext F_r219 39 0 4 :=
  (ext_split (runS hP V_r219.down c_w248.down (by decide) (by decide)) (runS hP V_r219.down c_w249.down (by decide) (by decide)))

private noncomputable def F_r220 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 3)]
private noncomputable def I_r220 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 214698803054), (214698803056, 214698803058), (214698803060, 214698803072), (214698803076, 214698803077), (214698803079, 214698803082), (214698803084, 214698803085), (242495314035, 242495314036), (242495314038, 242495314041), (242495314043, 242495314044), (242495314048, 242495314060), (242495314062, 242495314064), (242495314066, 457194117089), (457194117091, 457194117093), (457194117095, 457194117107), (457194117111, 457194117112), (457194117114, 457194117117), (457194117119, 457194117120)]
private noncomputable def V_r220 : PLift (RootS F_r220 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 3)] I_r220 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w250 : PLift ((goW PATS 4 F_r220 (pp F_r220) (ps F_r220) 39 0 I_r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n220 (hP : PatsOK PATS) : Ext F_r220 39 0 4 :=
  (runS hP V_r220.down c_w250.down (by decide) (by decide))

private noncomputable def F_r221 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 4)]
private noncomputable def I_r221 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6655677747284), (6655677747286, 6655677747288), (6655677747290, 6655677747302), (6655677747306, 6655677747307), (6655677747309, 6655677747312), (6655677747314, 6655677747315), (7517354735085, 7517354735086), (7517354735088, 7517354735091), (7517354735093, 7517354735094), (7517354735098, 7517354735110), (7517354735112, 7517354735114), (7517354735116, 14173032482369), (14173032482371, 14173032482373), (14173032482375, 14173032482387), (14173032482391, 14173032482392), (14173032482394, 14173032482397), (14173032482399, 14173032482400)]
private noncomputable def V_r221 : PLift (RootS F_r221 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 4)] I_r221 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w251 : PLift ((goW PATS 4 F_r221 (pp F_r221) (ps F_r221) 39 0 I_r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n221 (hP : PatsOK PATS) : Ext F_r221 39 0 4 :=
  (runS hP V_r221.down c_w251.down (by decide) (by decide))

private noncomputable def F_r222 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 5)]
private noncomputable def I_r222 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 206326025018414), (206326025018416, 206326025018418), (206326025018420, 206326025018432), (206326025018436, 206326025018437), (206326025018439, 206326025018442), (206326025018444, 206326025018445), (233037996787635, 233037996787636), (233037996787638, 233037996787641), (233037996787643, 233037996787644), (233037996787648, 233037996787660), (233037996787662, 233037996787664), (233037996787666, 439364021806049), (439364021806051, 439364021806053), (439364021806055, 439364021806067), (439364021806071, 439364021806072), (439364021806074, 439364021806077), (439364021806079, 439364021806080)]
private noncomputable def V_r222 : PLift (RootS F_r222 [(3, 1), (5, 1), (13, 4), (19, 1), (31, 5)] I_r222 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w252 : PLift ((goW PATS 4 F_r222 (pp F_r222) (ps F_r222) 39 0 I_r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n222 (hP : PatsOK PATS) : Ext F_r222 39 0 4 :=
  (runS hP V_r222.down c_w252.down (by decide) (by decide))

private noncomputable def F_r223 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1)]
private noncomputable def I_r223 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4259191832), (4259191834, 4259191836), (4259191838, 4259191850), (4259191854, 4259191855), (4259191857, 4259191860), (4259191862, 4259191863), (4794392265, 4794392266), (4794392268, 4794392271), (4794392273, 4794392274), (4794392278, 4794392290), (4794392292, 4794392294), (4794392296, 9053584097), (9053584099, 9053584101), (9053584103, 9053584115), (9053584119, 9053584120), (9053584122, 9053584125), (9053584127, 9053584128)]
private noncomputable def V_r223 : PLift (RootS F_r223 [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1)] I_r223 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w253 : PLift ((goW PATS 4 F_r223 (pp F_r223) (ps F_r223) 39 41 I_r223 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def F_r224 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1), (41, 1)]
private noncomputable def I_r224 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 183680450480), (183680450482, 183680450484), (183680450486, 183680450498), (183680450502, 183680450503), (183680450505, 183680450508), (183680450510, 183680450511), (196570082865, 196570082866), (196570082868, 196570082871), (196570082873, 196570082874), (196570082878, 196570082890), (196570082892, 196570082894), (196570082896, 380250533345), (380250533347, 380250533349), (380250533351, 380250533363), (380250533367, 380250533368), (380250533370, 380250533373), (380250533375, 380250533376)]
private noncomputable def V_r224 : PLift (RootS F_r224 [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1), (41, 1)] I_r224 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w254 : PLift ((goW PATS 3 F_r224 (pp F_r224) (ps F_r224) 43 0 I_r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n223 (hP : PatsOK PATS) : Ext F_r224 43 0 3 :=
  (runS hP V_r224.down c_w254.down (by decide) (by decide))

private noncomputable def F_r225 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1), (41, 2)]
private noncomputable def I_r225 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 7539952055048), (7539952055050, 7539952055052), (7539952055054, 7539952055066), (7539952055070, 7539952055071), (7539952055073, 7539952055076), (7539952055078, 7539952055079), (8059373397465, 8059373397466), (8059373397468, 8059373397471), (8059373397473, 8059373397474), (8059373397478, 8059373397490), (8059373397492, 8059373397494), (8059373397496, 15599325452513), (15599325452515, 15599325452517), (15599325452519, 15599325452531), (15599325452535, 15599325452536), (15599325452538, 15599325452541), (15599325452543, 15599325452544)]
private noncomputable def V_r225 : PLift (RootS F_r225 [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1), (41, 2)] I_r225 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w255 : PLift ((goW PATS 3 F_r225 (pp F_r225) (ps F_r225) 43 0 I_r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n224 (hP : PatsOK PATS) : Ext F_r225 43 0 3 :=
  (runS hP V_r225.down c_w255.down (by decide) (by decide))

private noncomputable def F_r226 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 1), (41, 3)]
private noncomputable def I_r226 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 23778955141724), (23778955141726, 23778955141728), (23778955141730, 23778955141742), (23778955141746, 23778955141747), (23778955141749, 23778955141752), (23778955141754, 23778955141755), (25418023792005, 25418023792006), (25418023792008, 25418023792011), (25418023792013, 25418023792014), (25418023792018, 25418023792030), (25418023792032, 25418023792034), (25418023792036, 49196978933729), (49196978933731, 49196978933733), (49196978933735, 49196978933747), (49196978933751, 49196978933752), (49196978933754, 49196978933757), (49196978933759, 49196978933760)]
private noncomputable def V_r226 : PLift (RootS F_r226 [(3, 1), (5, 1), (13, 3), (19, 2), (31, 1), (41, 3)] I_r226 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w256 : PLift ((goW PATS 3 F_r226 (pp F_r226) (ps F_r226) 43 0 I_r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n225 (hP : PatsOK PATS) : Ext F_r226 43 0 3 :=
  (runS hP V_r226.down c_w256.down (by decide) (by decide))

private noncomputable def c_w257 : PLift ((goW PATS 4 F_r223 (pp F_r223) (ps F_r223) 43 0 I_r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n226 (hP : PatsOK PATS) : Ext F_r223 39 0 4 :=
  (ext_split (runS hP V_r223.down c_w253.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r223) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r223) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n223 hP, n224 hP, n225 hP]) (by decide)) (runS hP V_r223.down c_w257.down (by decide) (by decide))))

private noncomputable def F_r227 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 2)]
private noncomputable def I_r227 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 132317872226), (132317872228, 132317872230), (132317872232, 132317872244), (132317872248, 132317872249), (132317872251, 132317872254), (132317872256, 132317872257), (148626160215, 148626160216), (148626160218, 148626160221), (148626160223, 148626160224), (148626160228, 148626160240), (148626160242, 148626160244), (148626160246, 280944032441), (280944032443, 280944032445), (280944032447, 280944032459), (280944032463, 280944032464), (280944032466, 280944032469), (280944032471, 280944032472)]
private noncomputable def V_r227 : PLift (RootS F_r227 [(3, 1), (5, 1), (13, 4), (19, 2), (31, 2)] I_r227 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w258 : PLift ((goW PATS 4 F_r227 (pp F_r227) (ps F_r227) 39 43 I_r227 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w259 : PLift ((goW PATS 4 F_r227 (pp F_r227) (ps F_r227) 43 0 I_r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n227 (hP : PatsOK PATS) : Ext F_r227 39 0 4 :=
  (ext_split (runS hP V_r227.down c_w258.down (by decide) (by decide)) (runS hP V_r227.down c_w259.down (by decide) (by decide)))

private noncomputable def F_r228 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 3)]
private noncomputable def I_r228 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 4102136964440), (4102136964442, 4102136964444), (4102136964446, 4102136964458), (4102136964462, 4102136964463), (4102136964465, 4102136964468), (4102136964470, 4102136964471), (4607410966665, 4607410966666), (4607410966668, 4607410966671), (4607410966673, 4607410966674), (4607410966678, 4607410966690), (4607410966692, 4607410966694), (4607410966696, 8709547931105), (8709547931107, 8709547931109), (8709547931111, 8709547931123), (8709547931127, 8709547931128), (8709547931130, 8709547931133), (8709547931135, 8709547931136)]
private noncomputable def V_r228 : PLift (RootS F_r228 [(3, 1), (5, 1), (13, 4), (19, 2), (31, 3)] I_r228 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w260 : PLift ((goW PATS 4 F_r228 (pp F_r228) (ps F_r228) 39 0 I_r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n228 (hP : PatsOK PATS) : Ext F_r228 39 0 4 :=
  (runS hP V_r228.down c_w260.down (by decide) (by decide))

private noncomputable def F_r229 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 4)]
private noncomputable def I_r229 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 127166528823074), (127166528823076, 127166528823078), (127166528823080, 127166528823092), (127166528823096, 127166528823097), (127166528823099, 127166528823102), (127166528823104, 127166528823105), (142829739966615, 142829739966616), (142829739966618, 142829739966621), (142829739966623, 142829739966624), (142829739966628, 142829739966640), (142829739966642, 142829739966644), (142829739966646, 269996268789689), (269996268789691, 269996268789693), (269996268789695, 269996268789707), (269996268789711, 269996268789712), (269996268789714, 269996268789717), (269996268789719, 269996268789720)]
private noncomputable def V_r229 : PLift (RootS F_r229 [(3, 1), (5, 1), (13, 4), (19, 2), (31, 4)] I_r229 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w261 : PLift ((goW PATS 4 F_r229 (pp F_r229) (ps F_r229) 39 0 I_r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n229 (hP : PatsOK PATS) : Ext F_r229 39 0 4 :=
  (runS hP V_r229.down c_w261.down (by decide) (by decide))

private noncomputable def F_r230 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 3), (31, 1)]
private noncomputable def I_r230 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 80948408054), (80948408056, 80948408058), (80948408060, 80948408072), (80948408076, 80948408077), (80948408079, 80948408082), (80948408084, 80948408085), (91093453035, 91093453036), (91093453038, 91093453041), (91093453043, 91093453044), (91093453048, 91093453060), (91093453062, 91093453064), (91093453066, 172041861089), (172041861091, 172041861093), (172041861095, 172041861107), (172041861111, 172041861112), (172041861114, 172041861117), (172041861119, 172041861120)]
private noncomputable def V_r230 : PLift (RootS F_r230 [(3, 1), (5, 1), (13, 4), (19, 3), (31, 1)] I_r230 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w262 : PLift ((goW PATS 4 F_r230 (pp F_r230) (ps F_r230) 39 0 I_r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n230 (hP : PatsOK PATS) : Ext F_r230 39 0 4 :=
  (runS hP V_r230.down c_w262.down (by decide) (by decide))

private noncomputable def F_r231 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 3), (31, 2)]
private noncomputable def I_r231 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2514776958764), (2514776958766, 2514776958768), (2514776958770, 2514776958782), (2514776958786, 2514776958787), (2514776958789, 2514776958792), (2514776958794, 2514776958795), (2823897044085, 2823897044086), (2823897044088, 2823897044091), (2823897044093, 2823897044094), (2823897044098, 2823897044110), (2823897044112, 2823897044114), (2823897044116, 5338674002849), (5338674002851, 5338674002853), (5338674002855, 5338674002867), (5338674002871, 5338674002872), (5338674002874, 5338674002877), (5338674002879, 5338674002880)]
private noncomputable def V_r231 : PLift (RootS F_r231 [(3, 1), (5, 1), (13, 4), (19, 3), (31, 2)] I_r231 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w263 : PLift ((goW PATS 4 F_r231 (pp F_r231) (ps F_r231) 39 0 I_r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n231 (hP : PatsOK PATS) : Ext F_r231 39 0 4 :=
  (runS hP V_r231.down c_w263.down (by decide) (by decide))

private noncomputable def F_r232 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 3), (31, 3)]
private noncomputable def I_r232 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 77963462030774), (77963462030776, 77963462030778), (77963462030780, 77963462030792), (77963462030796, 77963462030797), (77963462030799, 77963462030802), (77963462030804, 77963462030805), (87540808366635, 87540808366636), (87540808366638, 87540808366641), (87540808366643, 87540808366644), (87540808366648, 87540808366660), (87540808366662, 87540808366664), (87540808366666, 165504270397409), (165504270397411, 165504270397413), (165504270397415, 165504270397427), (165504270397431, 165504270397432), (165504270397434, 165504270397437), (165504270397439, 165504270397440)]
private noncomputable def V_r232 : PLift (RootS F_r232 [(3, 1), (5, 1), (13, 4), (19, 3), (31, 3)] I_r232 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w264 : PLift ((goW PATS 4 F_r232 (pp F_r232) (ps F_r232) 39 0 I_r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n232 (hP : PatsOK PATS) : Ext F_r232 39 0 4 :=
  (runS hP V_r232.down c_w264.down (by decide) (by decide))

private noncomputable def F_r233 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 4), (31, 1)]
private noncomputable def I_r233 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1538043516272), (1538043516274, 1538043516276), (1538043516278, 1538043516290), (1538043516294, 1538043516295), (1538043516297, 1538043516300), (1538043516302, 1538043516303), (1730775607665, 1730775607666), (1730775607668, 1730775607671), (1730775607673, 1730775607674), (1730775607678, 1730775607690), (1730775607692, 1730775607694), (1730775607696, 3268819123937), (3268819123939, 3268819123941), (3268819123943, 3268819123955), (3268819123959, 3268819123960), (3268819123962, 3268819123965), (3268819123967, 3268819123968)]
private noncomputable def V_r233 : PLift (RootS F_r233 [(3, 1), (5, 1), (13, 4), (19, 4), (31, 1)] I_r233 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w265 : PLift ((goW PATS 4 F_r233 (pp F_r233) (ps F_r233) 39 0 I_r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n233 (hP : PatsOK PATS) : Ext F_r233 39 0 4 :=
  (runS hP V_r233.down c_w265.down (by decide) (by decide))

private noncomputable def F_r234 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 4), (31, 2)]
private noncomputable def I_r234 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 47781499602986), (47781499602988, 47781499602990), (47781499602992, 47781499603004), (47781499603008, 47781499603009), (47781499603011, 47781499603014), (47781499603016, 47781499603017), (53654043837615, 53654043837616), (53654043837618, 53654043837621), (53654043837623, 53654043837624), (53654043837628, 53654043837640), (53654043837642, 53654043837644), (53654043837646, 101435543440601), (101435543440603, 101435543440605), (101435543440607, 101435543440619), (101435543440623, 101435543440624), (101435543440626, 101435543440629), (101435543440631, 101435543440632)]
private noncomputable def V_r234 : PLift (RootS F_r234 [(3, 1), (5, 1), (13, 4), (19, 4), (31, 2)] I_r234 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w266 : PLift ((goW PATS 4 F_r234 (pp F_r234) (ps F_r234) 39 0 I_r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n234 (hP : PatsOK PATS) : Ext F_r234 39 0 4 :=
  (runS hP V_r234.down c_w266.down (by decide) (by decide))

private noncomputable def F_r235 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (19, 5), (31, 1)]
private noncomputable def I_r235 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 29222850572414), (29222850572416, 29222850572418), (29222850572420, 29222850572432), (29222850572436, 29222850572437), (29222850572439, 29222850572442), (29222850572444, 29222850572445), (32884736545635, 32884736545636), (32884736545638, 32884736545641), (32884736545643, 32884736545644), (32884736545648, 32884736545660), (32884736545662, 32884736545664), (32884736545666, 62107587118049), (62107587118051, 62107587118053), (62107587118055, 62107587118067), (62107587118071, 62107587118072), (62107587118074, 62107587118077), (62107587118079, 62107587118080)]
private noncomputable def V_r235 : PLift (RootS F_r235 [(3, 1), (5, 1), (13, 4), (19, 5), (31, 1)] I_r235 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w267 : PLift ((goW PATS 4 F_r235 (pp F_r235) (ps F_r235) 39 0 I_r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n235 (hP : PatsOK PATS) : Ext F_r235 39 0 4 :=
  (runS hP V_r235.down c_w267.down (by decide) (by decide))

private noncomputable def F_r236 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 1), (31, 1)]
private noncomputable def I_r236 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2897940554), (2897940556, 2897940558), (2897940560, 2897940572), (2897940576, 2897940577), (2897940579, 2897940582), (2897940584, 2897940585), (3280373655, 3280373656), (3280373658, 3280373661), (3280373663, 3280373664), (3280373668, 3280373680), (3280373682, 3280373684), (3280373686, 6178314209), (6178314211, 6178314213), (6178314215, 6178314227), (6178314231, 6178314232), (6178314234, 6178314237), (6178314239, 6178314240)]
private noncomputable def V_r236 : PLift (RootS F_r236 [(3, 1), (5, 1), (13, 5), (19, 1), (31, 1)] I_r236 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w268 : PLift ((goW PATS 4 F_r236 (pp F_r236) (ps F_r236) 39 43 I_r236 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w269 : PLift ((goW PATS 4 F_r236 (pp F_r236) (ps F_r236) 43 0 I_r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n236 (hP : PatsOK PATS) : Ext F_r236 39 0 4 :=
  (ext_split (runS hP V_r236.down c_w268.down (by decide) (by decide)) (runS hP V_r236.down c_w269.down (by decide) (by decide)))

private noncomputable def F_r237 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 1), (31, 2)]
private noncomputable def I_r237 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 90029230424), (90029230426, 90029230428), (90029230430, 90029230442), (90029230446, 90029230447), (90029230449, 90029230452), (90029230454, 90029230455), (101691583305, 101691583306), (101691583308, 101691583311), (101691583313, 101691583314), (101691583318, 101691583330), (101691583332, 101691583334), (101691583336, 191720813729), (191720813731, 191720813733), (191720813735, 191720813747), (191720813751, 191720813752), (191720813754, 191720813757), (191720813759, 191720813760)]
private noncomputable def V_r237 : PLift (RootS F_r237 [(3, 1), (5, 1), (13, 5), (19, 1), (31, 2)] I_r237 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w270 : PLift ((goW PATS 4 F_r237 (pp F_r237) (ps F_r237) 39 0 I_r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n237 (hP : PatsOK PATS) : Ext F_r237 39 0 4 :=
  (runS hP V_r237.down c_w270.down (by decide) (by decide))

private noncomputable def F_r238 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 1), (31, 3)]
private noncomputable def I_r238 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 2791099216394), (2791099216396, 2791099216398), (2791099216400, 2791099216412), (2791099216416, 2791099216417), (2791099216419, 2791099216422), (2791099216424, 2791099216425), (3152439082455, 3152439082456), (3152439082458, 3152439082461), (3152439082463, 3152439082464), (3152439082468, 3152439082480), (3152439082482, 3152439082484), (3152439082486, 5943538298849), (5943538298851, 5943538298853), (5943538298855, 5943538298867), (5943538298871, 5943538298872), (5943538298874, 5943538298877), (5943538298879, 5943538298880)]
private noncomputable def V_r238 : PLift (RootS F_r238 [(3, 1), (5, 1), (13, 5), (19, 1), (31, 3)] I_r238 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w271 : PLift ((goW PATS 4 F_r238 (pp F_r238) (ps F_r238) 39 0 I_r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n238 (hP : PatsOK PATS) : Ext F_r238 39 0 4 :=
  (runS hP V_r238.down c_w271.down (by decide) (by decide))

private noncomputable def F_r239 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 1), (31, 4)]
private noncomputable def I_r239 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 86524268781464), (86524268781466, 86524268781468), (86524268781470, 86524268781482), (86524268781486, 86524268781487), (86524268781489, 86524268781492), (86524268781494, 86524268781495), (97725611556105, 97725611556106), (97725611556108, 97725611556111), (97725611556113, 97725611556114), (97725611556118, 97725611556130), (97725611556132, 97725611556134), (97725611556136, 184249880337569), (184249880337571, 184249880337573), (184249880337575, 184249880337587), (184249880337591, 184249880337592), (184249880337594, 184249880337597), (184249880337599, 184249880337600)]
private noncomputable def V_r239 : PLift (RootS F_r239 [(3, 1), (5, 1), (13, 5), (19, 1), (31, 4)] I_r239 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w272 : PLift ((goW PATS 4 F_r239 (pp F_r239) (ps F_r239) 39 0 I_r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n239 (hP : PatsOK PATS) : Ext F_r239 39 0 4 :=
  (runS hP V_r239.down c_w272.down (by decide) (by decide))

private noncomputable def F_r240 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 2), (31, 1)]
private noncomputable def I_r240 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 55369786796), (55369786798, 55369786800), (55369786802, 55369786814), (55369786818, 55369786819), (55369786821, 55369786824), (55369786826, 55369786827), (62327099445, 62327099446), (62327099448, 62327099451), (62327099453, 62327099454), (62327099458, 62327099470), (62327099472, 62327099474), (62327099476, 117696886241), (117696886243, 117696886245), (117696886247, 117696886259), (117696886263, 117696886264), (117696886266, 117696886269), (117696886271, 117696886272)]
private noncomputable def V_r240 : PLift (RootS F_r240 [(3, 1), (5, 1), (13, 5), (19, 2), (31, 1)] I_r240 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w273 : PLift ((goW PATS 4 F_r240 (pp F_r240) (ps F_r240) 39 0 I_r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n240 (hP : PatsOK PATS) : Ext F_r240 39 0 4 :=
  (runS hP V_r240.down c_w273.down (by decide) (by decide))

private noncomputable def F_r241 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 2), (31, 2)]
private noncomputable def I_r241 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1720141419302), (1720141419304, 1720141419306), (1720141419308, 1720141419320), (1720141419324, 1720141419325), (1720141419327, 1720141419330), (1720141419332, 1720141419333), (1932140082795, 1932140082796), (1932140082798, 1932140082801), (1932140082803, 1932140082804), (1932140082808, 1932140082820), (1932140082822, 1932140082824), (1932140082826, 3652281502097), (3652281502099, 3652281502101), (3652281502103, 3652281502115), (3652281502119, 3652281502120), (3652281502122, 3652281502125), (3652281502127, 3652281502128)]
private noncomputable def V_r241 : PLift (RootS F_r241 [(3, 1), (5, 1), (13, 5), (19, 2), (31, 2)] I_r241 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w274 : PLift ((goW PATS 4 F_r241 (pp F_r241) (ps F_r241) 39 0 I_r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n241 (hP : PatsOK PATS) : Ext F_r241 39 0 4 :=
  (runS hP V_r241.down c_w274.down (by decide) (by decide))

private noncomputable def F_r242 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 2), (31, 3)]
private noncomputable def I_r242 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 53328062026988), (53328062026990, 53328062026992), (53328062026994, 53328062027006), (53328062027010, 53328062027011), (53328062027013, 53328062027016), (53328062027018, 53328062027019), (59896342566645, 59896342566646), (59896342566648, 59896342566651), (59896342566653, 59896342566654), (59896342566658, 59896342566670), (59896342566672, 59896342566674), (59896342566676, 113224404593633), (113224404593635, 113224404593637), (113224404593639, 113224404593651), (113224404593655, 113224404593656), (113224404593658, 113224404593661), (113224404593663, 113224404593664)]
private noncomputable def V_r242 : PLift (RootS F_r242 [(3, 1), (5, 1), (13, 5), (19, 2), (31, 3)] I_r242 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w275 : PLift ((goW PATS 4 F_r242 (pp F_r242) (ps F_r242) 39 0 I_r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n242 (hP : PatsOK PATS) : Ext F_r242 39 0 4 :=
  (runS hP V_r242.down c_w275.down (by decide) (by decide))

private noncomputable def F_r243 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 3), (31, 1)]
private noncomputable def I_r243 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1052334865394), (1052334865396, 1052334865398), (1052334865400, 1052334865412), (1052334865416, 1052334865417), (1052334865419, 1052334865422), (1052334865424, 1052334865425), (1184214889455, 1184214889456), (1184214889458, 1184214889461), (1184214889463, 1184214889464), (1184214889468, 1184214889480), (1184214889482, 1184214889484), (1184214889486, 2236549754849), (2236549754851, 2236549754853), (2236549754855, 2236549754867), (2236549754871, 2236549754872), (2236549754874, 2236549754877), (2236549754879, 2236549754880)]
private noncomputable def V_r243 : PLift (RootS F_r243 [(3, 1), (5, 1), (13, 5), (19, 3), (31, 1)] I_r243 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w276 : PLift ((goW PATS 4 F_r243 (pp F_r243) (ps F_r243) 39 0 I_r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n243 (hP : PatsOK PATS) : Ext F_r243 39 0 4 :=
  (runS hP V_r243.down c_w276.down (by decide) (by decide))

private noncomputable def F_r244 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 3), (31, 2)]
private noncomputable def I_r244 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 32692273007984), (32692273007986, 32692273007988), (32692273007990, 32692273008002), (32692273008006, 32692273008007), (32692273008009, 32692273008012), (32692273008014, 32692273008015), (36710661573105, 36710661573106), (36710661573108, 36710661573111), (36710661573113, 36710661573114), (36710661573118, 36710661573130), (36710661573132, 36710661573134), (36710661573136, 69402934581089), (69402934581091, 69402934581093), (69402934581095, 69402934581107), (69402934581111, 69402934581112), (69402934581114, 69402934581117), (69402934581119, 69402934581120)]
private noncomputable def V_r244 : PLift (RootS F_r244 [(3, 1), (5, 1), (13, 5), (19, 3), (31, 2)] I_r244 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w277 : PLift ((goW PATS 4 F_r244 (pp F_r244) (ps F_r244) 39 0 I_r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n244 (hP : PatsOK PATS) : Ext F_r244 39 0 4 :=
  (runS hP V_r244.down c_w277.down (by decide) (by decide))

private noncomputable def F_r245 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 4), (31, 1)]
private noncomputable def I_r245 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 19994671358756), (19994671358758, 19994671358760), (19994671358762, 19994671358774), (19994671358778, 19994671358779), (19994671358781, 19994671358784), (19994671358786, 19994671358787), (22500082899645, 22500082899646), (22500082899648, 22500082899651), (22500082899653, 22500082899654), (22500082899658, 22500082899670), (22500082899672, 22500082899674), (22500082899676, 42494754258401), (42494754258403, 42494754258405), (42494754258407, 42494754258419), (42494754258423, 42494754258424), (42494754258426, 42494754258429), (42494754258431, 42494754258432)]
private noncomputable def V_r245 : PLift (RootS F_r245 [(3, 1), (5, 1), (13, 5), (19, 4), (31, 1)] I_r245 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w278 : PLift ((goW PATS 4 F_r245 (pp F_r245) (ps F_r245) 39 0 I_r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n245 (hP : PatsOK PATS) : Ext F_r245 39 0 4 :=
  (runS hP V_r245.down c_w278.down (by decide) (by decide))

private noncomputable def F_r246 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (19, 5), (31, 1)]
private noncomputable def I_r246 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 379899064732634), (379899064732636, 379899064732638), (379899064732640, 379899064732652), (379899064732656, 379899064732657), (379899064732659, 379899064732662), (379899064732664, 379899064732665), (427501575093255, 427501575093256), (427501575093258, 427501575093261), (427501575093263, 427501575093264), (427501575093268, 427501575093280), (427501575093282, 427501575093284), (427501575093286, 807400639825889), (807400639825891, 807400639825893), (807400639825895, 807400639825907), (807400639825911, 807400639825912), (807400639825914, 807400639825917), (807400639825919, 807400639825920)]
private noncomputable def V_r246 : PLift (RootS F_r246 [(3, 1), (5, 1), (13, 5), (19, 5), (31, 1)] I_r246 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w279 : PLift ((goW PATS 4 F_r246 (pp F_r246) (ps F_r246) 39 0 I_r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n246 (hP : PatsOK PATS) : Ext F_r246 39 0 4 :=
  (runS hP V_r246.down c_w279.down (by decide) (by decide))

private noncomputable def F_r247 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 1), (31, 1)]
private noncomputable def I_r247 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 37673242934), (37673242936, 37673242938), (37673242940, 37673242952), (37673242956, 37673242957), (37673242959, 37673242962), (37673242964, 37673242965), (42644857515, 42644857516), (42644857518, 42644857521), (42644857523, 42644857524), (42644857528, 42644857540), (42644857542, 42644857544), (42644857546, 80318100449), (80318100451, 80318100453), (80318100455, 80318100467), (80318100471, 80318100472), (80318100474, 80318100477), (80318100479, 80318100480)]
private noncomputable def V_r247 : PLift (RootS F_r247 [(3, 1), (5, 1), (13, 6), (19, 1), (31, 1)] I_r247 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w280 : PLift ((goW PATS 4 F_r247 (pp F_r247) (ps F_r247) 39 43 I_r247 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w281 : PLift ((goW PATS 4 F_r247 (pp F_r247) (ps F_r247) 43 0 I_r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n247 (hP : PatsOK PATS) : Ext F_r247 39 0 4 :=
  (ext_split (runS hP V_r247.down c_w280.down (by decide) (by decide)) (runS hP V_r247.down c_w281.down (by decide) (by decide)))

private noncomputable def F_r248 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 1), (31, 2)]
private noncomputable def I_r248 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 1170380472524), (1170380472526, 1170380472528), (1170380472530, 1170380472542), (1170380472546, 1170380472547), (1170380472549, 1170380472552), (1170380472554, 1170380472555), (1321990582965, 1321990582966), (1321990582968, 1321990582971), (1321990582973, 1321990582974), (1321990582978, 1321990582990), (1321990582992, 1321990582994), (1321990582996, 2492371055489), (2492371055491, 2492371055493), (2492371055495, 2492371055507), (2492371055511, 2492371055512), (2492371055514, 2492371055517), (2492371055519, 2492371055520)]
private noncomputable def V_r248 : PLift (RootS F_r248 [(3, 1), (5, 1), (13, 6), (19, 1), (31, 2)] I_r248 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w282 : PLift ((goW PATS 4 F_r248 (pp F_r248) (ps F_r248) 39 0 I_r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n248 (hP : PatsOK PATS) : Ext F_r248 39 0 4 :=
  (runS hP V_r248.down c_w282.down (by decide) (by decide))

private noncomputable def F_r249 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 1), (31, 3)]
private noncomputable def I_r249 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 36284304589814), (36284304589816, 36284304589818), (36284304589820, 36284304589832), (36284304589836, 36284304589837), (36284304589839, 36284304589842), (36284304589844, 36284304589845), (40981708071915, 40981708071916), (40981708071918, 40981708071921), (40981708071923, 40981708071924), (40981708071928, 40981708071940), (40981708071942, 40981708071944), (40981708071946, 77266012661729), (77266012661731, 77266012661733), (77266012661735, 77266012661747), (77266012661751, 77266012661752), (77266012661754, 77266012661757), (77266012661759, 77266012661760)]
private noncomputable def V_r249 : PLift (RootS F_r249 [(3, 1), (5, 1), (13, 6), (19, 1), (31, 3)] I_r249 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w283 : PLift ((goW PATS 4 F_r249 (pp F_r249) (ps F_r249) 39 0 I_r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n249 (hP : PatsOK PATS) : Ext F_r249 39 0 4 :=
  (runS hP V_r249.down c_w283.down (by decide) (by decide))

private noncomputable def F_r250 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 2), (31, 1)]
private noncomputable def I_r250 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 719807521328), (719807521330, 719807521332), (719807521334, 719807521346), (719807521350, 719807521351), (719807521353, 719807521356), (719807521358, 719807521359), (810252292785, 810252292786), (810252292788, 810252292791), (810252292793, 810252292794), (810252292798, 810252292810), (810252292812, 810252292814), (810252292816, 1530059814113), (1530059814115, 1530059814117), (1530059814119, 1530059814131), (1530059814135, 1530059814136), (1530059814138, 1530059814141), (1530059814143, 1530059814144)]
private noncomputable def V_r250 : PLift (RootS F_r250 [(3, 1), (5, 1), (13, 6), (19, 2), (31, 1)] I_r250 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w284 : PLift ((goW PATS 4 F_r250 (pp F_r250) (ps F_r250) 39 0 I_r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n250 (hP : PatsOK PATS) : Ext F_r250 39 0 4 :=
  (runS hP V_r250.down c_w284.down (by decide) (by decide))

private noncomputable def F_r251 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 2), (31, 2)]
private noncomputable def I_r251 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 22361847531290), (22361847531292, 22361847531294), (22361847531296, 22361847531308), (22361847531312, 22361847531313), (22361847531315, 22361847531318), (22361847531320, 22361847531321), (25117821076335, 25117821076336), (25117821076338, 25117821076341), (25117821076343, 25117821076344), (25117821076348, 25117821076360), (25117821076362, 25117821076364), (25117821076366, 47479668607625), (47479668607627, 47479668607629), (47479668607631, 47479668607643), (47479668607647, 47479668607648), (47479668607650, 47479668607653), (47479668607655, 47479668607656)]
private noncomputable def V_r251 : PLift (RootS F_r251 [(3, 1), (5, 1), (13, 6), (19, 2), (31, 2)] I_r251 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w285 : PLift ((goW PATS 4 F_r251 (pp F_r251) (ps F_r251) 39 0 I_r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n251 (hP : PatsOK PATS) : Ext F_r251 39 0 4 :=
  (runS hP V_r251.down c_w285.down (by decide) (by decide))

private noncomputable def F_r252 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 3), (31, 1)]
private noncomputable def I_r252 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 13680358810814), (13680358810816, 13680358810818), (13680358810820, 13680358810832), (13680358810836, 13680358810837), (13680358810839, 13680358810842), (13680358810844, 13680358810845), (15394793562915, 15394793562916), (15394793562918, 15394793562921), (15394793562923, 15394793562924), (15394793562928, 15394793562940), (15394793562942, 15394793562944), (15394793562946, 29075152373729), (29075152373731, 29075152373733), (29075152373735, 29075152373747), (29075152373751, 29075152373752), (29075152373754, 29075152373757), (29075152373759, 29075152373760)]
private noncomputable def V_r252 : PLift (RootS F_r252 [(3, 1), (5, 1), (13, 6), (19, 3), (31, 1)] I_r252 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w286 : PLift ((goW PATS 4 F_r252 (pp F_r252) (ps F_r252) 39 0 I_r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n252 (hP : PatsOK PATS) : Ext F_r252 39 0 4 :=
  (runS hP V_r252.down c_w286.down (by decide) (by decide))

private noncomputable def F_r253 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (19, 4), (31, 1)]
private noncomputable def I_r253 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 259930833311048), (259930833311050, 259930833311052), (259930833311054, 259930833311066), (259930833311070, 259930833311071), (259930833311073, 259930833311076), (259930833311078, 259930833311079), (292501077695385, 292501077695386), (292501077695388, 292501077695391), (292501077695393, 292501077695394), (292501077695398, 292501077695410), (292501077695412, 292501077695414), (292501077695416, 552431911006433), (552431911006435, 552431911006437), (552431911006439, 552431911006451), (552431911006455, 552431911006456), (552431911006458, 552431911006461), (552431911006463, 552431911006464)]
private noncomputable def V_r253 : PLift (RootS F_r253 [(3, 1), (5, 1), (13, 6), (19, 4), (31, 1)] I_r253 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w287 : PLift ((goW PATS 4 F_r253 (pp F_r253) (ps F_r253) 39 0 I_r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n253 (hP : PatsOK PATS) : Ext F_r253 39 0 4 :=
  (runS hP V_r253.down c_w287.down (by decide) (by decide))

private noncomputable def F_r254 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (19, 1), (31, 1)]
private noncomputable def I_r254 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 489752173874), (489752173876, 489752173878), (489752173880, 489752173892), (489752173896, 489752173897), (489752173899, 489752173902), (489752173904, 489752173905), (554383147695, 554383147696), (554383147698, 554383147701), (554383147703, 554383147704), (554383147708, 554383147720), (554383147722, 554383147724), (554383147726, 1044135321569), (1044135321571, 1044135321573), (1044135321575, 1044135321587), (1044135321591, 1044135321592), (1044135321594, 1044135321597), (1044135321599, 1044135321600)]
private noncomputable def V_r254 : PLift (RootS F_r254 [(3, 1), (5, 1), (13, 7), (19, 1), (31, 1)] I_r254 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w288 : PLift ((goW PATS 4 F_r254 (pp F_r254) (ps F_r254) 39 0 I_r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n254 (hP : PatsOK PATS) : Ext F_r254 39 0 4 :=
  (runS hP V_r254.down c_w288.down (by decide) (by decide))

private noncomputable def F_r255 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (19, 1), (31, 2)]
private noncomputable def I_r255 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 15214946619824), (15214946619826, 15214946619828), (15214946619830, 15214946619842), (15214946619846, 15214946619847), (15214946619849, 15214946619852), (15214946619854, 15214946619855), (17185877578545, 17185877578546), (17185877578548, 17185877578551), (17185877578553, 17185877578554), (17185877578558, 17185877578570), (17185877578572, 17185877578574), (17185877578576, 32400824198369), (32400824198371, 32400824198373), (32400824198375, 32400824198387), (32400824198391, 32400824198392), (32400824198394, 32400824198397), (32400824198399, 32400824198400)]
private noncomputable def V_r255 : PLift (RootS F_r255 [(3, 1), (5, 1), (13, 7), (19, 1), (31, 2)] I_r255 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w289 : PLift ((goW PATS 4 F_r255 (pp F_r255) (ps F_r255) 39 0 I_r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n255 (hP : PatsOK PATS) : Ext F_r255 39 0 4 :=
  (runS hP V_r255.down c_w289.down (by decide) (by decide))

private noncomputable def F_r256 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (19, 2), (31, 1)]
private noncomputable def I_r256 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 9357498070244), (9357498070246, 9357498070248), (9357498070250, 9357498070262), (9357498070266, 9357498070267), (9357498070269, 9357498070272), (9357498070274, 9357498070275), (10533279806205, 10533279806206), (10533279806208, 10533279806211), (10533279806213, 10533279806214), (10533279806218, 10533279806230), (10533279806232, 10533279806234), (10533279806236, 19890777876449), (19890777876451, 19890777876453), (19890777876455, 19890777876467), (19890777876471, 19890777876472), (19890777876474, 19890777876477), (19890777876479, 19890777876480)]
private noncomputable def V_r256 : PLift (RootS F_r256 [(3, 1), (5, 1), (13, 7), (19, 2), (31, 1)] I_r256 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w290 : PLift ((goW PATS 4 F_r256 (pp F_r256) (ps F_r256) 39 0 I_r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n256 (hP : PatsOK PATS) : Ext F_r256 39 0 4 :=
  (runS hP V_r256.down c_w290.down (by decide) (by decide))

private noncomputable def F_r257 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (19, 2), (31, 2)]
private noncomputable def I_r257 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 290704026987134), (290704026987136, 290704026987138), (290704026987140, 290704026987152), (290704026987156, 290704026987157), (290704026987159, 290704026987162), (290704026987164, 290704026987165), (326531673992355, 326531673992356), (326531673992358, 326531673992361), (326531673992363, 326531673992364), (326531673992368, 326531673992380), (326531673992382, 326531673992384), (326531673992386, 617235700979489), (617235700979491, 617235700979493), (617235700979495, 617235700979507), (617235700979511, 617235700979512), (617235700979514, 617235700979517), (617235700979519, 617235700979520)]
private noncomputable def V_r257 : PLift (RootS F_r257 [(3, 1), (5, 1), (13, 7), (19, 2), (31, 2)] I_r257 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w291 : PLift ((goW PATS 4 F_r257 (pp F_r257) (ps F_r257) 39 0 I_r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n257 (hP : PatsOK PATS) : Ext F_r257 39 0 4 :=
  (runS hP V_r257.down c_w291.down (by decide) (by decide))

private noncomputable def F_r258 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (19, 3), (31, 1)]
private noncomputable def I_r258 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 177844670101274), (177844670101276, 177844670101278), (177844670101280, 177844670101292), (177844670101296, 177844670101297), (177844670101299, 177844670101302), (177844670101304, 177844670101305), (200132316317895, 200132316317896), (200132316317898, 200132316317901), (200132316317903, 200132316317904), (200132316317908, 200132316317920), (200132316317922, 200132316317924), (200132316317926, 377976986419169), (377976986419171, 377976986419173), (377976986419175, 377976986419187), (377976986419191, 377976986419192), (377976986419194, 377976986419197), (377976986419199, 377976986419200)]
private noncomputable def V_r258 : PLift (RootS F_r258 [(3, 1), (5, 1), (13, 7), (19, 3), (31, 1)] I_r258 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w292 : PLift ((goW PATS 4 F_r258 (pp F_r258) (ps F_r258) 39 0 I_r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n258 (hP : PatsOK PATS) : Ext F_r258 39 0 4 :=
  (runS hP V_r258.down c_w292.down (by decide) (by decide))

private noncomputable def F_r259 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (19, 1), (31, 1)]
private noncomputable def I_r259 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 6366778276094), (6366778276096, 6366778276098), (6366778276100, 6366778276112), (6366778276116, 6366778276117), (6366778276119, 6366778276122), (6366778276124, 6366778276125), (7206980920035, 7206980920036), (7206980920038, 7206980920041), (7206980920043, 7206980920044), (7206980920048, 7206980920060), (7206980920062, 7206980920064), (7206980920066, 13573759196129), (13573759196131, 13573759196133), (13573759196135, 13573759196147), (13573759196151, 13573759196152), (13573759196154, 13573759196157), (13573759196159, 13573759196160)]
private noncomputable def V_r259 : PLift (RootS F_r259 [(3, 1), (5, 1), (13, 8), (19, 1), (31, 1)] I_r259 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w293 : PLift ((goW PATS 4 F_r259 (pp F_r259) (ps F_r259) 39 0 I_r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n259 (hP : PatsOK PATS) : Ext F_r259 39 0 4 :=
  (runS hP V_r259.down c_w293.down (by decide) (by decide))

private noncomputable def F_r260 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (19, 1), (31, 2)]
private noncomputable def I_r260 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 197794306534724), (197794306534726, 197794306534728), (197794306534730, 197794306534742), (197794306534746, 197794306534747), (197794306534749, 197794306534752), (197794306534754, 197794306534755), (223416408521085, 223416408521086), (223416408521088, 223416408521091), (223416408521093, 223416408521094), (223416408521098, 223416408521110), (223416408521112, 223416408521114), (223416408521116, 421210715055809), (421210715055811, 421210715055813), (421210715055815, 421210715055827), (421210715055831, 421210715055832), (421210715055834, 421210715055837), (421210715055839, 421210715055840)]
private noncomputable def V_r260 : PLift (RootS F_r260 [(3, 1), (5, 1), (13, 8), (19, 1), (31, 2)] I_r260 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w294 : PLift ((goW PATS 4 F_r260 (pp F_r260) (ps F_r260) 39 0 I_r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n260 (hP : PatsOK PATS) : Ext F_r260 39 0 4 :=
  (runS hP V_r260.down c_w294.down (by decide) (by decide))

private noncomputable def F_r261 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (19, 2), (31, 1)]
private noncomputable def I_r261 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 121647475206152), (121647475206154, 121647475206156), (121647475206158, 121647475206170), (121647475206174, 121647475206175), (121647475206177, 121647475206180), (121647475206182, 121647475206183), (136932637480665, 136932637480666), (136932637480668, 136932637480671), (136932637480673, 136932637480674), (136932637480678, 136932637480690), (136932637480692, 136932637480694), (136932637480696, 258580112686817), (258580112686819, 258580112686821), (258580112686823, 258580112686835), (258580112686839, 258580112686840), (258580112686842, 258580112686845), (258580112686847, 258580112686848)]
private noncomputable def V_r261 : PLift (RootS F_r261 [(3, 1), (5, 1), (13, 8), (19, 2), (31, 1)] I_r261 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w295 : PLift ((goW PATS 4 F_r261 (pp F_r261) (ps F_r261) 39 0 I_r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n261 (hP : PatsOK PATS) : Ext F_r261 39 0 4 :=
  (runS hP V_r261.down c_w295.down (by decide) (by decide))

private noncomputable def F_r262 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 9), (19, 1), (31, 1)]
private noncomputable def I_r262 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 25), (27, 29), (31, 82768117604954), (82768117604956, 82768117604958), (82768117604960, 82768117604972), (82768117604976, 82768117604977), (82768117604979, 82768117604982), (82768117604984, 82768117604985), (93690751960455, 93690751960456), (93690751960458, 93690751960461), (93690751960463, 93690751960464), (93690751960468, 93690751960480), (93690751960482, 93690751960484), (93690751960486, 176458869565409), (176458869565411, 176458869565413), (176458869565415, 176458869565427), (176458869565431, 176458869565432), (176458869565434, 176458869565437), (176458869565439, 176458869565440)]
private noncomputable def V_r262 : PLift (RootS F_r262 [(3, 1), (5, 1), (13, 9), (19, 1), (31, 1)] I_r262 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w296 : PLift ((goW PATS 4 F_r262 (pp F_r262) (ps F_r262) 39 0 I_r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n262 (hP : PatsOK PATS) : Ext F_r262 39 0 4 :=
  (runS hP V_r262.down c_w296.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false)] 39 4 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  rcases hs4 with ⟨_, rfl, ha4, _⟩
  have key : Ext [(3, 1), (5, 1), (13, e2), (19, e3), (31, e4)] 39 0 4 := by
    rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
    · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 10), (19, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
    interval_cases e2
    · rcases Nat.lt_or_ge 8 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 9), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 7 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n12 hP
        · exact n23 hP
        · exact n28 hP
        · exact n29 hP
        · exact n30 hP
        · exact n31 hP
        · exact n32 hP
      · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 2), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n44 hP
        · exact n55 hP
        · exact n56 hP
        · exact n57 hP
        · exact n58 hP
        · exact n59 hP
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 3), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n70 hP
        · exact n71 hP
        · exact n72 hP
        · exact n73 hP
        · exact n74 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 4), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n75 hP
        · exact n76 hP
        · exact n77 hP
        · exact n78 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 5), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n79 hP
        · exact n80 hP
        · exact n81 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 6), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n82 hP
        · exact n83 hP
        · exact n84 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 7), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n85 hP
        · exact n86 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (19, 8), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n87 hP
    · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 8), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 1), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n100 hP
        · exact n111 hP
        · exact n112 hP
        · exact n113 hP
        · exact n114 hP
        · exact n115 hP
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n126 hP
        · exact n135 hP
        · exact n136 hP
        · exact n137 hP
        · exact n138 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n147 hP
        · exact n148 hP
        · exact n149 hP
        · exact n150 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 4), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n151 hP
        · exact n152 hP
        · exact n153 hP
        · exact n154 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 5), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n155 hP
        · exact n156 hP
        · exact n157 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 6), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n158 hP
        · exact n159 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (19, 7), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n160 hP
    · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n171 hP
        · exact n180 hP
        · exact n181 hP
        · exact n182 hP
        · exact n183 hP
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n192 hP
        · exact n193 hP
        · exact n194 hP
        · exact n195 hP
        · exact n196 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n200 hP
        · exact n201 hP
        · exact n202 hP
        · exact n203 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 4), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n204 hP
        · exact n205 hP
        · exact n206 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n207 hP
        · exact n208 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (19, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n209 hP
    · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (19, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (19, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n218 hP
        · exact n219 hP
        · exact n220 hP
        · exact n221 hP
        · exact n222 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (19, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n226 hP
        · exact n227 hP
        · exact n228 hP
        · exact n229 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (19, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n230 hP
        · exact n231 hP
        · exact n232 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (19, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n233 hP
        · exact n234 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (19, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n235 hP
    · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (19, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (19, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n236 hP
        · exact n237 hP
        · exact n238 hP
        · exact n239 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (19, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n240 hP
        · exact n241 hP
        · exact n242 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (19, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n243 hP
        · exact n244 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (19, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n245 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (19, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n246 hP
    · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (19, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (19, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n247 hP
        · exact n248 hP
        · exact n249 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (19, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n250 hP
        · exact n251 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (19, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n252 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (19, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n253 hP
    · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (19, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (19, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n254 hP
        · exact n255 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (19, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n256 hP
        · exact n257 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (19, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n258 hP
    · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (19, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (19, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n259 hP
        · exact n260 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (19, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n261 hP
    · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 9), (19, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 9), (19, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e4
        · exact n262 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S175A

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := Erdos470S175A.link
