import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2: the near window of the link (first new prime 31 with second new prime below 41), using the far window as a premise.
The premises are used inside the search: when the search reaches a prefix that a premise covers, it stops at the
premise's start. The rest is closed by a kernel-checked search over the remaining primes with abundance and size caps;
the last prime is handled through subset-sum interval lists, and the search is cut into small checks joined by
window-split and peel lemmas. The divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs
of `bdolan02` (PRs 235310, 235023); the search engine extends workers s165, s169 and s173; the premise covers are by s175;
the window cut is by s182. -/

namespace Erdos470S182i0H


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
  [([(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)], 33, 4),
   ([(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)], 41, 3),
   ([(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)], 43, 3)]

private def Facts : Prop :=
  Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)] 33 4 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)] 43 3 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)] 41 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hf.1
  · exact hf.2.2
  · exact hf.2.1

private noncomputable def F_r0 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1)]
private noncomputable def I_r0 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r0)
private noncomputable def V_r0 : PLift (RootS F_r0 F_r0 I_r0 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r1 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r1 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r1)
private noncomputable def V_r1 : PLift (RootS F_r1 F_r1 I_r1 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w0 : PLift ((goW PATS 3 F_r1 (pp F_r1) (ps F_r1) 33 0 I_r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r1 33 0 3 :=
  (runS hP V_r1.down c_w0.down (by decide) (by decide))

private noncomputable def F_r2 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r2 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r2)
private noncomputable def V_r2 : PLift (RootS F_r2 F_r2 I_r2 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w1 : PLift ((goW PATS 3 F_r2 (pp F_r2) (ps F_r2) 33 0 I_r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r2 33 0 3 :=
  (runS hP V_r2.down c_w1.down (by decide) (by decide))

private noncomputable def F_r3 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r3 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r3)
private noncomputable def V_r3 : PLift (RootS F_r3 F_r3 I_r3 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w2 : PLift ((goW PATS 3 F_r3 (pp F_r3) (ps F_r3) 33 0 I_r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r3 33 0 3 :=
  (runS hP V_r3.down c_w2.down (by decide) (by decide))

private noncomputable def F_r4 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r4 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r4)
private noncomputable def V_r4 : PLift (RootS F_r4 F_r4 I_r4 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w3 : PLift ((goW PATS 3 F_r4 (pp F_r4) (ps F_r4) 33 0 I_r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r4 33 0 3 :=
  (runS hP V_r4.down c_w3.down (by decide) (by decide))

private noncomputable def F_r5 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r5 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r5)
private noncomputable def V_r5 : PLift (RootS F_r5 F_r5 I_r5 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w4 : PLift ((goW PATS 3 F_r5 (pp F_r5) (ps F_r5) 33 0 I_r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r5 33 0 3 :=
  (runS hP V_r5.down c_w4.down (by decide) (by decide))

private noncomputable def F_r6 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 6)]
private noncomputable def I_r6 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r6)
private noncomputable def V_r6 : PLift (RootS F_r6 F_r6 I_r6 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w5 : PLift ((goW PATS 3 F_r6 (pp F_r6) (ps F_r6) 33 0 I_r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r6 33 0 3 :=
  (runS hP V_r6.down c_w5.down (by decide) (by decide))

private noncomputable def F_r7 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 7)]
private noncomputable def I_r7 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r7)
private noncomputable def V_r7 : PLift (RootS F_r7 F_r7 I_r7 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w6 : PLift ((goW PATS 3 F_r7 (pp F_r7) (ps F_r7) 33 0 I_r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r7 33 0 3 :=
  (runS hP V_r7.down c_w6.down (by decide) (by decide))

private noncomputable def F_r8 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 8)]
private noncomputable def I_r8 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r8)
private noncomputable def V_r8 : PLift (RootS F_r8 F_r8 I_r8 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w7 : PLift ((goW PATS 3 F_r8 (pp F_r8) (ps F_r8) 33 0 I_r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r8 33 0 3 :=
  (runS hP V_r8.down c_w7.down (by decide) (by decide))

private noncomputable def c_w8 : PLift ((goW PATS 4 F_r0 (pp F_r0) (ps F_r0) 33 0 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r0 31 0 4 :=
  (ext_split (ext_peel (fs := F_r0) (p := 31) (E := 8) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r0) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n0 hP, n1 hP, n2 hP, n3 hP, n4 hP, n5 hP, n6 hP, n7 hP]) (by decide)) (runS hP V_r0.down c_w8.down (by decide) (by decide)))

private noncomputable def F_r9 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2)]
private noncomputable def I_r9 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r9)
private noncomputable def V_r9 : PLift (RootS F_r9 F_r9 I_r9 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r10 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 1)]
private noncomputable def I_r10 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r10)
private noncomputable def V_r10 : PLift (RootS F_r10 F_r10 I_r10 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w9 : PLift ((goW PATS 3 F_r10 (pp F_r10) (ps F_r10) 33 0 I_r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r10 33 0 3 :=
  (runS hP V_r10.down c_w9.down (by decide) (by decide))

private noncomputable def F_r11 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 2)]
private noncomputable def I_r11 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r11)
private noncomputable def V_r11 : PLift (RootS F_r11 F_r11 I_r11 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w10 : PLift ((goW PATS 3 F_r11 (pp F_r11) (ps F_r11) 33 0 I_r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r11 33 0 3 :=
  (runS hP V_r11.down c_w10.down (by decide) (by decide))

private noncomputable def F_r12 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 3)]
private noncomputable def I_r12 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r12)
private noncomputable def V_r12 : PLift (RootS F_r12 F_r12 I_r12 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w11 : PLift ((goW PATS 3 F_r12 (pp F_r12) (ps F_r12) 33 0 I_r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r12 33 0 3 :=
  (runS hP V_r12.down c_w11.down (by decide) (by decide))

private noncomputable def F_r13 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 4)]
private noncomputable def I_r13 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r13)
private noncomputable def V_r13 : PLift (RootS F_r13 F_r13 I_r13 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w12 : PLift ((goW PATS 3 F_r13 (pp F_r13) (ps F_r13) 33 0 I_r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r13 33 0 3 :=
  (runS hP V_r13.down c_w12.down (by decide) (by decide))

private noncomputable def F_r14 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 5)]
private noncomputable def I_r14 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r14)
private noncomputable def V_r14 : PLift (RootS F_r14 F_r14 I_r14 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w13 : PLift ((goW PATS 3 F_r14 (pp F_r14) (ps F_r14) 33 0 I_r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r14 33 0 3 :=
  (runS hP V_r14.down c_w13.down (by decide) (by decide))

private noncomputable def F_r15 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 6)]
private noncomputable def I_r15 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r15)
private noncomputable def V_r15 : PLift (RootS F_r15 F_r15 I_r15 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w14 : PLift ((goW PATS 3 F_r15 (pp F_r15) (ps F_r15) 33 0 I_r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r15 33 0 3 :=
  (runS hP V_r15.down c_w14.down (by decide) (by decide))

private noncomputable def F_r16 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 7)]
private noncomputable def I_r16 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r16)
private noncomputable def V_r16 : PLift (RootS F_r16 F_r16 I_r16 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w15 : PLift ((goW PATS 3 F_r16 (pp F_r16) (ps F_r16) 33 0 I_r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r16 33 0 3 :=
  (runS hP V_r16.down c_w15.down (by decide) (by decide))

private noncomputable def c_w16 : PLift ((goW PATS 4 F_r9 (pp F_r9) (ps F_r9) 33 0 I_r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r9 31 0 4 :=
  (ext_split (ext_peel (fs := F_r9) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r9) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n9 hP, n10 hP, n11 hP, n12 hP, n13 hP, n14 hP, n15 hP]) (by decide)) (runS hP V_r9.down c_w16.down (by decide) (by decide)))

private noncomputable def F_r17 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3)]
private noncomputable def I_r17 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r17)
private noncomputable def V_r17 : PLift (RootS F_r17 F_r17 I_r17 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r18 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 1)]
private noncomputable def I_r18 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r18)
private noncomputable def V_r18 : PLift (RootS F_r18 F_r18 I_r18 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w17 : PLift ((goW PATS 3 F_r18 (pp F_r18) (ps F_r18) 33 0 I_r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r18 33 0 3 :=
  (runS hP V_r18.down c_w17.down (by decide) (by decide))

private noncomputable def F_r19 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 2)]
private noncomputable def I_r19 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r19)
private noncomputable def V_r19 : PLift (RootS F_r19 F_r19 I_r19 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w18 : PLift ((goW PATS 3 F_r19 (pp F_r19) (ps F_r19) 33 0 I_r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r19 33 0 3 :=
  (runS hP V_r19.down c_w18.down (by decide) (by decide))

private noncomputable def F_r20 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 3)]
private noncomputable def I_r20 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r20)
private noncomputable def V_r20 : PLift (RootS F_r20 F_r20 I_r20 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w19 : PLift ((goW PATS 3 F_r20 (pp F_r20) (ps F_r20) 33 0 I_r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r20 33 0 3 :=
  (runS hP V_r20.down c_w19.down (by decide) (by decide))

private noncomputable def F_r21 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 4)]
private noncomputable def I_r21 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r21)
private noncomputable def V_r21 : PLift (RootS F_r21 F_r21 I_r21 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w20 : PLift ((goW PATS 3 F_r21 (pp F_r21) (ps F_r21) 33 0 I_r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r21 33 0 3 :=
  (runS hP V_r21.down c_w20.down (by decide) (by decide))

private noncomputable def F_r22 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 5)]
private noncomputable def I_r22 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r22)
private noncomputable def V_r22 : PLift (RootS F_r22 F_r22 I_r22 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w21 : PLift ((goW PATS 3 F_r22 (pp F_r22) (ps F_r22) 33 0 I_r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r22 33 0 3 :=
  (runS hP V_r22.down c_w21.down (by decide) (by decide))

private noncomputable def F_r23 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 6)]
private noncomputable def I_r23 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r23)
private noncomputable def V_r23 : PLift (RootS F_r23 F_r23 I_r23 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w22 : PLift ((goW PATS 3 F_r23 (pp F_r23) (ps F_r23) 33 0 I_r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r23 33 0 3 :=
  (runS hP V_r23.down c_w22.down (by decide) (by decide))

private noncomputable def c_w23 : PLift ((goW PATS 4 F_r17 (pp F_r17) (ps F_r17) 33 0 I_r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r17 31 0 4 :=
  (ext_split (ext_peel (fs := F_r17) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r17) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n17 hP, n18 hP, n19 hP, n20 hP, n21 hP, n22 hP]) (by decide)) (runS hP V_r17.down c_w23.down (by decide) (by decide)))

private noncomputable def F_r24 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 4)]
private noncomputable def I_r24 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r24)
private noncomputable def V_r24 : PLift (RootS F_r24 F_r24 I_r24 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w24 : PLift ((goW PATS 4 F_r24 (pp F_r24) (ps F_r24) 31 0 I_r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r24 31 0 4 :=
  (runS hP V_r24.down c_w24.down (by decide) (by decide))

private noncomputable def F_r25 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 5)]
private noncomputable def I_r25 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r25)
private noncomputable def V_r25 : PLift (RootS F_r25 F_r25 I_r25 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w25 : PLift ((goW PATS 4 F_r25 (pp F_r25) (ps F_r25) 31 0 I_r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r25 31 0 4 :=
  (runS hP V_r25.down c_w25.down (by decide) (by decide))

private noncomputable def F_r26 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 6)]
private noncomputable def I_r26 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r26)
private noncomputable def V_r26 : PLift (RootS F_r26 F_r26 I_r26 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w26 : PLift ((goW PATS 4 F_r26 (pp F_r26) (ps F_r26) 31 0 I_r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r26 31 0 4 :=
  (runS hP V_r26.down c_w26.down (by decide) (by decide))

private noncomputable def F_r27 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 7)]
private noncomputable def I_r27 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r27)
private noncomputable def V_r27 : PLift (RootS F_r27 F_r27 I_r27 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w27 : PLift ((goW PATS 4 F_r27 (pp F_r27) (ps F_r27) 31 0 I_r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r27 31 0 4 :=
  (runS hP V_r27.down c_w27.down (by decide) (by decide))

private noncomputable def F_r28 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 8)]
private noncomputable def I_r28 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r28)
private noncomputable def V_r28 : PLift (RootS F_r28 F_r28 I_r28 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w28 : PLift ((goW PATS 4 F_r28 (pp F_r28) (ps F_r28) 31 0 I_r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r28 31 0 4 :=
  (runS hP V_r28.down c_w28.down (by decide) (by decide))

private noncomputable def F_r29 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1)]
private noncomputable def I_r29 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r29)
private noncomputable def V_r29 : PLift (RootS F_r29 F_r29 I_r29 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r30 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 1)]
private noncomputable def I_r30 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r30)
private noncomputable def V_r30 : PLift (RootS F_r30 F_r30 I_r30 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w29 : PLift ((goW PATS 3 F_r30 (pp F_r30) (ps F_r30) 33 0 I_r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r30 33 0 3 :=
  (runS hP V_r30.down c_w29.down (by decide) (by decide))

private noncomputable def F_r31 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 2)]
private noncomputable def I_r31 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r31)
private noncomputable def V_r31 : PLift (RootS F_r31 F_r31 I_r31 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w30 : PLift ((goW PATS 3 F_r31 (pp F_r31) (ps F_r31) 33 0 I_r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r31 33 0 3 :=
  (runS hP V_r31.down c_w30.down (by decide) (by decide))

private noncomputable def F_r32 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 3)]
private noncomputable def I_r32 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r32)
private noncomputable def V_r32 : PLift (RootS F_r32 F_r32 I_r32 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w31 : PLift ((goW PATS 3 F_r32 (pp F_r32) (ps F_r32) 33 0 I_r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r32 33 0 3 :=
  (runS hP V_r32.down c_w31.down (by decide) (by decide))

private noncomputable def F_r33 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 4)]
private noncomputable def I_r33 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r33)
private noncomputable def V_r33 : PLift (RootS F_r33 F_r33 I_r33 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w32 : PLift ((goW PATS 3 F_r33 (pp F_r33) (ps F_r33) 33 0 I_r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r33 33 0 3 :=
  (runS hP V_r33.down c_w32.down (by decide) (by decide))

private noncomputable def F_r34 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 5)]
private noncomputable def I_r34 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r34)
private noncomputable def V_r34 : PLift (RootS F_r34 F_r34 I_r34 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w33 : PLift ((goW PATS 3 F_r34 (pp F_r34) (ps F_r34) 33 0 I_r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r34 33 0 3 :=
  (runS hP V_r34.down c_w33.down (by decide) (by decide))

private noncomputable def F_r35 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 6)]
private noncomputable def I_r35 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r35)
private noncomputable def V_r35 : PLift (RootS F_r35 F_r35 I_r35 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w34 : PLift ((goW PATS 3 F_r35 (pp F_r35) (ps F_r35) 33 0 I_r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r35 33 0 3 :=
  (runS hP V_r35.down c_w34.down (by decide) (by decide))

private noncomputable def F_r36 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 7)]
private noncomputable def I_r36 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r36)
private noncomputable def V_r36 : PLift (RootS F_r36 F_r36 I_r36 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w35 : PLift ((goW PATS 3 F_r36 (pp F_r36) (ps F_r36) 33 0 I_r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r36 33 0 3 :=
  (runS hP V_r36.down c_w35.down (by decide) (by decide))

private noncomputable def c_w36 : PLift ((goW PATS 4 F_r29 (pp F_r29) (ps F_r29) 33 0 I_r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r29 31 0 4 :=
  (ext_split (ext_peel (fs := F_r29) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r29) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n29 hP, n30 hP, n31 hP, n32 hP, n33 hP, n34 hP, n35 hP]) (by decide)) (runS hP V_r29.down c_w36.down (by decide) (by decide)))

private noncomputable def F_r37 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2)]
private noncomputable def I_r37 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r37)
private noncomputable def V_r37 : PLift (RootS F_r37 F_r37 I_r37 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r38 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 1)]
private noncomputable def I_r38 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r38)
private noncomputable def V_r38 : PLift (RootS F_r38 F_r38 I_r38 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w37 : PLift ((goW PATS 3 F_r38 (pp F_r38) (ps F_r38) 33 0 I_r38 [[1834, 2821, 1399, 1199, 1949, 76, 974, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r38 33 0 3 :=
  (runS hP V_r38.down c_w37.down (by decide) (by decide))

private noncomputable def F_r39 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 2)]
private noncomputable def I_r39 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r39)
private noncomputable def V_r39 : PLift (RootS F_r39 F_r39 I_r39 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w38 : PLift ((goW PATS 3 F_r39 (pp F_r39) (ps F_r39) 33 0 I_r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r39 33 0 3 :=
  (runS hP V_r39.down c_w38.down (by decide) (by decide))

private noncomputable def F_r40 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 3)]
private noncomputable def I_r40 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r40)
private noncomputable def V_r40 : PLift (RootS F_r40 F_r40 I_r40 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w39 : PLift ((goW PATS 3 F_r40 (pp F_r40) (ps F_r40) 33 0 I_r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r40 33 0 3 :=
  (runS hP V_r40.down c_w39.down (by decide) (by decide))

private noncomputable def F_r41 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 4)]
private noncomputable def I_r41 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r41)
private noncomputable def V_r41 : PLift (RootS F_r41 F_r41 I_r41 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w40 : PLift ((goW PATS 3 F_r41 (pp F_r41) (ps F_r41) 33 0 I_r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r41 33 0 3 :=
  (runS hP V_r41.down c_w40.down (by decide) (by decide))

private noncomputable def F_r42 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 5)]
private noncomputable def I_r42 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r42)
private noncomputable def V_r42 : PLift (RootS F_r42 F_r42 I_r42 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w41 : PLift ((goW PATS 3 F_r42 (pp F_r42) (ps F_r42) 33 0 I_r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r42 33 0 3 :=
  (runS hP V_r42.down c_w41.down (by decide) (by decide))

private noncomputable def F_r43 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 6)]
private noncomputable def I_r43 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r43)
private noncomputable def V_r43 : PLift (RootS F_r43 F_r43 I_r43 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w42 : PLift ((goW PATS 3 F_r43 (pp F_r43) (ps F_r43) 33 0 I_r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r43 33 0 3 :=
  (runS hP V_r43.down c_w42.down (by decide) (by decide))

private noncomputable def c_w43 : PLift ((goW PATS 4 F_r37 (pp F_r37) (ps F_r37) 33 0 I_r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r37 31 0 4 :=
  (ext_split (ext_peel (fs := F_r37) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r37) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n37 hP, n38 hP, n39 hP, n40 hP, n41 hP, n42 hP]) (by decide)) (runS hP V_r37.down c_w43.down (by decide) (by decide)))

private noncomputable def F_r44 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3)]
private noncomputable def I_r44 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r44)
private noncomputable def V_r44 : PLift (RootS F_r44 F_r44 I_r44 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r45 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 1)]
private noncomputable def I_r45 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r45)
private noncomputable def V_r45 : PLift (RootS F_r45 F_r45 I_r45 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w44 : PLift ((goW PATS 3 F_r45 (pp F_r45) (ps F_r45) 33 0 I_r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r45 33 0 3 :=
  (runS hP V_r45.down c_w44.down (by decide) (by decide))

private noncomputable def F_r46 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 2)]
private noncomputable def I_r46 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r46)
private noncomputable def V_r46 : PLift (RootS F_r46 F_r46 I_r46 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w45 : PLift ((goW PATS 3 F_r46 (pp F_r46) (ps F_r46) 33 0 I_r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r46 33 0 3 :=
  (runS hP V_r46.down c_w45.down (by decide) (by decide))

private noncomputable def F_r47 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 3)]
private noncomputable def I_r47 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r47)
private noncomputable def V_r47 : PLift (RootS F_r47 F_r47 I_r47 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w46 : PLift ((goW PATS 3 F_r47 (pp F_r47) (ps F_r47) 33 0 I_r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r47 33 0 3 :=
  (runS hP V_r47.down c_w46.down (by decide) (by decide))

private noncomputable def F_r48 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 4)]
private noncomputable def I_r48 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r48)
private noncomputable def V_r48 : PLift (RootS F_r48 F_r48 I_r48 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w47 : PLift ((goW PATS 3 F_r48 (pp F_r48) (ps F_r48) 33 0 I_r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r48 33 0 3 :=
  (runS hP V_r48.down c_w47.down (by decide) (by decide))

private noncomputable def F_r49 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 5)]
private noncomputable def I_r49 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r49)
private noncomputable def V_r49 : PLift (RootS F_r49 F_r49 I_r49 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w48 : PLift ((goW PATS 3 F_r49 (pp F_r49) (ps F_r49) 33 0 I_r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r49 33 0 3 :=
  (runS hP V_r49.down c_w48.down (by decide) (by decide))

private noncomputable def c_w49 : PLift ((goW PATS 4 F_r44 (pp F_r44) (ps F_r44) 33 0 I_r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r44 31 0 4 :=
  (ext_split (ext_peel (fs := F_r44) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r44) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n44 hP, n45 hP, n46 hP, n47 hP, n48 hP]) (by decide)) (runS hP V_r44.down c_w49.down (by decide) (by decide)))

private noncomputable def F_r50 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 4)]
private noncomputable def I_r50 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r50)
private noncomputable def V_r50 : PLift (RootS F_r50 F_r50 I_r50 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w50 : PLift ((goW PATS 4 F_r50 (pp F_r50) (ps F_r50) 31 0 I_r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r50 31 0 4 :=
  (runS hP V_r50.down c_w50.down (by decide) (by decide))

private noncomputable def F_r51 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 5)]
private noncomputable def I_r51 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r51)
private noncomputable def V_r51 : PLift (RootS F_r51 F_r51 I_r51 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w51 : PLift ((goW PATS 4 F_r51 (pp F_r51) (ps F_r51) 31 0 I_r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r51 31 0 4 :=
  (runS hP V_r51.down c_w51.down (by decide) (by decide))

private noncomputable def F_r52 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 6)]
private noncomputable def I_r52 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r52)
private noncomputable def V_r52 : PLift (RootS F_r52 F_r52 I_r52 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w52 : PLift ((goW PATS 4 F_r52 (pp F_r52) (ps F_r52) 31 0 I_r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r52 31 0 4 :=
  (runS hP V_r52.down c_w52.down (by decide) (by decide))

private noncomputable def F_r53 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 7)]
private noncomputable def I_r53 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r53)
private noncomputable def V_r53 : PLift (RootS F_r53 F_r53 I_r53 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w53 : PLift ((goW PATS 4 F_r53 (pp F_r53) (ps F_r53) 31 0 I_r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r53 31 0 4 :=
  (runS hP V_r53.down c_w53.down (by decide) (by decide))

private noncomputable def F_r54 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1)]
private noncomputable def I_r54 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r54)
private noncomputable def V_r54 : PLift (RootS F_r54 F_r54 I_r54 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r55 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 1)]
private noncomputable def I_r55 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r55)
private noncomputable def V_r55 : PLift (RootS F_r55 F_r55 I_r55 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w54 : PLift ((goW PATS 3 F_r55 (pp F_r55) (ps F_r55) 33 0 I_r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r55 33 0 3 :=
  (runS hP V_r55.down c_w54.down (by decide) (by decide))

private noncomputable def F_r56 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 2)]
private noncomputable def I_r56 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r56)
private noncomputable def V_r56 : PLift (RootS F_r56 F_r56 I_r56 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w55 : PLift ((goW PATS 3 F_r56 (pp F_r56) (ps F_r56) 33 0 I_r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r56 33 0 3 :=
  (runS hP V_r56.down c_w55.down (by decide) (by decide))

private noncomputable def F_r57 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 3)]
private noncomputable def I_r57 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r57)
private noncomputable def V_r57 : PLift (RootS F_r57 F_r57 I_r57 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w56 : PLift ((goW PATS 3 F_r57 (pp F_r57) (ps F_r57) 33 0 I_r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r57 33 0 3 :=
  (runS hP V_r57.down c_w56.down (by decide) (by decide))

private noncomputable def F_r58 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 4)]
private noncomputable def I_r58 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r58)
private noncomputable def V_r58 : PLift (RootS F_r58 F_r58 I_r58 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w57 : PLift ((goW PATS 3 F_r58 (pp F_r58) (ps F_r58) 33 0 I_r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r58 33 0 3 :=
  (runS hP V_r58.down c_w57.down (by decide) (by decide))

private noncomputable def F_r59 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 5)]
private noncomputable def I_r59 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r59)
private noncomputable def V_r59 : PLift (RootS F_r59 F_r59 I_r59 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w58 : PLift ((goW PATS 3 F_r59 (pp F_r59) (ps F_r59) 33 0 I_r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r59 33 0 3 :=
  (runS hP V_r59.down c_w58.down (by decide) (by decide))

private noncomputable def F_r60 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 6)]
private noncomputable def I_r60 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r60)
private noncomputable def V_r60 : PLift (RootS F_r60 F_r60 I_r60 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w59 : PLift ((goW PATS 3 F_r60 (pp F_r60) (ps F_r60) 33 0 I_r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r60 33 0 3 :=
  (runS hP V_r60.down c_w59.down (by decide) (by decide))

private noncomputable def c_w60 : PLift ((goW PATS 4 F_r54 (pp F_r54) (ps F_r54) 33 0 I_r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r54 31 0 4 :=
  (ext_split (ext_peel (fs := F_r54) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r54) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n54 hP, n55 hP, n56 hP, n57 hP, n58 hP, n59 hP]) (by decide)) (runS hP V_r54.down c_w60.down (by decide) (by decide)))

private noncomputable def F_r61 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2)]
private noncomputable def I_r61 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r61)
private noncomputable def V_r61 : PLift (RootS F_r61 F_r61 I_r61 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r62 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 1)]
private noncomputable def I_r62 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r62)
private noncomputable def V_r62 : PLift (RootS F_r62 F_r62 I_r62 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w61 : PLift ((goW PATS 3 F_r62 (pp F_r62) (ps F_r62) 33 0 I_r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r62 33 0 3 :=
  (runS hP V_r62.down c_w61.down (by decide) (by decide))

private noncomputable def F_r63 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 2)]
private noncomputable def I_r63 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r63)
private noncomputable def V_r63 : PLift (RootS F_r63 F_r63 I_r63 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w62 : PLift ((goW PATS 3 F_r63 (pp F_r63) (ps F_r63) 33 0 I_r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r63 33 0 3 :=
  (runS hP V_r63.down c_w62.down (by decide) (by decide))

private noncomputable def F_r64 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 3)]
private noncomputable def I_r64 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r64)
private noncomputable def V_r64 : PLift (RootS F_r64 F_r64 I_r64 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w63 : PLift ((goW PATS 3 F_r64 (pp F_r64) (ps F_r64) 33 0 I_r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r64 33 0 3 :=
  (runS hP V_r64.down c_w63.down (by decide) (by decide))

private noncomputable def F_r65 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 4)]
private noncomputable def I_r65 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r65)
private noncomputable def V_r65 : PLift (RootS F_r65 F_r65 I_r65 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w64 : PLift ((goW PATS 3 F_r65 (pp F_r65) (ps F_r65) 33 0 I_r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r65 33 0 3 :=
  (runS hP V_r65.down c_w64.down (by decide) (by decide))

private noncomputable def F_r66 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 5)]
private noncomputable def I_r66 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r66)
private noncomputable def V_r66 : PLift (RootS F_r66 F_r66 I_r66 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w65 : PLift ((goW PATS 3 F_r66 (pp F_r66) (ps F_r66) 33 0 I_r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r66 33 0 3 :=
  (runS hP V_r66.down c_w65.down (by decide) (by decide))

private noncomputable def c_w66 : PLift ((goW PATS 4 F_r61 (pp F_r61) (ps F_r61) 33 0 I_r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r61 31 0 4 :=
  (ext_split (ext_peel (fs := F_r61) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r61) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n61 hP, n62 hP, n63 hP, n64 hP, n65 hP]) (by decide)) (runS hP V_r61.down c_w66.down (by decide) (by decide)))

private noncomputable def F_r67 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3)]
private noncomputable def I_r67 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r67)
private noncomputable def V_r67 : PLift (RootS F_r67 F_r67 I_r67 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w67 : PLift ((goW PATS 4 F_r67 (pp F_r67) (ps F_r67) 31 0 I_r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r67 31 0 4 :=
  (runS hP V_r67.down c_w67.down (by decide) (by decide))

private noncomputable def F_r68 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 4)]
private noncomputable def I_r68 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r68)
private noncomputable def V_r68 : PLift (RootS F_r68 F_r68 I_r68 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w68 : PLift ((goW PATS 4 F_r68 (pp F_r68) (ps F_r68) 31 0 I_r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r68 31 0 4 :=
  (runS hP V_r68.down c_w68.down (by decide) (by decide))

private noncomputable def F_r69 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 5)]
private noncomputable def I_r69 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r69)
private noncomputable def V_r69 : PLift (RootS F_r69 F_r69 I_r69 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w69 : PLift ((goW PATS 4 F_r69 (pp F_r69) (ps F_r69) 31 0 I_r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r69 31 0 4 :=
  (runS hP V_r69.down c_w69.down (by decide) (by decide))

private noncomputable def F_r70 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 6)]
private noncomputable def I_r70 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r70)
private noncomputable def V_r70 : PLift (RootS F_r70 F_r70 I_r70 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w70 : PLift ((goW PATS 4 F_r70 (pp F_r70) (ps F_r70) 31 0 I_r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r70 31 0 4 :=
  (runS hP V_r70.down c_w70.down (by decide) (by decide))

private noncomputable def F_r71 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1)]
private noncomputable def I_r71 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r71)
private noncomputable def V_r71 : PLift (RootS F_r71 F_r71 I_r71 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r72 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 1)]
private noncomputable def I_r72 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r72)
private noncomputable def V_r72 : PLift (RootS F_r72 F_r72 I_r72 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w71 : PLift ((goW PATS 3 F_r72 (pp F_r72) (ps F_r72) 33 0 I_r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r72 33 0 3 :=
  (runS hP V_r72.down c_w71.down (by decide) (by decide))

private noncomputable def F_r73 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 2)]
private noncomputable def I_r73 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r73)
private noncomputable def V_r73 : PLift (RootS F_r73 F_r73 I_r73 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w72 : PLift ((goW PATS 3 F_r73 (pp F_r73) (ps F_r73) 33 0 I_r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r73 33 0 3 :=
  (runS hP V_r73.down c_w72.down (by decide) (by decide))

private noncomputable def F_r74 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 3)]
private noncomputable def I_r74 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r74)
private noncomputable def V_r74 : PLift (RootS F_r74 F_r74 I_r74 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w73 : PLift ((goW PATS 3 F_r74 (pp F_r74) (ps F_r74) 33 0 I_r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r74 33 0 3 :=
  (runS hP V_r74.down c_w73.down (by decide) (by decide))

private noncomputable def F_r75 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 4)]
private noncomputable def I_r75 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r75)
private noncomputable def V_r75 : PLift (RootS F_r75 F_r75 I_r75 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w74 : PLift ((goW PATS 3 F_r75 (pp F_r75) (ps F_r75) 33 0 I_r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r75 33 0 3 :=
  (runS hP V_r75.down c_w74.down (by decide) (by decide))

private noncomputable def F_r76 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 5)]
private noncomputable def I_r76 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r76)
private noncomputable def V_r76 : PLift (RootS F_r76 F_r76 I_r76 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w75 : PLift ((goW PATS 3 F_r76 (pp F_r76) (ps F_r76) 33 0 I_r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r76 33 0 3 :=
  (runS hP V_r76.down c_w75.down (by decide) (by decide))

private noncomputable def c_w76 : PLift ((goW PATS 4 F_r71 (pp F_r71) (ps F_r71) 33 0 I_r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r71 31 0 4 :=
  (ext_split (ext_peel (fs := F_r71) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r71) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n71 hP, n72 hP, n73 hP, n74 hP, n75 hP]) (by decide)) (runS hP V_r71.down c_w76.down (by decide) (by decide)))

private noncomputable def F_r77 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 2)]
private noncomputable def I_r77 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r77)
private noncomputable def V_r77 : PLift (RootS F_r77 F_r77 I_r77 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w77 : PLift ((goW PATS 4 F_r77 (pp F_r77) (ps F_r77) 31 0 I_r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r77 31 0 4 :=
  (runS hP V_r77.down c_w77.down (by decide) (by decide))

private noncomputable def F_r78 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 3)]
private noncomputable def I_r78 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r78)
private noncomputable def V_r78 : PLift (RootS F_r78 F_r78 I_r78 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w78 : PLift ((goW PATS 4 F_r78 (pp F_r78) (ps F_r78) 31 0 I_r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r78 31 0 4 :=
  (runS hP V_r78.down c_w78.down (by decide) (by decide))

private noncomputable def F_r79 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 4)]
private noncomputable def I_r79 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r79)
private noncomputable def V_r79 : PLift (RootS F_r79 F_r79 I_r79 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w79 : PLift ((goW PATS 4 F_r79 (pp F_r79) (ps F_r79) 31 0 I_r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r79 31 0 4 :=
  (runS hP V_r79.down c_w79.down (by decide) (by decide))

private noncomputable def F_r80 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 5)]
private noncomputable def I_r80 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r80)
private noncomputable def V_r80 : PLift (RootS F_r80 F_r80 I_r80 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w80 : PLift ((goW PATS 4 F_r80 (pp F_r80) (ps F_r80) 31 0 I_r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r80 31 0 4 :=
  (runS hP V_r80.down c_w80.down (by decide) (by decide))

private noncomputable def F_r81 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 6)]
private noncomputable def I_r81 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r81)
private noncomputable def V_r81 : PLift (RootS F_r81 F_r81 I_r81 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w81 : PLift ((goW PATS 4 F_r81 (pp F_r81) (ps F_r81) 31 0 I_r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r81 31 0 4 :=
  (runS hP V_r81.down c_w81.down (by decide) (by decide))

private noncomputable def F_r82 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 1)]
private noncomputable def I_r82 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r82)
private noncomputable def V_r82 : PLift (RootS F_r82 F_r82 I_r82 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w82 : PLift ((goW PATS 4 F_r82 (pp F_r82) (ps F_r82) 31 0 I_r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r82 31 0 4 :=
  (runS hP V_r82.down c_w82.down (by decide) (by decide))

private noncomputable def F_r83 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 2)]
private noncomputable def I_r83 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r83)
private noncomputable def V_r83 : PLift (RootS F_r83 F_r83 I_r83 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w83 : PLift ((goW PATS 4 F_r83 (pp F_r83) (ps F_r83) 31 0 I_r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r83 31 0 4 :=
  (runS hP V_r83.down c_w83.down (by decide) (by decide))

private noncomputable def F_r84 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 3)]
private noncomputable def I_r84 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r84)
private noncomputable def V_r84 : PLift (RootS F_r84 F_r84 I_r84 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w84 : PLift ((goW PATS 4 F_r84 (pp F_r84) (ps F_r84) 31 0 I_r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r84 31 0 4 :=
  (runS hP V_r84.down c_w84.down (by decide) (by decide))

private noncomputable def F_r85 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 4)]
private noncomputable def I_r85 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r85)
private noncomputable def V_r85 : PLift (RootS F_r85 F_r85 I_r85 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w85 : PLift ((goW PATS 4 F_r85 (pp F_r85) (ps F_r85) 31 0 I_r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r85 31 0 4 :=
  (runS hP V_r85.down c_w85.down (by decide) (by decide))

private noncomputable def F_r86 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 5)]
private noncomputable def I_r86 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r86)
private noncomputable def V_r86 : PLift (RootS F_r86 F_r86 I_r86 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w86 : PLift ((goW PATS 4 F_r86 (pp F_r86) (ps F_r86) 31 0 I_r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r86 31 0 4 :=
  (runS hP V_r86.down c_w86.down (by decide) (by decide))

private noncomputable def F_r87 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 1)]
private noncomputable def I_r87 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r87)
private noncomputable def V_r87 : PLift (RootS F_r87 F_r87 I_r87 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w87 : PLift ((goW PATS 4 F_r87 (pp F_r87) (ps F_r87) 31 0 I_r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r87 31 0 4 :=
  (runS hP V_r87.down c_w87.down (by decide) (by decide))

private noncomputable def F_r88 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 2)]
private noncomputable def I_r88 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r88)
private noncomputable def V_r88 : PLift (RootS F_r88 F_r88 I_r88 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w88 : PLift ((goW PATS 4 F_r88 (pp F_r88) (ps F_r88) 31 0 I_r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r88 31 0 4 :=
  (runS hP V_r88.down c_w88.down (by decide) (by decide))

private noncomputable def F_r89 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 3)]
private noncomputable def I_r89 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r89)
private noncomputable def V_r89 : PLift (RootS F_r89 F_r89 I_r89 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w89 : PLift ((goW PATS 4 F_r89 (pp F_r89) (ps F_r89) 31 0 I_r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r89 31 0 4 :=
  (runS hP V_r89.down c_w89.down (by decide) (by decide))

private noncomputable def F_r90 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 4)]
private noncomputable def I_r90 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r90)
private noncomputable def V_r90 : PLift (RootS F_r90 F_r90 I_r90 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w90 : PLift ((goW PATS 4 F_r90 (pp F_r90) (ps F_r90) 31 0 I_r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r90 31 0 4 :=
  (runS hP V_r90.down c_w90.down (by decide) (by decide))

private noncomputable def F_r91 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 1)]
private noncomputable def I_r91 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r91)
private noncomputable def V_r91 : PLift (RootS F_r91 F_r91 I_r91 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w91 : PLift ((goW PATS 4 F_r91 (pp F_r91) (ps F_r91) 31 0 I_r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r91 31 0 4 :=
  (runS hP V_r91.down c_w91.down (by decide) (by decide))

private noncomputable def F_r92 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 2)]
private noncomputable def I_r92 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r92)
private noncomputable def V_r92 : PLift (RootS F_r92 F_r92 I_r92 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w92 : PLift ((goW PATS 4 F_r92 (pp F_r92) (ps F_r92) 31 0 I_r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r92 31 0 4 :=
  (runS hP V_r92.down c_w92.down (by decide) (by decide))

private noncomputable def F_r93 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 3)]
private noncomputable def I_r93 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r93)
private noncomputable def V_r93 : PLift (RootS F_r93 F_r93 I_r93 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w93 : PLift ((goW PATS 4 F_r93 (pp F_r93) (ps F_r93) 31 0 I_r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r93 31 0 4 :=
  (runS hP V_r93.down c_w93.down (by decide) (by decide))

private noncomputable def F_r94 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 8), (23, 1)]
private noncomputable def I_r94 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r94)
private noncomputable def V_r94 : PLift (RootS F_r94 F_r94 I_r94 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w94 : PLift ((goW PATS 4 F_r94 (pp F_r94) (ps F_r94) 31 0 I_r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r94 31 0 4 :=
  (runS hP V_r94.down c_w94.down (by decide) (by decide))

private noncomputable def F_r95 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 8), (23, 2)]
private noncomputable def I_r95 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r95)
private noncomputable def V_r95 : PLift (RootS F_r95 F_r95 I_r95 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w95 : PLift ((goW PATS 4 F_r95 (pp F_r95) (ps F_r95) 31 0 I_r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r95 31 0 4 :=
  (runS hP V_r95.down c_w95.down (by decide) (by decide))

private noncomputable def F_r96 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 9), (23, 1)]
private noncomputable def I_r96 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r96)
private noncomputable def V_r96 : PLift (RootS F_r96 F_r96 I_r96 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w96 : PLift ((goW PATS 4 F_r96 (pp F_r96) (ps F_r96) 31 0 I_r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r96 31 0 4 :=
  (runS hP V_r96.down c_w96.down (by decide) (by decide))

private noncomputable def F_r97 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1)]
private noncomputable def I_r97 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r97)
private noncomputable def V_r97 : PLift (RootS F_r97 F_r97 I_r97 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r98 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r98 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r98)
private noncomputable def V_r98 : PLift (RootS F_r98 F_r98 I_r98 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w97 : PLift ((goW PATS 3 F_r98 (pp F_r98) (ps F_r98) 33 0 I_r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r98 33 0 3 :=
  (runS hP V_r98.down c_w97.down (by decide) (by decide))

private noncomputable def F_r99 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r99 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r99)
private noncomputable def V_r99 : PLift (RootS F_r99 F_r99 I_r99 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w98 : PLift ((goW PATS 3 F_r99 (pp F_r99) (ps F_r99) 33 0 I_r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r99 33 0 3 :=
  (runS hP V_r99.down c_w98.down (by decide) (by decide))

private noncomputable def F_r100 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r100 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r100)
private noncomputable def V_r100 : PLift (RootS F_r100 F_r100 I_r100 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w99 : PLift ((goW PATS 3 F_r100 (pp F_r100) (ps F_r100) 33 0 I_r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r100 33 0 3 :=
  (runS hP V_r100.down c_w99.down (by decide) (by decide))

private noncomputable def F_r101 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r101 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r101)
private noncomputable def V_r101 : PLift (RootS F_r101 F_r101 I_r101 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w100 : PLift ((goW PATS 3 F_r101 (pp F_r101) (ps F_r101) 33 0 I_r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r101 33 0 3 :=
  (runS hP V_r101.down c_w100.down (by decide) (by decide))

private noncomputable def F_r102 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r102 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r102)
private noncomputable def V_r102 : PLift (RootS F_r102 F_r102 I_r102 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w101 : PLift ((goW PATS 3 F_r102 (pp F_r102) (ps F_r102) 33 0 I_r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r102 33 0 3 :=
  (runS hP V_r102.down c_w101.down (by decide) (by decide))

private noncomputable def F_r103 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 6)]
private noncomputable def I_r103 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r103)
private noncomputable def V_r103 : PLift (RootS F_r103 F_r103 I_r103 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w102 : PLift ((goW PATS 3 F_r103 (pp F_r103) (ps F_r103) 33 0 I_r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r103 33 0 3 :=
  (runS hP V_r103.down c_w102.down (by decide) (by decide))

private noncomputable def F_r104 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 7)]
private noncomputable def I_r104 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r104)
private noncomputable def V_r104 : PLift (RootS F_r104 F_r104 I_r104 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w103 : PLift ((goW PATS 3 F_r104 (pp F_r104) (ps F_r104) 33 0 I_r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r104 33 0 3 :=
  (runS hP V_r104.down c_w103.down (by decide) (by decide))

private noncomputable def c_w104 : PLift ((goW PATS 4 F_r97 (pp F_r97) (ps F_r97) 33 0 I_r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r97 31 0 4 :=
  (ext_split (ext_peel (fs := F_r97) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r97) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n97 hP, n98 hP, n99 hP, n100 hP, n101 hP, n102 hP, n103 hP]) (by decide)) (runS hP V_r97.down c_w104.down (by decide) (by decide)))

private noncomputable def F_r105 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2)]
private noncomputable def I_r105 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r105)
private noncomputable def V_r105 : PLift (RootS F_r105 F_r105 I_r105 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r106 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 1)]
private noncomputable def I_r106 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r106)
private noncomputable def V_r106 : PLift (RootS F_r106 F_r106 I_r106 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w105 : PLift ((goW PATS 3 F_r106 (pp F_r106) (ps F_r106) 33 0 I_r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r106 33 0 3 :=
  (runS hP V_r106.down c_w105.down (by decide) (by decide))

private noncomputable def F_r107 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 2)]
private noncomputable def I_r107 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r107)
private noncomputable def V_r107 : PLift (RootS F_r107 F_r107 I_r107 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w106 : PLift ((goW PATS 3 F_r107 (pp F_r107) (ps F_r107) 33 0 I_r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r107 33 0 3 :=
  (runS hP V_r107.down c_w106.down (by decide) (by decide))

private noncomputable def F_r108 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 3)]
private noncomputable def I_r108 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r108)
private noncomputable def V_r108 : PLift (RootS F_r108 F_r108 I_r108 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w107 : PLift ((goW PATS 3 F_r108 (pp F_r108) (ps F_r108) 33 0 I_r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r108 33 0 3 :=
  (runS hP V_r108.down c_w107.down (by decide) (by decide))

private noncomputable def F_r109 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 4)]
private noncomputable def I_r109 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r109)
private noncomputable def V_r109 : PLift (RootS F_r109 F_r109 I_r109 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w108 : PLift ((goW PATS 3 F_r109 (pp F_r109) (ps F_r109) 33 0 I_r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r109 33 0 3 :=
  (runS hP V_r109.down c_w108.down (by decide) (by decide))

private noncomputable def F_r110 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 5)]
private noncomputable def I_r110 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r110)
private noncomputable def V_r110 : PLift (RootS F_r110 F_r110 I_r110 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w109 : PLift ((goW PATS 3 F_r110 (pp F_r110) (ps F_r110) 33 0 I_r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r110 33 0 3 :=
  (runS hP V_r110.down c_w109.down (by decide) (by decide))

private noncomputable def F_r111 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 6)]
private noncomputable def I_r111 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r111)
private noncomputable def V_r111 : PLift (RootS F_r111 F_r111 I_r111 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w110 : PLift ((goW PATS 3 F_r111 (pp F_r111) (ps F_r111) 33 0 I_r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r111 33 0 3 :=
  (runS hP V_r111.down c_w110.down (by decide) (by decide))

private noncomputable def c_w111 : PLift ((goW PATS 4 F_r105 (pp F_r105) (ps F_r105) 33 0 I_r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r105 31 0 4 :=
  (ext_split (ext_peel (fs := F_r105) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r105) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n105 hP, n106 hP, n107 hP, n108 hP, n109 hP, n110 hP]) (by decide)) (runS hP V_r105.down c_w111.down (by decide) (by decide)))

private noncomputable def F_r112 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3)]
private noncomputable def I_r112 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r112)
private noncomputable def V_r112 : PLift (RootS F_r112 F_r112 I_r112 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r113 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 1)]
private noncomputable def I_r113 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r113)
private noncomputable def V_r113 : PLift (RootS F_r113 F_r113 I_r113 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w112 : PLift ((goW PATS 3 F_r113 (pp F_r113) (ps F_r113) 33 0 I_r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r113 33 0 3 :=
  (runS hP V_r113.down c_w112.down (by decide) (by decide))

private noncomputable def F_r114 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 2)]
private noncomputable def I_r114 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r114)
private noncomputable def V_r114 : PLift (RootS F_r114 F_r114 I_r114 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w113 : PLift ((goW PATS 3 F_r114 (pp F_r114) (ps F_r114) 33 0 I_r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r114 33 0 3 :=
  (runS hP V_r114.down c_w113.down (by decide) (by decide))

private noncomputable def F_r115 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 3)]
private noncomputable def I_r115 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r115)
private noncomputable def V_r115 : PLift (RootS F_r115 F_r115 I_r115 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w114 : PLift ((goW PATS 3 F_r115 (pp F_r115) (ps F_r115) 33 0 I_r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r115 33 0 3 :=
  (runS hP V_r115.down c_w114.down (by decide) (by decide))

private noncomputable def F_r116 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 4)]
private noncomputable def I_r116 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r116)
private noncomputable def V_r116 : PLift (RootS F_r116 F_r116 I_r116 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w115 : PLift ((goW PATS 3 F_r116 (pp F_r116) (ps F_r116) 33 0 I_r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r116 33 0 3 :=
  (runS hP V_r116.down c_w115.down (by decide) (by decide))

private noncomputable def F_r117 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 5)]
private noncomputable def I_r117 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r117)
private noncomputable def V_r117 : PLift (RootS F_r117 F_r117 I_r117 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w116 : PLift ((goW PATS 3 F_r117 (pp F_r117) (ps F_r117) 33 0 I_r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r117 33 0 3 :=
  (runS hP V_r117.down c_w116.down (by decide) (by decide))

private noncomputable def c_w117 : PLift ((goW PATS 4 F_r112 (pp F_r112) (ps F_r112) 33 0 I_r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r112 31 0 4 :=
  (ext_split (ext_peel (fs := F_r112) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r112) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n112 hP, n113 hP, n114 hP, n115 hP, n116 hP]) (by decide)) (runS hP V_r112.down c_w117.down (by decide) (by decide)))

private noncomputable def F_r118 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4)]
private noncomputable def I_r118 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r118)
private noncomputable def V_r118 : PLift (RootS F_r118 F_r118 I_r118 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r119 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 1)]
private noncomputable def I_r119 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r119)
private noncomputable def V_r119 : PLift (RootS F_r119 F_r119 I_r119 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w118 : PLift ((goW PATS 3 F_r119 (pp F_r119) (ps F_r119) 33 0 I_r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r119 33 0 3 :=
  (runS hP V_r119.down c_w118.down (by decide) (by decide))

private noncomputable def F_r120 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 2)]
private noncomputable def I_r120 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r120)
private noncomputable def V_r120 : PLift (RootS F_r120 F_r120 I_r120 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w119 : PLift ((goW PATS 3 F_r120 (pp F_r120) (ps F_r120) 33 0 I_r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r120 33 0 3 :=
  (runS hP V_r120.down c_w119.down (by decide) (by decide))

private noncomputable def F_r121 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 3)]
private noncomputable def I_r121 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r121)
private noncomputable def V_r121 : PLift (RootS F_r121 F_r121 I_r121 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w120 : PLift ((goW PATS 3 F_r121 (pp F_r121) (ps F_r121) 33 0 I_r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r121 33 0 3 :=
  (runS hP V_r121.down c_w120.down (by decide) (by decide))

private noncomputable def F_r122 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 4)]
private noncomputable def I_r122 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r122)
private noncomputable def V_r122 : PLift (RootS F_r122 F_r122 I_r122 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w121 : PLift ((goW PATS 3 F_r122 (pp F_r122) (ps F_r122) 33 0 I_r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r122 33 0 3 :=
  (runS hP V_r122.down c_w121.down (by decide) (by decide))

private noncomputable def c_w122 : PLift ((goW PATS 4 F_r118 (pp F_r118) (ps F_r118) 33 0 I_r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r118 31 0 4 :=
  (ext_split (ext_peel (fs := F_r118) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r118) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n118 hP, n119 hP, n120 hP, n121 hP]) (by decide)) (runS hP V_r118.down c_w122.down (by decide) (by decide)))

private noncomputable def F_r123 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 5)]
private noncomputable def I_r123 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r123)
private noncomputable def V_r123 : PLift (RootS F_r123 F_r123 I_r123 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w123 : PLift ((goW PATS 4 F_r123 (pp F_r123) (ps F_r123) 31 0 I_r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r123 31 0 4 :=
  (runS hP V_r123.down c_w123.down (by decide) (by decide))

private noncomputable def F_r124 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 6)]
private noncomputable def I_r124 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r124)
private noncomputable def V_r124 : PLift (RootS F_r124 F_r124 I_r124 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w124 : PLift ((goW PATS 4 F_r124 (pp F_r124) (ps F_r124) 31 0 I_r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r124 31 0 4 :=
  (runS hP V_r124.down c_w124.down (by decide) (by decide))

private noncomputable def F_r125 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 7)]
private noncomputable def I_r125 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r125)
private noncomputable def V_r125 : PLift (RootS F_r125 F_r125 I_r125 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w125 : PLift ((goW PATS 4 F_r125 (pp F_r125) (ps F_r125) 31 0 I_r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r125 31 0 4 :=
  (runS hP V_r125.down c_w125.down (by decide) (by decide))

private noncomputable def F_r126 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 8)]
private noncomputable def I_r126 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r126)
private noncomputable def V_r126 : PLift (RootS F_r126 F_r126 I_r126 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w126 : PLift ((goW PATS 4 F_r126 (pp F_r126) (ps F_r126) 31 0 I_r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r126 31 0 4 :=
  (runS hP V_r126.down c_w126.down (by decide) (by decide))

private noncomputable def F_r127 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1)]
private noncomputable def I_r127 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r127)
private noncomputable def V_r127 : PLift (RootS F_r127 F_r127 I_r127 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r128 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 1)]
private noncomputable def I_r128 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r128)
private noncomputable def V_r128 : PLift (RootS F_r128 F_r128 I_r128 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w127 : PLift ((goW PATS 3 F_r128 (pp F_r128) (ps F_r128) 33 0 I_r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r128 33 0 3 :=
  (runS hP V_r128.down c_w127.down (by decide) (by decide))

private noncomputable def F_r129 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 2)]
private noncomputable def I_r129 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r129)
private noncomputable def V_r129 : PLift (RootS F_r129 F_r129 I_r129 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w128 : PLift ((goW PATS 3 F_r129 (pp F_r129) (ps F_r129) 33 0 I_r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r129 33 0 3 :=
  (runS hP V_r129.down c_w128.down (by decide) (by decide))

private noncomputable def F_r130 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 3)]
private noncomputable def I_r130 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r130)
private noncomputable def V_r130 : PLift (RootS F_r130 F_r130 I_r130 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w129 : PLift ((goW PATS 3 F_r130 (pp F_r130) (ps F_r130) 33 0 I_r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r130 33 0 3 :=
  (runS hP V_r130.down c_w129.down (by decide) (by decide))

private noncomputable def F_r131 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 4)]
private noncomputable def I_r131 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r131)
private noncomputable def V_r131 : PLift (RootS F_r131 F_r131 I_r131 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w130 : PLift ((goW PATS 3 F_r131 (pp F_r131) (ps F_r131) 33 0 I_r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r131 33 0 3 :=
  (runS hP V_r131.down c_w130.down (by decide) (by decide))

private noncomputable def F_r132 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 5)]
private noncomputable def I_r132 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r132)
private noncomputable def V_r132 : PLift (RootS F_r132 F_r132 I_r132 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w131 : PLift ((goW PATS 3 F_r132 (pp F_r132) (ps F_r132) 33 0 I_r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r132 33 0 3 :=
  (runS hP V_r132.down c_w131.down (by decide) (by decide))

private noncomputable def F_r133 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 6)]
private noncomputable def I_r133 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r133)
private noncomputable def V_r133 : PLift (RootS F_r133 F_r133 I_r133 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w132 : PLift ((goW PATS 3 F_r133 (pp F_r133) (ps F_r133) 33 0 I_r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r133 33 0 3 :=
  (runS hP V_r133.down c_w132.down (by decide) (by decide))

private noncomputable def c_w133 : PLift ((goW PATS 4 F_r127 (pp F_r127) (ps F_r127) 33 0 I_r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r127 31 0 4 :=
  (ext_split (ext_peel (fs := F_r127) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r127) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n127 hP, n128 hP, n129 hP, n130 hP, n131 hP, n132 hP]) (by decide)) (runS hP V_r127.down c_w133.down (by decide) (by decide)))

private noncomputable def F_r134 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2)]
private noncomputable def I_r134 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r134)
private noncomputable def V_r134 : PLift (RootS F_r134 F_r134 I_r134 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r135 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 1)]
private noncomputable def I_r135 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r135)
private noncomputable def V_r135 : PLift (RootS F_r135 F_r135 I_r135 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w134 : PLift ((goW PATS 3 F_r135 (pp F_r135) (ps F_r135) 33 0 I_r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r135 33 0 3 :=
  (runS hP V_r135.down c_w134.down (by decide) (by decide))

private noncomputable def F_r136 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 2)]
private noncomputable def I_r136 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r136)
private noncomputable def V_r136 : PLift (RootS F_r136 F_r136 I_r136 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w135 : PLift ((goW PATS 3 F_r136 (pp F_r136) (ps F_r136) 33 0 I_r136 [[2374, 3774, 645, 1685, 915, 480, 72, 2]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r136 33 0 3 :=
  (runS hP V_r136.down c_w135.down (by decide) (by decide))

private noncomputable def F_r137 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 3)]
private noncomputable def I_r137 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r137)
private noncomputable def V_r137 : PLift (RootS F_r137 F_r137 I_r137 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w136 : PLift ((goW PATS 3 F_r137 (pp F_r137) (ps F_r137) 33 0 I_r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r137 33 0 3 :=
  (runS hP V_r137.down c_w136.down (by decide) (by decide))

private noncomputable def F_r138 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
private noncomputable def I_r138 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r138)
private noncomputable def V_r138 : PLift (RootS F_r138 F_r138 I_r138 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w137 : PLift ((goW PATS 3 F_r138 (pp F_r138) (ps F_r138) 33 0 I_r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r138 33 0 3 :=
  (runS hP V_r138.down c_w137.down (by decide) (by decide))

private noncomputable def F_r139 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 5)]
private noncomputable def I_r139 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r139)
private noncomputable def V_r139 : PLift (RootS F_r139 F_r139 I_r139 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w138 : PLift ((goW PATS 3 F_r139 (pp F_r139) (ps F_r139) 33 0 I_r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r139 33 0 3 :=
  (runS hP V_r139.down c_w138.down (by decide) (by decide))

private noncomputable def c_w139 : PLift ((goW PATS 4 F_r134 (pp F_r134) (ps F_r134) 33 0 I_r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r134 31 0 4 :=
  (ext_split (ext_peel (fs := F_r134) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r134) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n134 hP, n135 hP, n136 hP, n137 hP, n138 hP]) (by decide)) (runS hP V_r134.down c_w139.down (by decide) (by decide)))

private noncomputable def F_r140 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3)]
private noncomputable def I_r140 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r140)
private noncomputable def V_r140 : PLift (RootS F_r140 F_r140 I_r140 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r141 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 1)]
private noncomputable def I_r141 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r141)
private noncomputable def V_r141 : PLift (RootS F_r141 F_r141 I_r141 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w140 : PLift ((goW PATS 3 F_r141 (pp F_r141) (ps F_r141) 33 0 I_r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r141 33 0 3 :=
  (runS hP V_r141.down c_w140.down (by decide) (by decide))

private noncomputable def F_r142 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 2)]
private noncomputable def I_r142 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r142)
private noncomputable def V_r142 : PLift (RootS F_r142 F_r142 I_r142 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w141 : PLift ((goW PATS 3 F_r142 (pp F_r142) (ps F_r142) 33 0 I_r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r142 33 0 3 :=
  (runS hP V_r142.down c_w141.down (by decide) (by decide))

private noncomputable def F_r143 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
private noncomputable def I_r143 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r143)
private noncomputable def V_r143 : PLift (RootS F_r143 F_r143 I_r143 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w142 : PLift ((goW PATS 3 F_r143 (pp F_r143) (ps F_r143) 33 0 I_r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r143 33 0 3 :=
  (runS hP V_r143.down c_w142.down (by decide) (by decide))

private noncomputable def F_r144 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 4)]
private noncomputable def I_r144 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r144)
private noncomputable def V_r144 : PLift (RootS F_r144 F_r144 I_r144 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w143 : PLift ((goW PATS 3 F_r144 (pp F_r144) (ps F_r144) 33 0 I_r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r144 33 0 3 :=
  (runS hP V_r144.down c_w143.down (by decide) (by decide))

private noncomputable def c_w144 : PLift ((goW PATS 4 F_r140 (pp F_r140) (ps F_r140) 33 0 I_r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r140 31 0 4 :=
  (ext_split (ext_peel (fs := F_r140) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r140) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n140 hP, n141 hP, n142 hP, n143 hP]) (by decide)) (runS hP V_r140.down c_w144.down (by decide) (by decide)))

private noncomputable def F_r145 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 4)]
private noncomputable def I_r145 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r145)
private noncomputable def V_r145 : PLift (RootS F_r145 F_r145 I_r145 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w145 : PLift ((goW PATS 4 F_r145 (pp F_r145) (ps F_r145) 31 0 I_r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r145 31 0 4 :=
  (runS hP V_r145.down c_w145.down (by decide) (by decide))

private noncomputable def F_r146 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 5)]
private noncomputable def I_r146 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r146)
private noncomputable def V_r146 : PLift (RootS F_r146 F_r146 I_r146 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w146 : PLift ((goW PATS 4 F_r146 (pp F_r146) (ps F_r146) 31 0 I_r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r146 31 0 4 :=
  (runS hP V_r146.down c_w146.down (by decide) (by decide))

private noncomputable def F_r147 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 6)]
private noncomputable def I_r147 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r147)
private noncomputable def V_r147 : PLift (RootS F_r147 F_r147 I_r147 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w147 : PLift ((goW PATS 4 F_r147 (pp F_r147) (ps F_r147) 31 0 I_r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r147 31 0 4 :=
  (runS hP V_r147.down c_w147.down (by decide) (by decide))

private noncomputable def F_r148 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 7)]
private noncomputable def I_r148 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r148)
private noncomputable def V_r148 : PLift (RootS F_r148 F_r148 I_r148 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w148 : PLift ((goW PATS 4 F_r148 (pp F_r148) (ps F_r148) 31 0 I_r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r148 31 0 4 :=
  (runS hP V_r148.down c_w148.down (by decide) (by decide))

private noncomputable def F_r149 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1)]
private noncomputable def I_r149 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r149)
private noncomputable def V_r149 : PLift (RootS F_r149 F_r149 I_r149 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r150 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 1)]
private noncomputable def I_r150 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r150)
private noncomputable def V_r150 : PLift (RootS F_r150 F_r150 I_r150 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w149 : PLift ((goW PATS 3 F_r150 (pp F_r150) (ps F_r150) 33 0 I_r150 [[2031, 2218, 502, 657, 176, 132]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r150 33 0 3 :=
  (runS hP V_r150.down c_w149.down (by decide) (by decide))

private noncomputable def F_r151 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 2)]
private noncomputable def I_r151 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r151)
private noncomputable def V_r151 : PLift (RootS F_r151 F_r151 I_r151 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w150 : PLift ((goW PATS 3 F_r151 (pp F_r151) (ps F_r151) 33 0 I_r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r151 33 0 3 :=
  (runS hP V_r151.down c_w150.down (by decide) (by decide))

private noncomputable def F_r152 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 3)]
private noncomputable def I_r152 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r152)
private noncomputable def V_r152 : PLift (RootS F_r152 F_r152 I_r152 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w151 : PLift ((goW PATS 3 F_r152 (pp F_r152) (ps F_r152) 33 0 I_r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r152 33 0 3 :=
  (runS hP V_r152.down c_w151.down (by decide) (by decide))

private noncomputable def F_r153 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 4)]
private noncomputable def I_r153 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r153)
private noncomputable def V_r153 : PLift (RootS F_r153 F_r153 I_r153 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w152 : PLift ((goW PATS 3 F_r153 (pp F_r153) (ps F_r153) 33 0 I_r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r153 33 0 3 :=
  (runS hP V_r153.down c_w152.down (by decide) (by decide))

private noncomputable def F_r154 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 5)]
private noncomputable def I_r154 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r154)
private noncomputable def V_r154 : PLift (RootS F_r154 F_r154 I_r154 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w153 : PLift ((goW PATS 3 F_r154 (pp F_r154) (ps F_r154) 33 0 I_r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r154 33 0 3 :=
  (runS hP V_r154.down c_w153.down (by decide) (by decide))

private noncomputable def c_w154 : PLift ((goW PATS 4 F_r149 (pp F_r149) (ps F_r149) 33 0 I_r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r149 31 0 4 :=
  (ext_split (ext_peel (fs := F_r149) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r149) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n149 hP, n150 hP, n151 hP, n152 hP, n153 hP]) (by decide)) (runS hP V_r149.down c_w154.down (by decide) (by decide)))

private noncomputable def F_r155 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2)]
private noncomputable def I_r155 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r155)
private noncomputable def V_r155 : PLift (RootS F_r155 F_r155 I_r155 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r156 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 1)]
private noncomputable def I_r156 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r156)
private noncomputable def V_r156 : PLift (RootS F_r156 F_r156 I_r156 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w155 : PLift ((goW PATS 3 F_r156 (pp F_r156) (ps F_r156) 33 0 I_r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r156 33 0 3 :=
  (runS hP V_r156.down c_w155.down (by decide) (by decide))

private noncomputable def F_r157 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 2)]
private noncomputable def I_r157 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r157)
private noncomputable def V_r157 : PLift (RootS F_r157 F_r157 I_r157 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w156 : PLift ((goW PATS 3 F_r157 (pp F_r157) (ps F_r157) 33 0 I_r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r157 33 0 3 :=
  (runS hP V_r157.down c_w156.down (by decide) (by decide))

private noncomputable def F_r158 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
private noncomputable def I_r158 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r158)
private noncomputable def V_r158 : PLift (RootS F_r158 F_r158 I_r158 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w157 : PLift ((goW PATS 3 F_r158 (pp F_r158) (ps F_r158) 33 0 I_r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r158 33 0 3 :=
  (runS hP V_r158.down c_w157.down (by decide) (by decide))

private noncomputable def F_r159 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 4)]
private noncomputable def I_r159 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r159)
private noncomputable def V_r159 : PLift (RootS F_r159 F_r159 I_r159 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w158 : PLift ((goW PATS 3 F_r159 (pp F_r159) (ps F_r159) 33 0 I_r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r159 33 0 3 :=
  (runS hP V_r159.down c_w158.down (by decide) (by decide))

private noncomputable def c_w159 : PLift ((goW PATS 4 F_r155 (pp F_r155) (ps F_r155) 33 0 I_r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r155 31 0 4 :=
  (ext_split (ext_peel (fs := F_r155) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r155) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n155 hP, n156 hP, n157 hP, n158 hP]) (by decide)) (runS hP V_r155.down c_w159.down (by decide) (by decide)))

private noncomputable def F_r160 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3)]
private noncomputable def I_r160 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r160)
private noncomputable def V_r160 : PLift (RootS F_r160 F_r160 I_r160 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w160 : PLift ((goW PATS 4 F_r160 (pp F_r160) (ps F_r160) 31 0 I_r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r160 31 0 4 :=
  (runS hP V_r160.down c_w160.down (by decide) (by decide))

private noncomputable def F_r161 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 4)]
private noncomputable def I_r161 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r161)
private noncomputable def V_r161 : PLift (RootS F_r161 F_r161 I_r161 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w161 : PLift ((goW PATS 4 F_r161 (pp F_r161) (ps F_r161) 31 0 I_r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r161 31 0 4 :=
  (runS hP V_r161.down c_w161.down (by decide) (by decide))

private noncomputable def F_r162 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 5)]
private noncomputable def I_r162 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r162)
private noncomputable def V_r162 : PLift (RootS F_r162 F_r162 I_r162 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w162 : PLift ((goW PATS 4 F_r162 (pp F_r162) (ps F_r162) 31 0 I_r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r162 31 0 4 :=
  (runS hP V_r162.down c_w162.down (by decide) (by decide))

private noncomputable def F_r163 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 6)]
private noncomputable def I_r163 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r163)
private noncomputable def V_r163 : PLift (RootS F_r163 F_r163 I_r163 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w163 : PLift ((goW PATS 4 F_r163 (pp F_r163) (ps F_r163) 31 0 I_r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r163 31 0 4 :=
  (runS hP V_r163.down c_w163.down (by decide) (by decide))

private noncomputable def F_r164 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1)]
private noncomputable def I_r164 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r164)
private noncomputable def V_r164 : PLift (RootS F_r164 F_r164 I_r164 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r165 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 1)]
private noncomputable def I_r165 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r165)
private noncomputable def V_r165 : PLift (RootS F_r165 F_r165 I_r165 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w164 : PLift ((goW PATS 3 F_r165 (pp F_r165) (ps F_r165) 33 0 I_r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r165 33 0 3 :=
  (runS hP V_r165.down c_w164.down (by decide) (by decide))

private noncomputable def F_r166 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 2)]
private noncomputable def I_r166 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r166)
private noncomputable def V_r166 : PLift (RootS F_r166 F_r166 I_r166 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w165 : PLift ((goW PATS 3 F_r166 (pp F_r166) (ps F_r166) 33 0 I_r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r166 33 0 3 :=
  (runS hP V_r166.down c_w165.down (by decide) (by decide))

private noncomputable def F_r167 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 3)]
private noncomputable def I_r167 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r167)
private noncomputable def V_r167 : PLift (RootS F_r167 F_r167 I_r167 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w166 : PLift ((goW PATS 3 F_r167 (pp F_r167) (ps F_r167) 33 0 I_r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r167 33 0 3 :=
  (runS hP V_r167.down c_w166.down (by decide) (by decide))

private noncomputable def F_r168 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 4)]
private noncomputable def I_r168 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r168)
private noncomputable def V_r168 : PLift (RootS F_r168 F_r168 I_r168 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w167 : PLift ((goW PATS 3 F_r168 (pp F_r168) (ps F_r168) 33 0 I_r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r168 33 0 3 :=
  (runS hP V_r168.down c_w167.down (by decide) (by decide))

private noncomputable def F_r169 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 5)]
private noncomputable def I_r169 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r169)
private noncomputable def V_r169 : PLift (RootS F_r169 F_r169 I_r169 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w168 : PLift ((goW PATS 3 F_r169 (pp F_r169) (ps F_r169) 33 0 I_r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r169 33 0 3 :=
  (runS hP V_r169.down c_w168.down (by decide) (by decide))

private noncomputable def c_w169 : PLift ((goW PATS 4 F_r164 (pp F_r164) (ps F_r164) 33 0 I_r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r164 31 0 4 :=
  (ext_split (ext_peel (fs := F_r164) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r164) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n164 hP, n165 hP, n166 hP, n167 hP, n168 hP]) (by decide)) (runS hP V_r164.down c_w169.down (by decide) (by decide)))

private noncomputable def F_r170 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 2)]
private noncomputable def I_r170 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r170)
private noncomputable def V_r170 : PLift (RootS F_r170 F_r170 I_r170 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w170 : PLift ((goW PATS 4 F_r170 (pp F_r170) (ps F_r170) 31 0 I_r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r170 31 0 4 :=
  (runS hP V_r170.down c_w170.down (by decide) (by decide))

private noncomputable def F_r171 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 3)]
private noncomputable def I_r171 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r171)
private noncomputable def V_r171 : PLift (RootS F_r171 F_r171 I_r171 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w171 : PLift ((goW PATS 4 F_r171 (pp F_r171) (ps F_r171) 31 0 I_r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r171 31 0 4 :=
  (runS hP V_r171.down c_w171.down (by decide) (by decide))

private noncomputable def F_r172 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 4)]
private noncomputable def I_r172 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r172)
private noncomputable def V_r172 : PLift (RootS F_r172 F_r172 I_r172 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w172 : PLift ((goW PATS 4 F_r172 (pp F_r172) (ps F_r172) 31 0 I_r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r172 31 0 4 :=
  (runS hP V_r172.down c_w172.down (by decide) (by decide))

private noncomputable def F_r173 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 5)]
private noncomputable def I_r173 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r173)
private noncomputable def V_r173 : PLift (RootS F_r173 F_r173 I_r173 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w173 : PLift ((goW PATS 4 F_r173 (pp F_r173) (ps F_r173) 31 0 I_r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r173 31 0 4 :=
  (runS hP V_r173.down c_w173.down (by decide) (by decide))

private noncomputable def F_r174 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 1)]
private noncomputable def I_r174 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r174)
private noncomputable def V_r174 : PLift (RootS F_r174 F_r174 I_r174 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w174 : PLift ((goW PATS 4 F_r174 (pp F_r174) (ps F_r174) 31 0 I_r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r174 31 0 4 :=
  (runS hP V_r174.down c_w174.down (by decide) (by decide))

private noncomputable def F_r175 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 2)]
private noncomputable def I_r175 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r175)
private noncomputable def V_r175 : PLift (RootS F_r175 F_r175 I_r175 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w175 : PLift ((goW PATS 4 F_r175 (pp F_r175) (ps F_r175) 31 0 I_r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r175 31 0 4 :=
  (runS hP V_r175.down c_w175.down (by decide) (by decide))

private noncomputable def F_r176 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 3)]
private noncomputable def I_r176 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r176)
private noncomputable def V_r176 : PLift (RootS F_r176 F_r176 I_r176 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w176 : PLift ((goW PATS 4 F_r176 (pp F_r176) (ps F_r176) 31 0 I_r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r176 31 0 4 :=
  (runS hP V_r176.down c_w176.down (by decide) (by decide))

private noncomputable def F_r177 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 4)]
private noncomputable def I_r177 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r177)
private noncomputable def V_r177 : PLift (RootS F_r177 F_r177 I_r177 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w177 : PLift ((goW PATS 4 F_r177 (pp F_r177) (ps F_r177) 31 0 I_r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r177 31 0 4 :=
  (runS hP V_r177.down c_w177.down (by decide) (by decide))

private noncomputable def F_r178 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 1)]
private noncomputable def I_r178 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r178)
private noncomputable def V_r178 : PLift (RootS F_r178 F_r178 I_r178 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w178 : PLift ((goW PATS 4 F_r178 (pp F_r178) (ps F_r178) 31 0 I_r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r178 31 0 4 :=
  (runS hP V_r178.down c_w178.down (by decide) (by decide))

private noncomputable def F_r179 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 2)]
private noncomputable def I_r179 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r179)
private noncomputable def V_r179 : PLift (RootS F_r179 F_r179 I_r179 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w179 : PLift ((goW PATS 4 F_r179 (pp F_r179) (ps F_r179) 31 0 I_r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r179 31 0 4 :=
  (runS hP V_r179.down c_w179.down (by decide) (by decide))

private noncomputable def F_r180 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 3)]
private noncomputable def I_r180 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r180)
private noncomputable def V_r180 : PLift (RootS F_r180 F_r180 I_r180 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w180 : PLift ((goW PATS 4 F_r180 (pp F_r180) (ps F_r180) 31 0 I_r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r180 31 0 4 :=
  (runS hP V_r180.down c_w180.down (by decide) (by decide))

private noncomputable def F_r181 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 7), (23, 1)]
private noncomputable def I_r181 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r181)
private noncomputable def V_r181 : PLift (RootS F_r181 F_r181 I_r181 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w181 : PLift ((goW PATS 4 F_r181 (pp F_r181) (ps F_r181) 31 0 I_r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r181 31 0 4 :=
  (runS hP V_r181.down c_w181.down (by decide) (by decide))

private noncomputable def F_r182 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 7), (23, 2)]
private noncomputable def I_r182 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r182)
private noncomputable def V_r182 : PLift (RootS F_r182 F_r182 I_r182 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w182 : PLift ((goW PATS 4 F_r182 (pp F_r182) (ps F_r182) 31 0 I_r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r182 31 0 4 :=
  (runS hP V_r182.down c_w182.down (by decide) (by decide))

private noncomputable def F_r183 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 8), (23, 1)]
private noncomputable def I_r183 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r183)
private noncomputable def V_r183 : PLift (RootS F_r183 F_r183 I_r183 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w183 : PLift ((goW PATS 4 F_r183 (pp F_r183) (ps F_r183) 31 0 I_r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r183 31 0 4 :=
  (runS hP V_r183.down c_w183.down (by decide) (by decide))

private noncomputable def F_r184 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 9), (23, 1)]
private noncomputable def I_r184 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r184)
private noncomputable def V_r184 : PLift (RootS F_r184 F_r184 I_r184 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w184 : PLift ((goW PATS 4 F_r184 (pp F_r184) (ps F_r184) 31 0 I_r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r184 31 0 4 :=
  (runS hP V_r184.down c_w184.down (by decide) (by decide))

private noncomputable def F_r185 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1)]
private noncomputable def I_r185 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r185)
private noncomputable def V_r185 : PLift (RootS F_r185 F_r185 I_r185 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r186 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r186 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r186)
private noncomputable def V_r186 : PLift (RootS F_r186 F_r186 I_r186 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w185 : PLift ((goW PATS 3 F_r186 (pp F_r186) (ps F_r186) 33 0 I_r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r186 33 0 3 :=
  (runS hP V_r186.down c_w185.down (by decide) (by decide))

private noncomputable def F_r187 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r187 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r187)
private noncomputable def V_r187 : PLift (RootS F_r187 F_r187 I_r187 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w186 : PLift ((goW PATS 3 F_r187 (pp F_r187) (ps F_r187) 33 0 I_r187 [[2096, 1259, 226, 1442, 241, 4, 1, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r187 33 0 3 :=
  (runS hP V_r187.down c_w186.down (by decide) (by decide))

private noncomputable def F_r188 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r188 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r188)
private noncomputable def V_r188 : PLift (RootS F_r188 F_r188 I_r188 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w187 : PLift ((goW PATS 3 F_r188 (pp F_r188) (ps F_r188) 33 0 I_r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r188 33 0 3 :=
  (runS hP V_r188.down c_w187.down (by decide) (by decide))

private noncomputable def F_r189 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r189 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r189)
private noncomputable def V_r189 : PLift (RootS F_r189 F_r189 I_r189 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w188 : PLift ((goW PATS 3 F_r189 (pp F_r189) (ps F_r189) 33 0 I_r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r189 33 0 3 :=
  (runS hP V_r189.down c_w188.down (by decide) (by decide))

private noncomputable def F_r190 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r190 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r190)
private noncomputable def V_r190 : PLift (RootS F_r190 F_r190 I_r190 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w189 : PLift ((goW PATS 3 F_r190 (pp F_r190) (ps F_r190) 33 0 I_r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r190 33 0 3 :=
  (runS hP V_r190.down c_w189.down (by decide) (by decide))

private noncomputable def F_r191 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 6)]
private noncomputable def I_r191 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r191)
private noncomputable def V_r191 : PLift (RootS F_r191 F_r191 I_r191 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w190 : PLift ((goW PATS 3 F_r191 (pp F_r191) (ps F_r191) 33 0 I_r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r191 33 0 3 :=
  (runS hP V_r191.down c_w190.down (by decide) (by decide))

private noncomputable def F_r192 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 7)]
private noncomputable def I_r192 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r192)
private noncomputable def V_r192 : PLift (RootS F_r192 F_r192 I_r192 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w191 : PLift ((goW PATS 3 F_r192 (pp F_r192) (ps F_r192) 33 0 I_r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r192 33 0 3 :=
  (runS hP V_r192.down c_w191.down (by decide) (by decide))

private noncomputable def c_w192 : PLift ((goW PATS 4 F_r185 (pp F_r185) (ps F_r185) 33 0 I_r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r185 31 0 4 :=
  (ext_split (ext_peel (fs := F_r185) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r185) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n185 hP, n186 hP, n187 hP, n188 hP, n189 hP, n190 hP, n191 hP]) (by decide)) (runS hP V_r185.down c_w192.down (by decide) (by decide)))

private noncomputable def F_r193 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2)]
private noncomputable def I_r193 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r193)
private noncomputable def V_r193 : PLift (RootS F_r193 F_r193 I_r193 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r194 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 1)]
private noncomputable def I_r194 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r194)
private noncomputable def V_r194 : PLift (RootS F_r194 F_r194 I_r194 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w193 : PLift ((goW PATS 3 F_r194 (pp F_r194) (ps F_r194) 33 0 I_r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r194 33 0 3 :=
  (runS hP V_r194.down c_w193.down (by decide) (by decide))

private noncomputable def F_r195 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 2)]
private noncomputable def I_r195 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r195)
private noncomputable def V_r195 : PLift (RootS F_r195 F_r195 I_r195 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w194 : PLift ((goW PATS 3 F_r195 (pp F_r195) (ps F_r195) 33 0 I_r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r195 33 0 3 :=
  (runS hP V_r195.down c_w194.down (by decide) (by decide))

private noncomputable def F_r196 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 3)]
private noncomputable def I_r196 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r196)
private noncomputable def V_r196 : PLift (RootS F_r196 F_r196 I_r196 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w195 : PLift ((goW PATS 3 F_r196 (pp F_r196) (ps F_r196) 33 0 I_r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r196 33 0 3 :=
  (runS hP V_r196.down c_w195.down (by decide) (by decide))

private noncomputable def F_r197 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 4)]
private noncomputable def I_r197 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r197)
private noncomputable def V_r197 : PLift (RootS F_r197 F_r197 I_r197 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w196 : PLift ((goW PATS 3 F_r197 (pp F_r197) (ps F_r197) 33 0 I_r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r197 33 0 3 :=
  (runS hP V_r197.down c_w196.down (by decide) (by decide))

private noncomputable def F_r198 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 5)]
private noncomputable def I_r198 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r198)
private noncomputable def V_r198 : PLift (RootS F_r198 F_r198 I_r198 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w197 : PLift ((goW PATS 3 F_r198 (pp F_r198) (ps F_r198) 33 0 I_r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r198 33 0 3 :=
  (runS hP V_r198.down c_w197.down (by decide) (by decide))

private noncomputable def F_r199 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 6)]
private noncomputable def I_r199 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r199)
private noncomputable def V_r199 : PLift (RootS F_r199 F_r199 I_r199 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w198 : PLift ((goW PATS 3 F_r199 (pp F_r199) (ps F_r199) 33 0 I_r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r199 33 0 3 :=
  (runS hP V_r199.down c_w198.down (by decide) (by decide))

private noncomputable def c_w199 : PLift ((goW PATS 4 F_r193 (pp F_r193) (ps F_r193) 33 0 I_r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r193 31 0 4 :=
  (ext_split (ext_peel (fs := F_r193) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r193) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n193 hP, n194 hP, n195 hP, n196 hP, n197 hP, n198 hP]) (by decide)) (runS hP V_r193.down c_w199.down (by decide) (by decide)))

private noncomputable def F_r200 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3)]
private noncomputable def I_r200 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r200)
private noncomputable def V_r200 : PLift (RootS F_r200 F_r200 I_r200 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r201 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 1)]
private noncomputable def I_r201 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r201)
private noncomputable def V_r201 : PLift (RootS F_r201 F_r201 I_r201 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w200 : PLift ((goW PATS 3 F_r201 (pp F_r201) (ps F_r201) 33 0 I_r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r201 33 0 3 :=
  (runS hP V_r201.down c_w200.down (by decide) (by decide))

private noncomputable def F_r202 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 2)]
private noncomputable def I_r202 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r202)
private noncomputable def V_r202 : PLift (RootS F_r202 F_r202 I_r202 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w201 : PLift ((goW PATS 3 F_r202 (pp F_r202) (ps F_r202) 33 0 I_r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n201 (hP : PatsOK PATS) : Ext F_r202 33 0 3 :=
  (runS hP V_r202.down c_w201.down (by decide) (by decide))

private noncomputable def F_r203 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 3)]
private noncomputable def I_r203 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r203)
private noncomputable def V_r203 : PLift (RootS F_r203 F_r203 I_r203 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w202 : PLift ((goW PATS 3 F_r203 (pp F_r203) (ps F_r203) 33 0 I_r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n202 (hP : PatsOK PATS) : Ext F_r203 33 0 3 :=
  (runS hP V_r203.down c_w202.down (by decide) (by decide))

private noncomputable def F_r204 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 4)]
private noncomputable def I_r204 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r204)
private noncomputable def V_r204 : PLift (RootS F_r204 F_r204 I_r204 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w203 : PLift ((goW PATS 3 F_r204 (pp F_r204) (ps F_r204) 33 0 I_r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n203 (hP : PatsOK PATS) : Ext F_r204 33 0 3 :=
  (runS hP V_r204.down c_w203.down (by decide) (by decide))

private noncomputable def F_r205 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 5)]
private noncomputable def I_r205 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r205)
private noncomputable def V_r205 : PLift (RootS F_r205 F_r205 I_r205 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w204 : PLift ((goW PATS 3 F_r205 (pp F_r205) (ps F_r205) 33 0 I_r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n204 (hP : PatsOK PATS) : Ext F_r205 33 0 3 :=
  (runS hP V_r205.down c_w204.down (by decide) (by decide))

private noncomputable def c_w205 : PLift ((goW PATS 4 F_r200 (pp F_r200) (ps F_r200) 33 0 I_r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n205 (hP : PatsOK PATS) : Ext F_r200 31 0 4 :=
  (ext_split (ext_peel (fs := F_r200) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r200) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n200 hP, n201 hP, n202 hP, n203 hP, n204 hP]) (by decide)) (runS hP V_r200.down c_w205.down (by decide) (by decide)))

private noncomputable def F_r206 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4)]
private noncomputable def I_r206 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r206)
private noncomputable def V_r206 : PLift (RootS F_r206 F_r206 I_r206 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w206 : PLift ((goW PATS 4 F_r206 (pp F_r206) (ps F_r206) 31 0 I_r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n206 (hP : PatsOK PATS) : Ext F_r206 31 0 4 :=
  (runS hP V_r206.down c_w206.down (by decide) (by decide))

private noncomputable def F_r207 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 5)]
private noncomputable def I_r207 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r207)
private noncomputable def V_r207 : PLift (RootS F_r207 F_r207 I_r207 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w207 : PLift ((goW PATS 4 F_r207 (pp F_r207) (ps F_r207) 31 0 I_r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n207 (hP : PatsOK PATS) : Ext F_r207 31 0 4 :=
  (runS hP V_r207.down c_w207.down (by decide) (by decide))

private noncomputable def F_r208 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 6)]
private noncomputable def I_r208 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r208)
private noncomputable def V_r208 : PLift (RootS F_r208 F_r208 I_r208 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w208 : PLift ((goW PATS 4 F_r208 (pp F_r208) (ps F_r208) 31 0 I_r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n208 (hP : PatsOK PATS) : Ext F_r208 31 0 4 :=
  (runS hP V_r208.down c_w208.down (by decide) (by decide))

private noncomputable def F_r209 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 7)]
private noncomputable def I_r209 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r209)
private noncomputable def V_r209 : PLift (RootS F_r209 F_r209 I_r209 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w209 : PLift ((goW PATS 4 F_r209 (pp F_r209) (ps F_r209) 31 0 I_r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n209 (hP : PatsOK PATS) : Ext F_r209 31 0 4 :=
  (runS hP V_r209.down c_w209.down (by decide) (by decide))

private noncomputable def F_r210 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1)]
private noncomputable def I_r210 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r210)
private noncomputable def V_r210 : PLift (RootS F_r210 F_r210 I_r210 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r211 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 1)]
private noncomputable def I_r211 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r211)
private noncomputable def V_r211 : PLift (RootS F_r211 F_r211 I_r211 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w210 : PLift ((goW PATS 3 F_r211 (pp F_r211) (ps F_r211) 33 0 I_r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n210 (hP : PatsOK PATS) : Ext F_r211 33 0 3 :=
  (runS hP V_r211.down c_w210.down (by decide) (by decide))

private noncomputable def F_r212 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 2)]
private noncomputable def I_r212 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r212)
private noncomputable def V_r212 : PLift (RootS F_r212 F_r212 I_r212 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w211 : PLift ((goW PATS 3 F_r212 (pp F_r212) (ps F_r212) 33 0 I_r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n211 (hP : PatsOK PATS) : Ext F_r212 33 0 3 :=
  (runS hP V_r212.down c_w211.down (by decide) (by decide))

private noncomputable def F_r213 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 3)]
private noncomputable def I_r213 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r213)
private noncomputable def V_r213 : PLift (RootS F_r213 F_r213 I_r213 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w212 : PLift ((goW PATS 3 F_r213 (pp F_r213) (ps F_r213) 33 0 I_r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n212 (hP : PatsOK PATS) : Ext F_r213 33 0 3 :=
  (runS hP V_r213.down c_w212.down (by decide) (by decide))

private noncomputable def F_r214 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 4)]
private noncomputable def I_r214 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r214)
private noncomputable def V_r214 : PLift (RootS F_r214 F_r214 I_r214 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w213 : PLift ((goW PATS 3 F_r214 (pp F_r214) (ps F_r214) 33 0 I_r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n213 (hP : PatsOK PATS) : Ext F_r214 33 0 3 :=
  (runS hP V_r214.down c_w213.down (by decide) (by decide))

private noncomputable def F_r215 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 5)]
private noncomputable def I_r215 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r215)
private noncomputable def V_r215 : PLift (RootS F_r215 F_r215 I_r215 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w214 : PLift ((goW PATS 3 F_r215 (pp F_r215) (ps F_r215) 33 0 I_r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n214 (hP : PatsOK PATS) : Ext F_r215 33 0 3 :=
  (runS hP V_r215.down c_w214.down (by decide) (by decide))

private noncomputable def F_r216 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 6)]
private noncomputable def I_r216 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r216)
private noncomputable def V_r216 : PLift (RootS F_r216 F_r216 I_r216 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w215 : PLift ((goW PATS 3 F_r216 (pp F_r216) (ps F_r216) 33 0 I_r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n215 (hP : PatsOK PATS) : Ext F_r216 33 0 3 :=
  (runS hP V_r216.down c_w215.down (by decide) (by decide))

private noncomputable def c_w216 : PLift ((goW PATS 4 F_r210 (pp F_r210) (ps F_r210) 33 0 I_r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n216 (hP : PatsOK PATS) : Ext F_r210 31 0 4 :=
  (ext_split (ext_peel (fs := F_r210) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r210) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n210 hP, n211 hP, n212 hP, n213 hP, n214 hP, n215 hP]) (by decide)) (runS hP V_r210.down c_w216.down (by decide) (by decide)))

private noncomputable def F_r217 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2)]
private noncomputable def I_r217 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r217)
private noncomputable def V_r217 : PLift (RootS F_r217 F_r217 I_r217 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r218 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 1)]
private noncomputable def I_r218 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r218)
private noncomputable def V_r218 : PLift (RootS F_r218 F_r218 I_r218 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w217 : PLift ((goW PATS 3 F_r218 (pp F_r218) (ps F_r218) 33 0 I_r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n217 (hP : PatsOK PATS) : Ext F_r218 33 0 3 :=
  (runS hP V_r218.down c_w217.down (by decide) (by decide))

private noncomputable def F_r219 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 2)]
private noncomputable def I_r219 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r219)
private noncomputable def V_r219 : PLift (RootS F_r219 F_r219 I_r219 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w218 : PLift ((goW PATS 3 F_r219 (pp F_r219) (ps F_r219) 33 0 I_r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n218 (hP : PatsOK PATS) : Ext F_r219 33 0 3 :=
  (runS hP V_r219.down c_w218.down (by decide) (by decide))

private noncomputable def F_r220 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 3)]
private noncomputable def I_r220 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r220)
private noncomputable def V_r220 : PLift (RootS F_r220 F_r220 I_r220 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w219 : PLift ((goW PATS 3 F_r220 (pp F_r220) (ps F_r220) 33 0 I_r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n219 (hP : PatsOK PATS) : Ext F_r220 33 0 3 :=
  (runS hP V_r220.down c_w219.down (by decide) (by decide))

private noncomputable def F_r221 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 4)]
private noncomputable def I_r221 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r221)
private noncomputable def V_r221 : PLift (RootS F_r221 F_r221 I_r221 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w220 : PLift ((goW PATS 3 F_r221 (pp F_r221) (ps F_r221) 33 0 I_r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n220 (hP : PatsOK PATS) : Ext F_r221 33 0 3 :=
  (runS hP V_r221.down c_w220.down (by decide) (by decide))

private noncomputable def F_r222 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 5)]
private noncomputable def I_r222 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r222)
private noncomputable def V_r222 : PLift (RootS F_r222 F_r222 I_r222 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w221 : PLift ((goW PATS 3 F_r222 (pp F_r222) (ps F_r222) 33 0 I_r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n221 (hP : PatsOK PATS) : Ext F_r222 33 0 3 :=
  (runS hP V_r222.down c_w221.down (by decide) (by decide))

private noncomputable def c_w222 : PLift ((goW PATS 4 F_r217 (pp F_r217) (ps F_r217) 33 0 I_r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n222 (hP : PatsOK PATS) : Ext F_r217 31 0 4 :=
  (ext_split (ext_peel (fs := F_r217) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r217) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n217 hP, n218 hP, n219 hP, n220 hP, n221 hP]) (by decide)) (runS hP V_r217.down c_w222.down (by decide) (by decide)))

private noncomputable def F_r223 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3)]
private noncomputable def I_r223 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r223)
private noncomputable def V_r223 : PLift (RootS F_r223 F_r223 I_r223 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w223 : PLift ((goW PATS 4 F_r223 (pp F_r223) (ps F_r223) 31 0 I_r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n223 (hP : PatsOK PATS) : Ext F_r223 31 0 4 :=
  (runS hP V_r223.down c_w223.down (by decide) (by decide))

private noncomputable def F_r224 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 4)]
private noncomputable def I_r224 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r224)
private noncomputable def V_r224 : PLift (RootS F_r224 F_r224 I_r224 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w224 : PLift ((goW PATS 4 F_r224 (pp F_r224) (ps F_r224) 31 0 I_r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n224 (hP : PatsOK PATS) : Ext F_r224 31 0 4 :=
  (runS hP V_r224.down c_w224.down (by decide) (by decide))

private noncomputable def F_r225 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 5)]
private noncomputable def I_r225 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r225)
private noncomputable def V_r225 : PLift (RootS F_r225 F_r225 I_r225 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w225 : PLift ((goW PATS 4 F_r225 (pp F_r225) (ps F_r225) 31 0 I_r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n225 (hP : PatsOK PATS) : Ext F_r225 31 0 4 :=
  (runS hP V_r225.down c_w225.down (by decide) (by decide))

private noncomputable def F_r226 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 6)]
private noncomputable def I_r226 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r226)
private noncomputable def V_r226 : PLift (RootS F_r226 F_r226 I_r226 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w226 : PLift ((goW PATS 4 F_r226 (pp F_r226) (ps F_r226) 31 0 I_r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n226 (hP : PatsOK PATS) : Ext F_r226 31 0 4 :=
  (runS hP V_r226.down c_w226.down (by decide) (by decide))

private noncomputable def F_r227 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1)]
private noncomputable def I_r227 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r227)
private noncomputable def V_r227 : PLift (RootS F_r227 F_r227 I_r227 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r228 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 1)]
private noncomputable def I_r228 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r228)
private noncomputable def V_r228 : PLift (RootS F_r228 F_r228 I_r228 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w227 : PLift ((goW PATS 3 F_r228 (pp F_r228) (ps F_r228) 33 0 I_r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n227 (hP : PatsOK PATS) : Ext F_r228 33 0 3 :=
  (runS hP V_r228.down c_w227.down (by decide) (by decide))

private noncomputable def F_r229 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 2)]
private noncomputable def I_r229 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r229)
private noncomputable def V_r229 : PLift (RootS F_r229 F_r229 I_r229 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w228 : PLift ((goW PATS 3 F_r229 (pp F_r229) (ps F_r229) 33 0 I_r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n228 (hP : PatsOK PATS) : Ext F_r229 33 0 3 :=
  (runS hP V_r229.down c_w228.down (by decide) (by decide))

private noncomputable def F_r230 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 3)]
private noncomputable def I_r230 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r230)
private noncomputable def V_r230 : PLift (RootS F_r230 F_r230 I_r230 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w229 : PLift ((goW PATS 3 F_r230 (pp F_r230) (ps F_r230) 33 0 I_r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n229 (hP : PatsOK PATS) : Ext F_r230 33 0 3 :=
  (runS hP V_r230.down c_w229.down (by decide) (by decide))

private noncomputable def F_r231 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 4)]
private noncomputable def I_r231 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r231)
private noncomputable def V_r231 : PLift (RootS F_r231 F_r231 I_r231 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w230 : PLift ((goW PATS 3 F_r231 (pp F_r231) (ps F_r231) 33 0 I_r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n230 (hP : PatsOK PATS) : Ext F_r231 33 0 3 :=
  (runS hP V_r231.down c_w230.down (by decide) (by decide))

private noncomputable def F_r232 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 5)]
private noncomputable def I_r232 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r232)
private noncomputable def V_r232 : PLift (RootS F_r232 F_r232 I_r232 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w231 : PLift ((goW PATS 3 F_r232 (pp F_r232) (ps F_r232) 33 0 I_r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n231 (hP : PatsOK PATS) : Ext F_r232 33 0 3 :=
  (runS hP V_r232.down c_w231.down (by decide) (by decide))

private noncomputable def c_w232 : PLift ((goW PATS 4 F_r227 (pp F_r227) (ps F_r227) 33 0 I_r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n232 (hP : PatsOK PATS) : Ext F_r227 31 0 4 :=
  (ext_split (ext_peel (fs := F_r227) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r227) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n227 hP, n228 hP, n229 hP, n230 hP, n231 hP]) (by decide)) (runS hP V_r227.down c_w232.down (by decide) (by decide)))

private noncomputable def F_r233 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2)]
private noncomputable def I_r233 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r233)
private noncomputable def V_r233 : PLift (RootS F_r233 F_r233 I_r233 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w233 : PLift ((goW PATS 4 F_r233 (pp F_r233) (ps F_r233) 31 0 I_r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n233 (hP : PatsOK PATS) : Ext F_r233 31 0 4 :=
  (runS hP V_r233.down c_w233.down (by decide) (by decide))

private noncomputable def F_r234 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 3)]
private noncomputable def I_r234 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r234)
private noncomputable def V_r234 : PLift (RootS F_r234 F_r234 I_r234 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w234 : PLift ((goW PATS 4 F_r234 (pp F_r234) (ps F_r234) 31 0 I_r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n234 (hP : PatsOK PATS) : Ext F_r234 31 0 4 :=
  (runS hP V_r234.down c_w234.down (by decide) (by decide))

private noncomputable def F_r235 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4)]
private noncomputable def I_r235 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r235)
private noncomputable def V_r235 : PLift (RootS F_r235 F_r235 I_r235 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w235 : PLift ((goW PATS 4 F_r235 (pp F_r235) (ps F_r235) 31 0 I_r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n235 (hP : PatsOK PATS) : Ext F_r235 31 0 4 :=
  (runS hP V_r235.down c_w235.down (by decide) (by decide))

private noncomputable def F_r236 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 5)]
private noncomputable def I_r236 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r236)
private noncomputable def V_r236 : PLift (RootS F_r236 F_r236 I_r236 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w236 : PLift ((goW PATS 4 F_r236 (pp F_r236) (ps F_r236) 31 0 I_r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n236 (hP : PatsOK PATS) : Ext F_r236 31 0 4 :=
  (runS hP V_r236.down c_w236.down (by decide) (by decide))

private noncomputable def F_r237 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1)]
private noncomputable def I_r237 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r237)
private noncomputable def V_r237 : PLift (RootS F_r237 F_r237 I_r237 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w237 : PLift ((goW PATS 4 F_r237 (pp F_r237) (ps F_r237) 31 0 I_r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n237 (hP : PatsOK PATS) : Ext F_r237 31 0 4 :=
  (runS hP V_r237.down c_w237.down (by decide) (by decide))

private noncomputable def F_r238 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 2)]
private noncomputable def I_r238 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r238)
private noncomputable def V_r238 : PLift (RootS F_r238 F_r238 I_r238 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w238 : PLift ((goW PATS 4 F_r238 (pp F_r238) (ps F_r238) 31 0 I_r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n238 (hP : PatsOK PATS) : Ext F_r238 31 0 4 :=
  (runS hP V_r238.down c_w238.down (by decide) (by decide))

private noncomputable def F_r239 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3)]
private noncomputable def I_r239 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r239)
private noncomputable def V_r239 : PLift (RootS F_r239 F_r239 I_r239 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w239 : PLift ((goW PATS 4 F_r239 (pp F_r239) (ps F_r239) 31 0 I_r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n239 (hP : PatsOK PATS) : Ext F_r239 31 0 4 :=
  (runS hP V_r239.down c_w239.down (by decide) (by decide))

private noncomputable def F_r240 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 4)]
private noncomputable def I_r240 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r240)
private noncomputable def V_r240 : PLift (RootS F_r240 F_r240 I_r240 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w240 : PLift ((goW PATS 4 F_r240 (pp F_r240) (ps F_r240) 31 0 I_r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n240 (hP : PatsOK PATS) : Ext F_r240 31 0 4 :=
  (runS hP V_r240.down c_w240.down (by decide) (by decide))

private noncomputable def F_r241 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 5)]
private noncomputable def I_r241 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r241)
private noncomputable def V_r241 : PLift (RootS F_r241 F_r241 I_r241 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w241 : PLift ((goW PATS 4 F_r241 (pp F_r241) (ps F_r241) 31 0 I_r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n241 (hP : PatsOK PATS) : Ext F_r241 31 0 4 :=
  (runS hP V_r241.down c_w241.down (by decide) (by decide))

private noncomputable def F_r242 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 1)]
private noncomputable def I_r242 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r242)
private noncomputable def V_r242 : PLift (RootS F_r242 F_r242 I_r242 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w242 : PLift ((goW PATS 4 F_r242 (pp F_r242) (ps F_r242) 31 0 I_r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n242 (hP : PatsOK PATS) : Ext F_r242 31 0 4 :=
  (runS hP V_r242.down c_w242.down (by decide) (by decide))

private noncomputable def F_r243 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 2)]
private noncomputable def I_r243 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r243)
private noncomputable def V_r243 : PLift (RootS F_r243 F_r243 I_r243 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w243 : PLift ((goW PATS 4 F_r243 (pp F_r243) (ps F_r243) 31 0 I_r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n243 (hP : PatsOK PATS) : Ext F_r243 31 0 4 :=
  (runS hP V_r243.down c_w243.down (by decide) (by decide))

private noncomputable def F_r244 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 3)]
private noncomputable def I_r244 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r244)
private noncomputable def V_r244 : PLift (RootS F_r244 F_r244 I_r244 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w244 : PLift ((goW PATS 4 F_r244 (pp F_r244) (ps F_r244) 31 0 I_r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n244 (hP : PatsOK PATS) : Ext F_r244 31 0 4 :=
  (runS hP V_r244.down c_w244.down (by decide) (by decide))

private noncomputable def F_r245 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 4)]
private noncomputable def I_r245 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r245)
private noncomputable def V_r245 : PLift (RootS F_r245 F_r245 I_r245 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w245 : PLift ((goW PATS 4 F_r245 (pp F_r245) (ps F_r245) 31 0 I_r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n245 (hP : PatsOK PATS) : Ext F_r245 31 0 4 :=
  (runS hP V_r245.down c_w245.down (by decide) (by decide))

private noncomputable def F_r246 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 1)]
private noncomputable def I_r246 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r246)
private noncomputable def V_r246 : PLift (RootS F_r246 F_r246 I_r246 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w246 : PLift ((goW PATS 4 F_r246 (pp F_r246) (ps F_r246) 31 0 I_r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n246 (hP : PatsOK PATS) : Ext F_r246 31 0 4 :=
  (runS hP V_r246.down c_w246.down (by decide) (by decide))

private noncomputable def F_r247 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 2)]
private noncomputable def I_r247 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r247)
private noncomputable def V_r247 : PLift (RootS F_r247 F_r247 I_r247 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w247 : PLift ((goW PATS 4 F_r247 (pp F_r247) (ps F_r247) 31 0 I_r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n247 (hP : PatsOK PATS) : Ext F_r247 31 0 4 :=
  (runS hP V_r247.down c_w247.down (by decide) (by decide))

private noncomputable def F_r248 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 3)]
private noncomputable def I_r248 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r248)
private noncomputable def V_r248 : PLift (RootS F_r248 F_r248 I_r248 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w248 : PLift ((goW PATS 4 F_r248 (pp F_r248) (ps F_r248) 31 0 I_r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n248 (hP : PatsOK PATS) : Ext F_r248 31 0 4 :=
  (runS hP V_r248.down c_w248.down (by decide) (by decide))

private noncomputable def F_r249 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 7), (23, 1)]
private noncomputable def I_r249 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r249)
private noncomputable def V_r249 : PLift (RootS F_r249 F_r249 I_r249 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w249 : PLift ((goW PATS 4 F_r249 (pp F_r249) (ps F_r249) 31 0 I_r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n249 (hP : PatsOK PATS) : Ext F_r249 31 0 4 :=
  (runS hP V_r249.down c_w249.down (by decide) (by decide))

private noncomputable def F_r250 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 7), (23, 2)]
private noncomputable def I_r250 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r250)
private noncomputable def V_r250 : PLift (RootS F_r250 F_r250 I_r250 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w250 : PLift ((goW PATS 4 F_r250 (pp F_r250) (ps F_r250) 31 0 I_r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n250 (hP : PatsOK PATS) : Ext F_r250 31 0 4 :=
  (runS hP V_r250.down c_w250.down (by decide) (by decide))

private noncomputable def F_r251 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 8), (23, 1)]
private noncomputable def I_r251 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r251)
private noncomputable def V_r251 : PLift (RootS F_r251 F_r251 I_r251 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w251 : PLift ((goW PATS 4 F_r251 (pp F_r251) (ps F_r251) 31 0 I_r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n251 (hP : PatsOK PATS) : Ext F_r251 31 0 4 :=
  (runS hP V_r251.down c_w251.down (by decide) (by decide))

private noncomputable def F_r252 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1)]
private noncomputable def I_r252 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r252)
private noncomputable def V_r252 : PLift (RootS F_r252 F_r252 I_r252 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r253 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r253 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r253)
private noncomputable def V_r253 : PLift (RootS F_r253 F_r253 I_r253 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w252 : PLift ((goW PATS 3 F_r253 (pp F_r253) (ps F_r253) 33 0 I_r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n252 (hP : PatsOK PATS) : Ext F_r253 33 0 3 :=
  (runS hP V_r253.down c_w252.down (by decide) (by decide))

private noncomputable def F_r254 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r254 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r254)
private noncomputable def V_r254 : PLift (RootS F_r254 F_r254 I_r254 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w253 : PLift ((goW PATS 3 F_r254 (pp F_r254) (ps F_r254) 33 0 I_r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n253 (hP : PatsOK PATS) : Ext F_r254 33 0 3 :=
  (runS hP V_r254.down c_w253.down (by decide) (by decide))

private noncomputable def F_r255 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r255 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r255)
private noncomputable def V_r255 : PLift (RootS F_r255 F_r255 I_r255 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w254 : PLift ((goW PATS 3 F_r255 (pp F_r255) (ps F_r255) 33 0 I_r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n254 (hP : PatsOK PATS) : Ext F_r255 33 0 3 :=
  (runS hP V_r255.down c_w254.down (by decide) (by decide))

private noncomputable def F_r256 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r256 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r256)
private noncomputable def V_r256 : PLift (RootS F_r256 F_r256 I_r256 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w255 : PLift ((goW PATS 3 F_r256 (pp F_r256) (ps F_r256) 33 0 I_r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n255 (hP : PatsOK PATS) : Ext F_r256 33 0 3 :=
  (runS hP V_r256.down c_w255.down (by decide) (by decide))

private noncomputable def F_r257 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r257 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r257)
private noncomputable def V_r257 : PLift (RootS F_r257 F_r257 I_r257 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w256 : PLift ((goW PATS 3 F_r257 (pp F_r257) (ps F_r257) 33 0 I_r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n256 (hP : PatsOK PATS) : Ext F_r257 33 0 3 :=
  (runS hP V_r257.down c_w256.down (by decide) (by decide))

private noncomputable def F_r258 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 6)]
private noncomputable def I_r258 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r258)
private noncomputable def V_r258 : PLift (RootS F_r258 F_r258 I_r258 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w257 : PLift ((goW PATS 3 F_r258 (pp F_r258) (ps F_r258) 33 0 I_r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n257 (hP : PatsOK PATS) : Ext F_r258 33 0 3 :=
  (runS hP V_r258.down c_w257.down (by decide) (by decide))

private noncomputable def c_w258 : PLift ((goW PATS 4 F_r252 (pp F_r252) (ps F_r252) 33 0 I_r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n258 (hP : PatsOK PATS) : Ext F_r252 31 0 4 :=
  (ext_split (ext_peel (fs := F_r252) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r252) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n252 hP, n253 hP, n254 hP, n255 hP, n256 hP, n257 hP]) (by decide)) (runS hP V_r252.down c_w258.down (by decide) (by decide)))

private noncomputable def F_r259 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2)]
private noncomputable def I_r259 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r259)
private noncomputable def V_r259 : PLift (RootS F_r259 F_r259 I_r259 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r260 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 1)]
private noncomputable def I_r260 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r260)
private noncomputable def V_r260 : PLift (RootS F_r260 F_r260 I_r260 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w259 : PLift ((goW PATS 3 F_r260 (pp F_r260) (ps F_r260) 33 0 I_r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n259 (hP : PatsOK PATS) : Ext F_r260 33 0 3 :=
  (runS hP V_r260.down c_w259.down (by decide) (by decide))

private noncomputable def F_r261 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 2)]
private noncomputable def I_r261 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r261)
private noncomputable def V_r261 : PLift (RootS F_r261 F_r261 I_r261 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w260 : PLift ((goW PATS 3 F_r261 (pp F_r261) (ps F_r261) 33 0 I_r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n260 (hP : PatsOK PATS) : Ext F_r261 33 0 3 :=
  (runS hP V_r261.down c_w260.down (by decide) (by decide))

private noncomputable def F_r262 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 3)]
private noncomputable def I_r262 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r262)
private noncomputable def V_r262 : PLift (RootS F_r262 F_r262 I_r262 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w261 : PLift ((goW PATS 3 F_r262 (pp F_r262) (ps F_r262) 33 0 I_r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n261 (hP : PatsOK PATS) : Ext F_r262 33 0 3 :=
  (runS hP V_r262.down c_w261.down (by decide) (by decide))

private noncomputable def F_r263 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 4)]
private noncomputable def I_r263 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r263)
private noncomputable def V_r263 : PLift (RootS F_r263 F_r263 I_r263 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w262 : PLift ((goW PATS 3 F_r263 (pp F_r263) (ps F_r263) 33 0 I_r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n262 (hP : PatsOK PATS) : Ext F_r263 33 0 3 :=
  (runS hP V_r263.down c_w262.down (by decide) (by decide))

private noncomputable def F_r264 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 5)]
private noncomputable def I_r264 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r264)
private noncomputable def V_r264 : PLift (RootS F_r264 F_r264 I_r264 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w263 : PLift ((goW PATS 3 F_r264 (pp F_r264) (ps F_r264) 33 0 I_r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n263 (hP : PatsOK PATS) : Ext F_r264 33 0 3 :=
  (runS hP V_r264.down c_w263.down (by decide) (by decide))

private noncomputable def c_w264 : PLift ((goW PATS 4 F_r259 (pp F_r259) (ps F_r259) 33 0 I_r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n264 (hP : PatsOK PATS) : Ext F_r259 31 0 4 :=
  (ext_split (ext_peel (fs := F_r259) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r259) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n259 hP, n260 hP, n261 hP, n262 hP, n263 hP]) (by decide)) (runS hP V_r259.down c_w264.down (by decide) (by decide)))

private noncomputable def F_r265 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3)]
private noncomputable def I_r265 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r265)
private noncomputable def V_r265 : PLift (RootS F_r265 F_r265 I_r265 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r266 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 1)]
private noncomputable def I_r266 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r266)
private noncomputable def V_r266 : PLift (RootS F_r266 F_r266 I_r266 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w265 : PLift ((goW PATS 3 F_r266 (pp F_r266) (ps F_r266) 33 0 I_r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n265 (hP : PatsOK PATS) : Ext F_r266 33 0 3 :=
  (runS hP V_r266.down c_w265.down (by decide) (by decide))

private noncomputable def F_r267 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 2)]
private noncomputable def I_r267 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r267)
private noncomputable def V_r267 : PLift (RootS F_r267 F_r267 I_r267 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w266 : PLift ((goW PATS 3 F_r267 (pp F_r267) (ps F_r267) 33 0 I_r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n266 (hP : PatsOK PATS) : Ext F_r267 33 0 3 :=
  (runS hP V_r267.down c_w266.down (by decide) (by decide))

private noncomputable def F_r268 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 3)]
private noncomputable def I_r268 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r268)
private noncomputable def V_r268 : PLift (RootS F_r268 F_r268 I_r268 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w267 : PLift ((goW PATS 3 F_r268 (pp F_r268) (ps F_r268) 33 0 I_r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n267 (hP : PatsOK PATS) : Ext F_r268 33 0 3 :=
  (runS hP V_r268.down c_w267.down (by decide) (by decide))

private noncomputable def F_r269 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 4)]
private noncomputable def I_r269 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r269)
private noncomputable def V_r269 : PLift (RootS F_r269 F_r269 I_r269 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w268 : PLift ((goW PATS 3 F_r269 (pp F_r269) (ps F_r269) 33 0 I_r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n268 (hP : PatsOK PATS) : Ext F_r269 33 0 3 :=
  (runS hP V_r269.down c_w268.down (by decide) (by decide))

private noncomputable def c_w269 : PLift ((goW PATS 4 F_r265 (pp F_r265) (ps F_r265) 33 0 I_r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n269 (hP : PatsOK PATS) : Ext F_r265 31 0 4 :=
  (ext_split (ext_peel (fs := F_r265) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r265) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n265 hP, n266 hP, n267 hP, n268 hP]) (by decide)) (runS hP V_r265.down c_w269.down (by decide) (by decide)))

private noncomputable def F_r270 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 4)]
private noncomputable def I_r270 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r270)
private noncomputable def V_r270 : PLift (RootS F_r270 F_r270 I_r270 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w270 : PLift ((goW PATS 4 F_r270 (pp F_r270) (ps F_r270) 31 0 I_r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n270 (hP : PatsOK PATS) : Ext F_r270 31 0 4 :=
  (runS hP V_r270.down c_w270.down (by decide) (by decide))

private noncomputable def F_r271 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 5)]
private noncomputable def I_r271 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r271)
private noncomputable def V_r271 : PLift (RootS F_r271 F_r271 I_r271 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w271 : PLift ((goW PATS 4 F_r271 (pp F_r271) (ps F_r271) 31 0 I_r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n271 (hP : PatsOK PATS) : Ext F_r271 31 0 4 :=
  (runS hP V_r271.down c_w271.down (by decide) (by decide))

private noncomputable def F_r272 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 6)]
private noncomputable def I_r272 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r272)
private noncomputable def V_r272 : PLift (RootS F_r272 F_r272 I_r272 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w272 : PLift ((goW PATS 4 F_r272 (pp F_r272) (ps F_r272) 31 0 I_r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n272 (hP : PatsOK PATS) : Ext F_r272 31 0 4 :=
  (runS hP V_r272.down c_w272.down (by decide) (by decide))

private noncomputable def F_r273 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 7)]
private noncomputable def I_r273 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r273)
private noncomputable def V_r273 : PLift (RootS F_r273 F_r273 I_r273 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w273 : PLift ((goW PATS 4 F_r273 (pp F_r273) (ps F_r273) 31 0 I_r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n273 (hP : PatsOK PATS) : Ext F_r273 31 0 4 :=
  (runS hP V_r273.down c_w273.down (by decide) (by decide))

private noncomputable def F_r274 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1)]
private noncomputable def I_r274 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r274)
private noncomputable def V_r274 : PLift (RootS F_r274 F_r274 I_r274 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r275 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 1)]
private noncomputable def I_r275 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r275)
private noncomputable def V_r275 : PLift (RootS F_r275 F_r275 I_r275 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w274 : PLift ((goW PATS 3 F_r275 (pp F_r275) (ps F_r275) 33 0 I_r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n274 (hP : PatsOK PATS) : Ext F_r275 33 0 3 :=
  (runS hP V_r275.down c_w274.down (by decide) (by decide))

private noncomputable def F_r276 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 2)]
private noncomputable def I_r276 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r276)
private noncomputable def V_r276 : PLift (RootS F_r276 F_r276 I_r276 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w275 : PLift ((goW PATS 3 F_r276 (pp F_r276) (ps F_r276) 33 0 I_r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n275 (hP : PatsOK PATS) : Ext F_r276 33 0 3 :=
  (runS hP V_r276.down c_w275.down (by decide) (by decide))

private noncomputable def F_r277 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 3)]
private noncomputable def I_r277 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r277)
private noncomputable def V_r277 : PLift (RootS F_r277 F_r277 I_r277 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w276 : PLift ((goW PATS 3 F_r277 (pp F_r277) (ps F_r277) 33 0 I_r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n276 (hP : PatsOK PATS) : Ext F_r277 33 0 3 :=
  (runS hP V_r277.down c_w276.down (by decide) (by decide))

private noncomputable def F_r278 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 4)]
private noncomputable def I_r278 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r278)
private noncomputable def V_r278 : PLift (RootS F_r278 F_r278 I_r278 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w277 : PLift ((goW PATS 3 F_r278 (pp F_r278) (ps F_r278) 33 0 I_r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n277 (hP : PatsOK PATS) : Ext F_r278 33 0 3 :=
  (runS hP V_r278.down c_w277.down (by decide) (by decide))

private noncomputable def F_r279 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 5)]
private noncomputable def I_r279 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r279)
private noncomputable def V_r279 : PLift (RootS F_r279 F_r279 I_r279 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w278 : PLift ((goW PATS 3 F_r279 (pp F_r279) (ps F_r279) 33 0 I_r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n278 (hP : PatsOK PATS) : Ext F_r279 33 0 3 :=
  (runS hP V_r279.down c_w278.down (by decide) (by decide))

private noncomputable def c_w279 : PLift ((goW PATS 4 F_r274 (pp F_r274) (ps F_r274) 33 0 I_r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n279 (hP : PatsOK PATS) : Ext F_r274 31 0 4 :=
  (ext_split (ext_peel (fs := F_r274) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r274) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n274 hP, n275 hP, n276 hP, n277 hP, n278 hP]) (by decide)) (runS hP V_r274.down c_w279.down (by decide) (by decide)))

private noncomputable def F_r280 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2)]
private noncomputable def I_r280 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r280)
private noncomputable def V_r280 : PLift (RootS F_r280 F_r280 I_r280 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r281 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 1)]
private noncomputable def I_r281 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r281)
private noncomputable def V_r281 : PLift (RootS F_r281 F_r281 I_r281 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w280 : PLift ((goW PATS 3 F_r281 (pp F_r281) (ps F_r281) 33 0 I_r281 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n280 (hP : PatsOK PATS) : Ext F_r281 33 0 3 :=
  (runS hP V_r281.down c_w280.down (by decide) (by decide))

private noncomputable def F_r282 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 2)]
private noncomputable def I_r282 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r282)
private noncomputable def V_r282 : PLift (RootS F_r282 F_r282 I_r282 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w281 : PLift ((goW PATS 3 F_r282 (pp F_r282) (ps F_r282) 33 0 I_r282 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n281 (hP : PatsOK PATS) : Ext F_r282 33 0 3 :=
  (runS hP V_r282.down c_w281.down (by decide) (by decide))

private noncomputable def F_r283 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 3)]
private noncomputable def I_r283 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r283)
private noncomputable def V_r283 : PLift (RootS F_r283 F_r283 I_r283 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w282 : PLift ((goW PATS 3 F_r283 (pp F_r283) (ps F_r283) 33 0 I_r283 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n282 (hP : PatsOK PATS) : Ext F_r283 33 0 3 :=
  (runS hP V_r283.down c_w282.down (by decide) (by decide))

private noncomputable def F_r284 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 4)]
private noncomputable def I_r284 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r284)
private noncomputable def V_r284 : PLift (RootS F_r284 F_r284 I_r284 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w283 : PLift ((goW PATS 3 F_r284 (pp F_r284) (ps F_r284) 33 0 I_r284 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n283 (hP : PatsOK PATS) : Ext F_r284 33 0 3 :=
  (runS hP V_r284.down c_w283.down (by decide) (by decide))

private noncomputable def c_w284 : PLift ((goW PATS 4 F_r280 (pp F_r280) (ps F_r280) 33 0 I_r280 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n284 (hP : PatsOK PATS) : Ext F_r280 31 0 4 :=
  (ext_split (ext_peel (fs := F_r280) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r280) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n280 hP, n281 hP, n282 hP, n283 hP]) (by decide)) (runS hP V_r280.down c_w284.down (by decide) (by decide)))

private noncomputable def F_r285 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3)]
private noncomputable def I_r285 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r285)
private noncomputable def V_r285 : PLift (RootS F_r285 F_r285 I_r285 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w285 : PLift ((goW PATS 4 F_r285 (pp F_r285) (ps F_r285) 31 0 I_r285 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n285 (hP : PatsOK PATS) : Ext F_r285 31 0 4 :=
  (runS hP V_r285.down c_w285.down (by decide) (by decide))

private noncomputable def F_r286 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 4)]
private noncomputable def I_r286 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r286)
private noncomputable def V_r286 : PLift (RootS F_r286 F_r286 I_r286 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w286 : PLift ((goW PATS 4 F_r286 (pp F_r286) (ps F_r286) 31 0 I_r286 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n286 (hP : PatsOK PATS) : Ext F_r286 31 0 4 :=
  (runS hP V_r286.down c_w286.down (by decide) (by decide))

private noncomputable def F_r287 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 5)]
private noncomputable def I_r287 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r287)
private noncomputable def V_r287 : PLift (RootS F_r287 F_r287 I_r287 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w287 : PLift ((goW PATS 4 F_r287 (pp F_r287) (ps F_r287) 31 0 I_r287 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n287 (hP : PatsOK PATS) : Ext F_r287 31 0 4 :=
  (runS hP V_r287.down c_w287.down (by decide) (by decide))

private noncomputable def F_r288 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 6)]
private noncomputable def I_r288 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r288)
private noncomputable def V_r288 : PLift (RootS F_r288 F_r288 I_r288 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w288 : PLift ((goW PATS 4 F_r288 (pp F_r288) (ps F_r288) 31 0 I_r288 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n288 (hP : PatsOK PATS) : Ext F_r288 31 0 4 :=
  (runS hP V_r288.down c_w288.down (by decide) (by decide))

private noncomputable def F_r289 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1)]
private noncomputable def I_r289 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r289)
private noncomputable def V_r289 : PLift (RootS F_r289 F_r289 I_r289 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r290 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 1)]
private noncomputable def I_r290 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r290)
private noncomputable def V_r290 : PLift (RootS F_r290 F_r290 I_r290 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w289 : PLift ((goW PATS 3 F_r290 (pp F_r290) (ps F_r290) 33 0 I_r290 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n289 (hP : PatsOK PATS) : Ext F_r290 33 0 3 :=
  (runS hP V_r290.down c_w289.down (by decide) (by decide))

private noncomputable def F_r291 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 2)]
private noncomputable def I_r291 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r291)
private noncomputable def V_r291 : PLift (RootS F_r291 F_r291 I_r291 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w290 : PLift ((goW PATS 3 F_r291 (pp F_r291) (ps F_r291) 33 0 I_r291 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n290 (hP : PatsOK PATS) : Ext F_r291 33 0 3 :=
  (runS hP V_r291.down c_w290.down (by decide) (by decide))

private noncomputable def F_r292 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 3)]
private noncomputable def I_r292 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r292)
private noncomputable def V_r292 : PLift (RootS F_r292 F_r292 I_r292 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w291 : PLift ((goW PATS 3 F_r292 (pp F_r292) (ps F_r292) 33 0 I_r292 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n291 (hP : PatsOK PATS) : Ext F_r292 33 0 3 :=
  (runS hP V_r292.down c_w291.down (by decide) (by decide))

private noncomputable def F_r293 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 4)]
private noncomputable def I_r293 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r293)
private noncomputable def V_r293 : PLift (RootS F_r293 F_r293 I_r293 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w292 : PLift ((goW PATS 3 F_r293 (pp F_r293) (ps F_r293) 33 0 I_r293 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n292 (hP : PatsOK PATS) : Ext F_r293 33 0 3 :=
  (runS hP V_r293.down c_w292.down (by decide) (by decide))

private noncomputable def c_w293 : PLift ((goW PATS 4 F_r289 (pp F_r289) (ps F_r289) 33 0 I_r289 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n293 (hP : PatsOK PATS) : Ext F_r289 31 0 4 :=
  (ext_split (ext_peel (fs := F_r289) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r289) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n289 hP, n290 hP, n291 hP, n292 hP]) (by decide)) (runS hP V_r289.down c_w293.down (by decide) (by decide)))

private noncomputable def F_r294 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2)]
private noncomputable def I_r294 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r294)
private noncomputable def V_r294 : PLift (RootS F_r294 F_r294 I_r294 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w294 : PLift ((goW PATS 4 F_r294 (pp F_r294) (ps F_r294) 31 0 I_r294 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n294 (hP : PatsOK PATS) : Ext F_r294 31 0 4 :=
  (runS hP V_r294.down c_w294.down (by decide) (by decide))

private noncomputable def F_r295 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3)]
private noncomputable def I_r295 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r295)
private noncomputable def V_r295 : PLift (RootS F_r295 F_r295 I_r295 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w295 : PLift ((goW PATS 4 F_r295 (pp F_r295) (ps F_r295) 31 0 I_r295 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n295 (hP : PatsOK PATS) : Ext F_r295 31 0 4 :=
  (runS hP V_r295.down c_w295.down (by decide) (by decide))

private noncomputable def F_r296 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 4)]
private noncomputable def I_r296 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r296)
private noncomputable def V_r296 : PLift (RootS F_r296 F_r296 I_r296 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w296 : PLift ((goW PATS 4 F_r296 (pp F_r296) (ps F_r296) 31 0 I_r296 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n296 (hP : PatsOK PATS) : Ext F_r296 31 0 4 :=
  (runS hP V_r296.down c_w296.down (by decide) (by decide))

private noncomputable def F_r297 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 5)]
private noncomputable def I_r297 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r297)
private noncomputable def V_r297 : PLift (RootS F_r297 F_r297 I_r297 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w297 : PLift ((goW PATS 4 F_r297 (pp F_r297) (ps F_r297) 31 0 I_r297 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n297 (hP : PatsOK PATS) : Ext F_r297 31 0 4 :=
  (runS hP V_r297.down c_w297.down (by decide) (by decide))

private noncomputable def F_r298 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 1)]
private noncomputable def I_r298 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r298)
private noncomputable def V_r298 : PLift (RootS F_r298 F_r298 I_r298 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w298 : PLift ((goW PATS 4 F_r298 (pp F_r298) (ps F_r298) 31 0 I_r298 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n298 (hP : PatsOK PATS) : Ext F_r298 31 0 4 :=
  (runS hP V_r298.down c_w298.down (by decide) (by decide))

private noncomputable def F_r299 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 2)]
private noncomputable def I_r299 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r299)
private noncomputable def V_r299 : PLift (RootS F_r299 F_r299 I_r299 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w299 : PLift ((goW PATS 4 F_r299 (pp F_r299) (ps F_r299) 31 0 I_r299 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n299 (hP : PatsOK PATS) : Ext F_r299 31 0 4 :=
  (runS hP V_r299.down c_w299.down (by decide) (by decide))

private noncomputable def F_r300 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 3)]
private noncomputable def I_r300 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r300)
private noncomputable def V_r300 : PLift (RootS F_r300 F_r300 I_r300 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w300 : PLift ((goW PATS 4 F_r300 (pp F_r300) (ps F_r300) 31 0 I_r300 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n300 (hP : PatsOK PATS) : Ext F_r300 31 0 4 :=
  (runS hP V_r300.down c_w300.down (by decide) (by decide))

private noncomputable def F_r301 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 4)]
private noncomputable def I_r301 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r301)
private noncomputable def V_r301 : PLift (RootS F_r301 F_r301 I_r301 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w301 : PLift ((goW PATS 4 F_r301 (pp F_r301) (ps F_r301) 31 0 I_r301 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n301 (hP : PatsOK PATS) : Ext F_r301 31 0 4 :=
  (runS hP V_r301.down c_w301.down (by decide) (by decide))

private noncomputable def F_r302 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1)]
private noncomputable def I_r302 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r302)
private noncomputable def V_r302 : PLift (RootS F_r302 F_r302 I_r302 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w302 : PLift ((goW PATS 4 F_r302 (pp F_r302) (ps F_r302) 31 0 I_r302 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n302 (hP : PatsOK PATS) : Ext F_r302 31 0 4 :=
  (runS hP V_r302.down c_w302.down (by decide) (by decide))

private noncomputable def F_r303 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 2)]
private noncomputable def I_r303 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r303)
private noncomputable def V_r303 : PLift (RootS F_r303 F_r303 I_r303 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w303 : PLift ((goW PATS 4 F_r303 (pp F_r303) (ps F_r303) 31 0 I_r303 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n303 (hP : PatsOK PATS) : Ext F_r303 31 0 4 :=
  (runS hP V_r303.down c_w303.down (by decide) (by decide))

private noncomputable def F_r304 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 3)]
private noncomputable def I_r304 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r304)
private noncomputable def V_r304 : PLift (RootS F_r304 F_r304 I_r304 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w304 : PLift ((goW PATS 4 F_r304 (pp F_r304) (ps F_r304) 31 0 I_r304 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n304 (hP : PatsOK PATS) : Ext F_r304 31 0 4 :=
  (runS hP V_r304.down c_w304.down (by decide) (by decide))

private noncomputable def F_r305 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 6), (23, 1)]
private noncomputable def I_r305 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r305)
private noncomputable def V_r305 : PLift (RootS F_r305 F_r305 I_r305 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w305 : PLift ((goW PATS 4 F_r305 (pp F_r305) (ps F_r305) 31 0 I_r305 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n305 (hP : PatsOK PATS) : Ext F_r305 31 0 4 :=
  (runS hP V_r305.down c_w305.down (by decide) (by decide))

private noncomputable def F_r306 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 6), (23, 2)]
private noncomputable def I_r306 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r306)
private noncomputable def V_r306 : PLift (RootS F_r306 F_r306 I_r306 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w306 : PLift ((goW PATS 4 F_r306 (pp F_r306) (ps F_r306) 31 0 I_r306 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n306 (hP : PatsOK PATS) : Ext F_r306 31 0 4 :=
  (runS hP V_r306.down c_w306.down (by decide) (by decide))

private noncomputable def F_r307 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 7), (23, 1)]
private noncomputable def I_r307 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r307)
private noncomputable def V_r307 : PLift (RootS F_r307 F_r307 I_r307 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w307 : PLift ((goW PATS 4 F_r307 (pp F_r307) (ps F_r307) 31 0 I_r307 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n307 (hP : PatsOK PATS) : Ext F_r307 31 0 4 :=
  (runS hP V_r307.down c_w307.down (by decide) (by decide))

private noncomputable def F_r308 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1)]
private noncomputable def I_r308 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r308)
private noncomputable def V_r308 : PLift (RootS F_r308 F_r308 I_r308 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r309 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r309 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r309)
private noncomputable def V_r309 : PLift (RootS F_r309 F_r309 I_r309 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w308 : PLift ((goW PATS 3 F_r309 (pp F_r309) (ps F_r309) 33 0 I_r309 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n308 (hP : PatsOK PATS) : Ext F_r309 33 0 3 :=
  (runS hP V_r309.down c_w308.down (by decide) (by decide))

private noncomputable def F_r310 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r310 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r310)
private noncomputable def V_r310 : PLift (RootS F_r310 F_r310 I_r310 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w309 : PLift ((goW PATS 3 F_r310 (pp F_r310) (ps F_r310) 33 0 I_r310 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n309 (hP : PatsOK PATS) : Ext F_r310 33 0 3 :=
  (runS hP V_r310.down c_w309.down (by decide) (by decide))

private noncomputable def F_r311 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r311 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r311)
private noncomputable def V_r311 : PLift (RootS F_r311 F_r311 I_r311 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w310 : PLift ((goW PATS 3 F_r311 (pp F_r311) (ps F_r311) 33 0 I_r311 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n310 (hP : PatsOK PATS) : Ext F_r311 33 0 3 :=
  (runS hP V_r311.down c_w310.down (by decide) (by decide))

private noncomputable def F_r312 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r312 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r312)
private noncomputable def V_r312 : PLift (RootS F_r312 F_r312 I_r312 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w311 : PLift ((goW PATS 3 F_r312 (pp F_r312) (ps F_r312) 33 0 I_r312 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n311 (hP : PatsOK PATS) : Ext F_r312 33 0 3 :=
  (runS hP V_r312.down c_w311.down (by decide) (by decide))

private noncomputable def F_r313 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r313 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r313)
private noncomputable def V_r313 : PLift (RootS F_r313 F_r313 I_r313 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w312 : PLift ((goW PATS 3 F_r313 (pp F_r313) (ps F_r313) 33 0 I_r313 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n312 (hP : PatsOK PATS) : Ext F_r313 33 0 3 :=
  (runS hP V_r313.down c_w312.down (by decide) (by decide))

private noncomputable def F_r314 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 6)]
private noncomputable def I_r314 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r314)
private noncomputable def V_r314 : PLift (RootS F_r314 F_r314 I_r314 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w313 : PLift ((goW PATS 3 F_r314 (pp F_r314) (ps F_r314) 33 0 I_r314 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n313 (hP : PatsOK PATS) : Ext F_r314 33 0 3 :=
  (runS hP V_r314.down c_w313.down (by decide) (by decide))

private noncomputable def c_w314 : PLift ((goW PATS 4 F_r308 (pp F_r308) (ps F_r308) 33 0 I_r308 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n314 (hP : PatsOK PATS) : Ext F_r308 31 0 4 :=
  (ext_split (ext_peel (fs := F_r308) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r308) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n308 hP, n309 hP, n310 hP, n311 hP, n312 hP, n313 hP]) (by decide)) (runS hP V_r308.down c_w314.down (by decide) (by decide)))

private noncomputable def F_r315 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2)]
private noncomputable def I_r315 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r315)
private noncomputable def V_r315 : PLift (RootS F_r315 F_r315 I_r315 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r316 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 1)]
private noncomputable def I_r316 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r316)
private noncomputable def V_r316 : PLift (RootS F_r316 F_r316 I_r316 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w315 : PLift ((goW PATS 3 F_r316 (pp F_r316) (ps F_r316) 33 0 I_r316 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n315 (hP : PatsOK PATS) : Ext F_r316 33 0 3 :=
  (runS hP V_r316.down c_w315.down (by decide) (by decide))

private noncomputable def F_r317 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 2)]
private noncomputable def I_r317 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r317)
private noncomputable def V_r317 : PLift (RootS F_r317 F_r317 I_r317 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w316 : PLift ((goW PATS 3 F_r317 (pp F_r317) (ps F_r317) 33 0 I_r317 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n316 (hP : PatsOK PATS) : Ext F_r317 33 0 3 :=
  (runS hP V_r317.down c_w316.down (by decide) (by decide))

private noncomputable def F_r318 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 3)]
private noncomputable def I_r318 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r318)
private noncomputable def V_r318 : PLift (RootS F_r318 F_r318 I_r318 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w317 : PLift ((goW PATS 3 F_r318 (pp F_r318) (ps F_r318) 33 0 I_r318 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n317 (hP : PatsOK PATS) : Ext F_r318 33 0 3 :=
  (runS hP V_r318.down c_w317.down (by decide) (by decide))

private noncomputable def F_r319 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 4)]
private noncomputable def I_r319 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r319)
private noncomputable def V_r319 : PLift (RootS F_r319 F_r319 I_r319 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w318 : PLift ((goW PATS 3 F_r319 (pp F_r319) (ps F_r319) 33 0 I_r319 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n318 (hP : PatsOK PATS) : Ext F_r319 33 0 3 :=
  (runS hP V_r319.down c_w318.down (by decide) (by decide))

private noncomputable def F_r320 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 5)]
private noncomputable def I_r320 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r320)
private noncomputable def V_r320 : PLift (RootS F_r320 F_r320 I_r320 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w319 : PLift ((goW PATS 3 F_r320 (pp F_r320) (ps F_r320) 33 0 I_r320 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n319 (hP : PatsOK PATS) : Ext F_r320 33 0 3 :=
  (runS hP V_r320.down c_w319.down (by decide) (by decide))

private noncomputable def c_w320 : PLift ((goW PATS 4 F_r315 (pp F_r315) (ps F_r315) 33 0 I_r315 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n320 (hP : PatsOK PATS) : Ext F_r315 31 0 4 :=
  (ext_split (ext_peel (fs := F_r315) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r315) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n315 hP, n316 hP, n317 hP, n318 hP, n319 hP]) (by decide)) (runS hP V_r315.down c_w320.down (by decide) (by decide)))

private noncomputable def F_r321 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 3)]
private noncomputable def I_r321 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r321)
private noncomputable def V_r321 : PLift (RootS F_r321 F_r321 I_r321 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w321 : PLift ((goW PATS 4 F_r321 (pp F_r321) (ps F_r321) 31 0 I_r321 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n321 (hP : PatsOK PATS) : Ext F_r321 31 0 4 :=
  (runS hP V_r321.down c_w321.down (by decide) (by decide))

private noncomputable def F_r322 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 4)]
private noncomputable def I_r322 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r322)
private noncomputable def V_r322 : PLift (RootS F_r322 F_r322 I_r322 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w322 : PLift ((goW PATS 4 F_r322 (pp F_r322) (ps F_r322) 31 0 I_r322 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n322 (hP : PatsOK PATS) : Ext F_r322 31 0 4 :=
  (runS hP V_r322.down c_w322.down (by decide) (by decide))

private noncomputable def F_r323 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 5)]
private noncomputable def I_r323 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r323)
private noncomputable def V_r323 : PLift (RootS F_r323 F_r323 I_r323 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w323 : PLift ((goW PATS 4 F_r323 (pp F_r323) (ps F_r323) 31 0 I_r323 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n323 (hP : PatsOK PATS) : Ext F_r323 31 0 4 :=
  (runS hP V_r323.down c_w323.down (by decide) (by decide))

private noncomputable def F_r324 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 6)]
private noncomputable def I_r324 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r324)
private noncomputable def V_r324 : PLift (RootS F_r324 F_r324 I_r324 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w324 : PLift ((goW PATS 4 F_r324 (pp F_r324) (ps F_r324) 31 0 I_r324 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n324 (hP : PatsOK PATS) : Ext F_r324 31 0 4 :=
  (runS hP V_r324.down c_w324.down (by decide) (by decide))

private noncomputable def F_r325 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1)]
private noncomputable def I_r325 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r325)
private noncomputable def V_r325 : PLift (RootS F_r325 F_r325 I_r325 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r326 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 1)]
private noncomputable def I_r326 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r326)
private noncomputable def V_r326 : PLift (RootS F_r326 F_r326 I_r326 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w325 : PLift ((goW PATS 3 F_r326 (pp F_r326) (ps F_r326) 33 0 I_r326 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n325 (hP : PatsOK PATS) : Ext F_r326 33 0 3 :=
  (runS hP V_r326.down c_w325.down (by decide) (by decide))

private noncomputable def F_r327 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 2)]
private noncomputable def I_r327 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r327)
private noncomputable def V_r327 : PLift (RootS F_r327 F_r327 I_r327 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w326 : PLift ((goW PATS 3 F_r327 (pp F_r327) (ps F_r327) 33 0 I_r327 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n326 (hP : PatsOK PATS) : Ext F_r327 33 0 3 :=
  (runS hP V_r327.down c_w326.down (by decide) (by decide))

private noncomputable def F_r328 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 3)]
private noncomputable def I_r328 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r328)
private noncomputable def V_r328 : PLift (RootS F_r328 F_r328 I_r328 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w327 : PLift ((goW PATS 3 F_r328 (pp F_r328) (ps F_r328) 33 0 I_r328 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n327 (hP : PatsOK PATS) : Ext F_r328 33 0 3 :=
  (runS hP V_r328.down c_w327.down (by decide) (by decide))

private noncomputable def F_r329 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 4)]
private noncomputable def I_r329 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r329)
private noncomputable def V_r329 : PLift (RootS F_r329 F_r329 I_r329 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w328 : PLift ((goW PATS 3 F_r329 (pp F_r329) (ps F_r329) 33 0 I_r329 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n328 (hP : PatsOK PATS) : Ext F_r329 33 0 3 :=
  (runS hP V_r329.down c_w328.down (by decide) (by decide))

private noncomputable def F_r330 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 5)]
private noncomputable def I_r330 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r330)
private noncomputable def V_r330 : PLift (RootS F_r330 F_r330 I_r330 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w329 : PLift ((goW PATS 3 F_r330 (pp F_r330) (ps F_r330) 33 0 I_r330 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n329 (hP : PatsOK PATS) : Ext F_r330 33 0 3 :=
  (runS hP V_r330.down c_w329.down (by decide) (by decide))

private noncomputable def c_w330 : PLift ((goW PATS 4 F_r325 (pp F_r325) (ps F_r325) 33 0 I_r325 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n330 (hP : PatsOK PATS) : Ext F_r325 31 0 4 :=
  (ext_split (ext_peel (fs := F_r325) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r325) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n325 hP, n326 hP, n327 hP, n328 hP, n329 hP]) (by decide)) (runS hP V_r325.down c_w330.down (by decide) (by decide)))

private noncomputable def F_r331 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 2)]
private noncomputable def I_r331 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r331)
private noncomputable def V_r331 : PLift (RootS F_r331 F_r331 I_r331 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w331 : PLift ((goW PATS 4 F_r331 (pp F_r331) (ps F_r331) 31 0 I_r331 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n331 (hP : PatsOK PATS) : Ext F_r331 31 0 4 :=
  (runS hP V_r331.down c_w331.down (by decide) (by decide))

private noncomputable def F_r332 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 3)]
private noncomputable def I_r332 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r332)
private noncomputable def V_r332 : PLift (RootS F_r332 F_r332 I_r332 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w332 : PLift ((goW PATS 4 F_r332 (pp F_r332) (ps F_r332) 31 0 I_r332 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n332 (hP : PatsOK PATS) : Ext F_r332 31 0 4 :=
  (runS hP V_r332.down c_w332.down (by decide) (by decide))

private noncomputable def F_r333 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 4)]
private noncomputable def I_r333 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r333)
private noncomputable def V_r333 : PLift (RootS F_r333 F_r333 I_r333 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w333 : PLift ((goW PATS 4 F_r333 (pp F_r333) (ps F_r333) 31 0 I_r333 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n333 (hP : PatsOK PATS) : Ext F_r333 31 0 4 :=
  (runS hP V_r333.down c_w333.down (by decide) (by decide))

private noncomputable def F_r334 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 5)]
private noncomputable def I_r334 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r334)
private noncomputable def V_r334 : PLift (RootS F_r334 F_r334 I_r334 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w334 : PLift ((goW PATS 4 F_r334 (pp F_r334) (ps F_r334) 31 0 I_r334 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n334 (hP : PatsOK PATS) : Ext F_r334 31 0 4 :=
  (runS hP V_r334.down c_w334.down (by decide) (by decide))

private noncomputable def F_r335 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 1)]
private noncomputable def I_r335 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r335)
private noncomputable def V_r335 : PLift (RootS F_r335 F_r335 I_r335 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w335 : PLift ((goW PATS 4 F_r335 (pp F_r335) (ps F_r335) 31 0 I_r335 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n335 (hP : PatsOK PATS) : Ext F_r335 31 0 4 :=
  (runS hP V_r335.down c_w335.down (by decide) (by decide))

private noncomputable def F_r336 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 2)]
private noncomputable def I_r336 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r336)
private noncomputable def V_r336 : PLift (RootS F_r336 F_r336 I_r336 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w336 : PLift ((goW PATS 4 F_r336 (pp F_r336) (ps F_r336) 31 0 I_r336 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n336 (hP : PatsOK PATS) : Ext F_r336 31 0 4 :=
  (runS hP V_r336.down c_w336.down (by decide) (by decide))

private noncomputable def F_r337 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 3)]
private noncomputable def I_r337 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r337)
private noncomputable def V_r337 : PLift (RootS F_r337 F_r337 I_r337 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w337 : PLift ((goW PATS 4 F_r337 (pp F_r337) (ps F_r337) 31 0 I_r337 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n337 (hP : PatsOK PATS) : Ext F_r337 31 0 4 :=
  (runS hP V_r337.down c_w337.down (by decide) (by decide))

private noncomputable def F_r338 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 4)]
private noncomputable def I_r338 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r338)
private noncomputable def V_r338 : PLift (RootS F_r338 F_r338 I_r338 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w338 : PLift ((goW PATS 4 F_r338 (pp F_r338) (ps F_r338) 31 0 I_r338 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n338 (hP : PatsOK PATS) : Ext F_r338 31 0 4 :=
  (runS hP V_r338.down c_w338.down (by decide) (by decide))

private noncomputable def F_r339 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1)]
private noncomputable def I_r339 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r339)
private noncomputable def V_r339 : PLift (RootS F_r339 F_r339 I_r339 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w339 : PLift ((goW PATS 4 F_r339 (pp F_r339) (ps F_r339) 31 0 I_r339 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n339 (hP : PatsOK PATS) : Ext F_r339 31 0 4 :=
  (runS hP V_r339.down c_w339.down (by decide) (by decide))

private noncomputable def F_r340 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2)]
private noncomputable def I_r340 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r340)
private noncomputable def V_r340 : PLift (RootS F_r340 F_r340 I_r340 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w340 : PLift ((goW PATS 4 F_r340 (pp F_r340) (ps F_r340) 31 0 I_r340 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n340 (hP : PatsOK PATS) : Ext F_r340 31 0 4 :=
  (runS hP V_r340.down c_w340.down (by decide) (by decide))

private noncomputable def F_r341 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 3)]
private noncomputable def I_r341 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r341)
private noncomputable def V_r341 : PLift (RootS F_r341 F_r341 I_r341 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w341 : PLift ((goW PATS 4 F_r341 (pp F_r341) (ps F_r341) 31 0 I_r341 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n341 (hP : PatsOK PATS) : Ext F_r341 31 0 4 :=
  (runS hP V_r341.down c_w341.down (by decide) (by decide))

private noncomputable def F_r342 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 5), (23, 1)]
private noncomputable def I_r342 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r342)
private noncomputable def V_r342 : PLift (RootS F_r342 F_r342 I_r342 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w342 : PLift ((goW PATS 4 F_r342 (pp F_r342) (ps F_r342) 31 0 I_r342 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n342 (hP : PatsOK PATS) : Ext F_r342 31 0 4 :=
  (runS hP V_r342.down c_w342.down (by decide) (by decide))

private noncomputable def F_r343 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 5), (23, 2)]
private noncomputable def I_r343 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r343)
private noncomputable def V_r343 : PLift (RootS F_r343 F_r343 I_r343 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w343 : PLift ((goW PATS 4 F_r343 (pp F_r343) (ps F_r343) 31 0 I_r343 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n343 (hP : PatsOK PATS) : Ext F_r343 31 0 4 :=
  (runS hP V_r343.down c_w343.down (by decide) (by decide))

private noncomputable def F_r344 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 5), (23, 3)]
private noncomputable def I_r344 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r344)
private noncomputable def V_r344 : PLift (RootS F_r344 F_r344 I_r344 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w344 : PLift ((goW PATS 4 F_r344 (pp F_r344) (ps F_r344) 31 0 I_r344 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n344 (hP : PatsOK PATS) : Ext F_r344 31 0 4 :=
  (runS hP V_r344.down c_w344.down (by decide) (by decide))

private noncomputable def F_r345 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 6), (23, 1)]
private noncomputable def I_r345 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r345)
private noncomputable def V_r345 : PLift (RootS F_r345 F_r345 I_r345 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w345 : PLift ((goW PATS 4 F_r345 (pp F_r345) (ps F_r345) 31 0 I_r345 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n345 (hP : PatsOK PATS) : Ext F_r345 31 0 4 :=
  (runS hP V_r345.down c_w345.down (by decide) (by decide))

private noncomputable def F_r346 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 6), (23, 2)]
private noncomputable def I_r346 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r346)
private noncomputable def V_r346 : PLift (RootS F_r346 F_r346 I_r346 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w346 : PLift ((goW PATS 4 F_r346 (pp F_r346) (ps F_r346) 31 0 I_r346 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n346 (hP : PatsOK PATS) : Ext F_r346 31 0 4 :=
  (runS hP V_r346.down c_w346.down (by decide) (by decide))

private noncomputable def F_r347 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 7), (23, 1)]
private noncomputable def I_r347 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r347)
private noncomputable def V_r347 : PLift (RootS F_r347 F_r347 I_r347 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w347 : PLift ((goW PATS 4 F_r347 (pp F_r347) (ps F_r347) 31 0 I_r347 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n347 (hP : PatsOK PATS) : Ext F_r347 31 0 4 :=
  (runS hP V_r347.down c_w347.down (by decide) (by decide))

private noncomputable def F_r348 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1)]
private noncomputable def I_r348 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r348)
private noncomputable def V_r348 : PLift (RootS F_r348 F_r348 I_r348 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r349 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r349 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r349)
private noncomputable def V_r349 : PLift (RootS F_r349 F_r349 I_r349 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w348 : PLift ((goW PATS 3 F_r349 (pp F_r349) (ps F_r349) 33 0 I_r349 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n348 (hP : PatsOK PATS) : Ext F_r349 33 0 3 :=
  (runS hP V_r349.down c_w348.down (by decide) (by decide))

private noncomputable def F_r350 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r350 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r350)
private noncomputable def V_r350 : PLift (RootS F_r350 F_r350 I_r350 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w349 : PLift ((goW PATS 3 F_r350 (pp F_r350) (ps F_r350) 33 0 I_r350 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n349 (hP : PatsOK PATS) : Ext F_r350 33 0 3 :=
  (runS hP V_r350.down c_w349.down (by decide) (by decide))

private noncomputable def F_r351 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r351 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r351)
private noncomputable def V_r351 : PLift (RootS F_r351 F_r351 I_r351 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w350 : PLift ((goW PATS 3 F_r351 (pp F_r351) (ps F_r351) 33 0 I_r351 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n350 (hP : PatsOK PATS) : Ext F_r351 33 0 3 :=
  (runS hP V_r351.down c_w350.down (by decide) (by decide))

private noncomputable def F_r352 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r352 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r352)
private noncomputable def V_r352 : PLift (RootS F_r352 F_r352 I_r352 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w351 : PLift ((goW PATS 3 F_r352 (pp F_r352) (ps F_r352) 33 0 I_r352 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n351 (hP : PatsOK PATS) : Ext F_r352 33 0 3 :=
  (runS hP V_r352.down c_w351.down (by decide) (by decide))

private noncomputable def F_r353 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r353 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r353)
private noncomputable def V_r353 : PLift (RootS F_r353 F_r353 I_r353 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w352 : PLift ((goW PATS 3 F_r353 (pp F_r353) (ps F_r353) 33 0 I_r353 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n352 (hP : PatsOK PATS) : Ext F_r353 33 0 3 :=
  (runS hP V_r353.down c_w352.down (by decide) (by decide))

private noncomputable def c_w353 : PLift ((goW PATS 4 F_r348 (pp F_r348) (ps F_r348) 33 0 I_r348 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n353 (hP : PatsOK PATS) : Ext F_r348 31 0 4 :=
  (ext_split (ext_peel (fs := F_r348) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r348) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n348 hP, n349 hP, n350 hP, n351 hP, n352 hP]) (by decide)) (runS hP V_r348.down c_w353.down (by decide) (by decide)))

private noncomputable def F_r354 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2)]
private noncomputable def I_r354 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r354)
private noncomputable def V_r354 : PLift (RootS F_r354 F_r354 I_r354 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r355 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 1)]
private noncomputable def I_r355 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r355)
private noncomputable def V_r355 : PLift (RootS F_r355 F_r355 I_r355 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w354 : PLift ((goW PATS 3 F_r355 (pp F_r355) (ps F_r355) 33 0 I_r355 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n354 (hP : PatsOK PATS) : Ext F_r355 33 0 3 :=
  (runS hP V_r355.down c_w354.down (by decide) (by decide))

private noncomputable def F_r356 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 2)]
private noncomputable def I_r356 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r356)
private noncomputable def V_r356 : PLift (RootS F_r356 F_r356 I_r356 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w355 : PLift ((goW PATS 3 F_r356 (pp F_r356) (ps F_r356) 33 0 I_r356 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n355 (hP : PatsOK PATS) : Ext F_r356 33 0 3 :=
  (runS hP V_r356.down c_w355.down (by decide) (by decide))

private noncomputable def F_r357 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 3)]
private noncomputable def I_r357 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r357)
private noncomputable def V_r357 : PLift (RootS F_r357 F_r357 I_r357 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w356 : PLift ((goW PATS 3 F_r357 (pp F_r357) (ps F_r357) 33 0 I_r357 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n356 (hP : PatsOK PATS) : Ext F_r357 33 0 3 :=
  (runS hP V_r357.down c_w356.down (by decide) (by decide))

private noncomputable def F_r358 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 4)]
private noncomputable def I_r358 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r358)
private noncomputable def V_r358 : PLift (RootS F_r358 F_r358 I_r358 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w357 : PLift ((goW PATS 3 F_r358 (pp F_r358) (ps F_r358) 33 0 I_r358 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n357 (hP : PatsOK PATS) : Ext F_r358 33 0 3 :=
  (runS hP V_r358.down c_w357.down (by decide) (by decide))

private noncomputable def c_w358 : PLift ((goW PATS 4 F_r354 (pp F_r354) (ps F_r354) 33 0 I_r354 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n358 (hP : PatsOK PATS) : Ext F_r354 31 0 4 :=
  (ext_split (ext_peel (fs := F_r354) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r354) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n354 hP, n355 hP, n356 hP, n357 hP]) (by decide)) (runS hP V_r354.down c_w358.down (by decide) (by decide)))

private noncomputable def F_r359 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 3)]
private noncomputable def I_r359 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r359)
private noncomputable def V_r359 : PLift (RootS F_r359 F_r359 I_r359 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w359 : PLift ((goW PATS 4 F_r359 (pp F_r359) (ps F_r359) 31 0 I_r359 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n359 (hP : PatsOK PATS) : Ext F_r359 31 0 4 :=
  (runS hP V_r359.down c_w359.down (by decide) (by decide))

private noncomputable def F_r360 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 4)]
private noncomputable def I_r360 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r360)
private noncomputable def V_r360 : PLift (RootS F_r360 F_r360 I_r360 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w360 : PLift ((goW PATS 4 F_r360 (pp F_r360) (ps F_r360) 31 0 I_r360 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n360 (hP : PatsOK PATS) : Ext F_r360 31 0 4 :=
  (runS hP V_r360.down c_w360.down (by decide) (by decide))

private noncomputable def F_r361 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 5)]
private noncomputable def I_r361 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r361)
private noncomputable def V_r361 : PLift (RootS F_r361 F_r361 I_r361 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w361 : PLift ((goW PATS 4 F_r361 (pp F_r361) (ps F_r361) 31 0 I_r361 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n361 (hP : PatsOK PATS) : Ext F_r361 31 0 4 :=
  (runS hP V_r361.down c_w361.down (by decide) (by decide))

private noncomputable def F_r362 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 6)]
private noncomputable def I_r362 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r362)
private noncomputable def V_r362 : PLift (RootS F_r362 F_r362 I_r362 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w362 : PLift ((goW PATS 4 F_r362 (pp F_r362) (ps F_r362) 31 0 I_r362 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n362 (hP : PatsOK PATS) : Ext F_r362 31 0 4 :=
  (runS hP V_r362.down c_w362.down (by decide) (by decide))

private noncomputable def F_r363 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1)]
private noncomputable def I_r363 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r363)
private noncomputable def V_r363 : PLift (RootS F_r363 F_r363 I_r363 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r364 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 1)]
private noncomputable def I_r364 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r364)
private noncomputable def V_r364 : PLift (RootS F_r364 F_r364 I_r364 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w363 : PLift ((goW PATS 3 F_r364 (pp F_r364) (ps F_r364) 33 0 I_r364 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n363 (hP : PatsOK PATS) : Ext F_r364 33 0 3 :=
  (runS hP V_r364.down c_w363.down (by decide) (by decide))

private noncomputable def F_r365 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 2)]
private noncomputable def I_r365 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r365)
private noncomputable def V_r365 : PLift (RootS F_r365 F_r365 I_r365 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w364 : PLift ((goW PATS 3 F_r365 (pp F_r365) (ps F_r365) 33 0 I_r365 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n364 (hP : PatsOK PATS) : Ext F_r365 33 0 3 :=
  (runS hP V_r365.down c_w364.down (by decide) (by decide))

private noncomputable def F_r366 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 3)]
private noncomputable def I_r366 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r366)
private noncomputable def V_r366 : PLift (RootS F_r366 F_r366 I_r366 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w365 : PLift ((goW PATS 3 F_r366 (pp F_r366) (ps F_r366) 33 0 I_r366 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n365 (hP : PatsOK PATS) : Ext F_r366 33 0 3 :=
  (runS hP V_r366.down c_w365.down (by decide) (by decide))

private noncomputable def F_r367 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 4)]
private noncomputable def I_r367 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r367)
private noncomputable def V_r367 : PLift (RootS F_r367 F_r367 I_r367 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w366 : PLift ((goW PATS 3 F_r367 (pp F_r367) (ps F_r367) 33 0 I_r367 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n366 (hP : PatsOK PATS) : Ext F_r367 33 0 3 :=
  (runS hP V_r367.down c_w366.down (by decide) (by decide))

private noncomputable def c_w367 : PLift ((goW PATS 4 F_r363 (pp F_r363) (ps F_r363) 33 0 I_r363 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n367 (hP : PatsOK PATS) : Ext F_r363 31 0 4 :=
  (ext_split (ext_peel (fs := F_r363) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r363) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n363 hP, n364 hP, n365 hP, n366 hP]) (by decide)) (runS hP V_r363.down c_w367.down (by decide) (by decide)))

private noncomputable def F_r368 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2)]
private noncomputable def I_r368 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r368)
private noncomputable def V_r368 : PLift (RootS F_r368 F_r368 I_r368 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w368 : PLift ((goW PATS 4 F_r368 (pp F_r368) (ps F_r368) 31 0 I_r368 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n368 (hP : PatsOK PATS) : Ext F_r368 31 0 4 :=
  (runS hP V_r368.down c_w368.down (by decide) (by decide))

private noncomputable def F_r369 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 3)]
private noncomputable def I_r369 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r369)
private noncomputable def V_r369 : PLift (RootS F_r369 F_r369 I_r369 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w369 : PLift ((goW PATS 4 F_r369 (pp F_r369) (ps F_r369) 31 0 I_r369 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n369 (hP : PatsOK PATS) : Ext F_r369 31 0 4 :=
  (runS hP V_r369.down c_w369.down (by decide) (by decide))

private noncomputable def F_r370 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 4)]
private noncomputable def I_r370 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r370)
private noncomputable def V_r370 : PLift (RootS F_r370 F_r370 I_r370 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w370 : PLift ((goW PATS 4 F_r370 (pp F_r370) (ps F_r370) 31 0 I_r370 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n370 (hP : PatsOK PATS) : Ext F_r370 31 0 4 :=
  (runS hP V_r370.down c_w370.down (by decide) (by decide))

private noncomputable def F_r371 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 5)]
private noncomputable def I_r371 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r371)
private noncomputable def V_r371 : PLift (RootS F_r371 F_r371 I_r371 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w371 : PLift ((goW PATS 4 F_r371 (pp F_r371) (ps F_r371) 31 0 I_r371 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n371 (hP : PatsOK PATS) : Ext F_r371 31 0 4 :=
  (runS hP V_r371.down c_w371.down (by decide) (by decide))

private noncomputable def F_r372 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 1)]
private noncomputable def I_r372 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r372)
private noncomputable def V_r372 : PLift (RootS F_r372 F_r372 I_r372 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w372 : PLift ((goW PATS 4 F_r372 (pp F_r372) (ps F_r372) 31 0 I_r372 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n372 (hP : PatsOK PATS) : Ext F_r372 31 0 4 :=
  (runS hP V_r372.down c_w372.down (by decide) (by decide))

private noncomputable def F_r373 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 2)]
private noncomputable def I_r373 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r373)
private noncomputable def V_r373 : PLift (RootS F_r373 F_r373 I_r373 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w373 : PLift ((goW PATS 4 F_r373 (pp F_r373) (ps F_r373) 31 0 I_r373 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n373 (hP : PatsOK PATS) : Ext F_r373 31 0 4 :=
  (runS hP V_r373.down c_w373.down (by decide) (by decide))

private noncomputable def F_r374 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 3)]
private noncomputable def I_r374 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r374)
private noncomputable def V_r374 : PLift (RootS F_r374 F_r374 I_r374 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w374 : PLift ((goW PATS 4 F_r374 (pp F_r374) (ps F_r374) 31 0 I_r374 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n374 (hP : PatsOK PATS) : Ext F_r374 31 0 4 :=
  (runS hP V_r374.down c_w374.down (by decide) (by decide))

private noncomputable def F_r375 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 4)]
private noncomputable def I_r375 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r375)
private noncomputable def V_r375 : PLift (RootS F_r375 F_r375 I_r375 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w375 : PLift ((goW PATS 4 F_r375 (pp F_r375) (ps F_r375) 31 0 I_r375 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n375 (hP : PatsOK PATS) : Ext F_r375 31 0 4 :=
  (runS hP V_r375.down c_w375.down (by decide) (by decide))

private noncomputable def F_r376 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 1)]
private noncomputable def I_r376 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r376)
private noncomputable def V_r376 : PLift (RootS F_r376 F_r376 I_r376 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w376 : PLift ((goW PATS 4 F_r376 (pp F_r376) (ps F_r376) 31 0 I_r376 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n376 (hP : PatsOK PATS) : Ext F_r376 31 0 4 :=
  (runS hP V_r376.down c_w376.down (by decide) (by decide))

private noncomputable def F_r377 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 2)]
private noncomputable def I_r377 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r377)
private noncomputable def V_r377 : PLift (RootS F_r377 F_r377 I_r377 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w377 : PLift ((goW PATS 4 F_r377 (pp F_r377) (ps F_r377) 31 0 I_r377 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n377 (hP : PatsOK PATS) : Ext F_r377 31 0 4 :=
  (runS hP V_r377.down c_w377.down (by decide) (by decide))

private noncomputable def F_r378 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 3)]
private noncomputable def I_r378 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r378)
private noncomputable def V_r378 : PLift (RootS F_r378 F_r378 I_r378 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w378 : PLift ((goW PATS 4 F_r378 (pp F_r378) (ps F_r378) 31 0 I_r378 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n378 (hP : PatsOK PATS) : Ext F_r378 31 0 4 :=
  (runS hP V_r378.down c_w378.down (by decide) (by decide))

private noncomputable def F_r379 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 5), (23, 1)]
private noncomputable def I_r379 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r379)
private noncomputable def V_r379 : PLift (RootS F_r379 F_r379 I_r379 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w379 : PLift ((goW PATS 4 F_r379 (pp F_r379) (ps F_r379) 31 0 I_r379 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n379 (hP : PatsOK PATS) : Ext F_r379 31 0 4 :=
  (runS hP V_r379.down c_w379.down (by decide) (by decide))

private noncomputable def F_r380 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 5), (23, 2)]
private noncomputable def I_r380 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r380)
private noncomputable def V_r380 : PLift (RootS F_r380 F_r380 I_r380 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w380 : PLift ((goW PATS 4 F_r380 (pp F_r380) (ps F_r380) 31 0 I_r380 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n380 (hP : PatsOK PATS) : Ext F_r380 31 0 4 :=
  (runS hP V_r380.down c_w380.down (by decide) (by decide))

private noncomputable def F_r381 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 6), (23, 1)]
private noncomputable def I_r381 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r381)
private noncomputable def V_r381 : PLift (RootS F_r381 F_r381 I_r381 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w381 : PLift ((goW PATS 4 F_r381 (pp F_r381) (ps F_r381) 31 0 I_r381 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n381 (hP : PatsOK PATS) : Ext F_r381 31 0 4 :=
  (runS hP V_r381.down c_w381.down (by decide) (by decide))

private noncomputable def F_r382 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1)]
private noncomputable def I_r382 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r382)
private noncomputable def V_r382 : PLift (RootS F_r382 F_r382 I_r382 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r383 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r383 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r383)
private noncomputable def V_r383 : PLift (RootS F_r383 F_r383 I_r383 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w382 : PLift ((goW PATS 3 F_r383 (pp F_r383) (ps F_r383) 33 0 I_r383 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n382 (hP : PatsOK PATS) : Ext F_r383 33 0 3 :=
  (runS hP V_r383.down c_w382.down (by decide) (by decide))

private noncomputable def F_r384 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r384 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r384)
private noncomputable def V_r384 : PLift (RootS F_r384 F_r384 I_r384 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w383 : PLift ((goW PATS 3 F_r384 (pp F_r384) (ps F_r384) 33 0 I_r384 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n383 (hP : PatsOK PATS) : Ext F_r384 33 0 3 :=
  (runS hP V_r384.down c_w383.down (by decide) (by decide))

private noncomputable def F_r385 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r385 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r385)
private noncomputable def V_r385 : PLift (RootS F_r385 F_r385 I_r385 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w384 : PLift ((goW PATS 3 F_r385 (pp F_r385) (ps F_r385) 33 0 I_r385 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n384 (hP : PatsOK PATS) : Ext F_r385 33 0 3 :=
  (runS hP V_r385.down c_w384.down (by decide) (by decide))

private noncomputable def F_r386 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r386 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r386)
private noncomputable def V_r386 : PLift (RootS F_r386 F_r386 I_r386 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w385 : PLift ((goW PATS 3 F_r386 (pp F_r386) (ps F_r386) 33 0 I_r386 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n385 (hP : PatsOK PATS) : Ext F_r386 33 0 3 :=
  (runS hP V_r386.down c_w385.down (by decide) (by decide))

private noncomputable def F_r387 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 5)]
private noncomputable def I_r387 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r387)
private noncomputable def V_r387 : PLift (RootS F_r387 F_r387 I_r387 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w386 : PLift ((goW PATS 3 F_r387 (pp F_r387) (ps F_r387) 33 0 I_r387 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n386 (hP : PatsOK PATS) : Ext F_r387 33 0 3 :=
  (runS hP V_r387.down c_w386.down (by decide) (by decide))

private noncomputable def c_w387 : PLift ((goW PATS 4 F_r382 (pp F_r382) (ps F_r382) 33 0 I_r382 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n387 (hP : PatsOK PATS) : Ext F_r382 31 0 4 :=
  (ext_split (ext_peel (fs := F_r382) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r382) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n382 hP, n383 hP, n384 hP, n385 hP, n386 hP]) (by decide)) (runS hP V_r382.down c_w387.down (by decide) (by decide)))

private noncomputable def F_r388 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2)]
private noncomputable def I_r388 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r388)
private noncomputable def V_r388 : PLift (RootS F_r388 F_r388 I_r388 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w388 : PLift ((goW PATS 4 F_r388 (pp F_r388) (ps F_r388) 31 0 I_r388 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n388 (hP : PatsOK PATS) : Ext F_r388 31 0 4 :=
  (runS hP V_r388.down c_w388.down (by decide) (by decide))

private noncomputable def F_r389 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 3)]
private noncomputable def I_r389 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r389)
private noncomputable def V_r389 : PLift (RootS F_r389 F_r389 I_r389 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w389 : PLift ((goW PATS 4 F_r389 (pp F_r389) (ps F_r389) 31 0 I_r389 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n389 (hP : PatsOK PATS) : Ext F_r389 31 0 4 :=
  (runS hP V_r389.down c_w389.down (by decide) (by decide))

private noncomputable def F_r390 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 4)]
private noncomputable def I_r390 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r390)
private noncomputable def V_r390 : PLift (RootS F_r390 F_r390 I_r390 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w390 : PLift ((goW PATS 4 F_r390 (pp F_r390) (ps F_r390) 31 0 I_r390 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n390 (hP : PatsOK PATS) : Ext F_r390 31 0 4 :=
  (runS hP V_r390.down c_w390.down (by decide) (by decide))

private noncomputable def F_r391 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 5)]
private noncomputable def I_r391 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r391)
private noncomputable def V_r391 : PLift (RootS F_r391 F_r391 I_r391 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w391 : PLift ((goW PATS 4 F_r391 (pp F_r391) (ps F_r391) 31 0 I_r391 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n391 (hP : PatsOK PATS) : Ext F_r391 31 0 4 :=
  (runS hP V_r391.down c_w391.down (by decide) (by decide))

private noncomputable def F_r392 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1)]
private noncomputable def I_r392 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r392)
private noncomputable def V_r392 : PLift (RootS F_r392 F_r392 I_r392 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w392 : PLift ((goW PATS 4 F_r392 (pp F_r392) (ps F_r392) 31 0 I_r392 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n392 (hP : PatsOK PATS) : Ext F_r392 31 0 4 :=
  (runS hP V_r392.down c_w392.down (by decide) (by decide))

private noncomputable def F_r393 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 2)]
private noncomputable def I_r393 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r393)
private noncomputable def V_r393 : PLift (RootS F_r393 F_r393 I_r393 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w393 : PLift ((goW PATS 4 F_r393 (pp F_r393) (ps F_r393) 31 0 I_r393 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n393 (hP : PatsOK PATS) : Ext F_r393 31 0 4 :=
  (runS hP V_r393.down c_w393.down (by decide) (by decide))

private noncomputable def F_r394 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 3)]
private noncomputable def I_r394 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r394)
private noncomputable def V_r394 : PLift (RootS F_r394 F_r394 I_r394 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w394 : PLift ((goW PATS 4 F_r394 (pp F_r394) (ps F_r394) 31 0 I_r394 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n394 (hP : PatsOK PATS) : Ext F_r394 31 0 4 :=
  (runS hP V_r394.down c_w394.down (by decide) (by decide))

private noncomputable def F_r395 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 4)]
private noncomputable def I_r395 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r395)
private noncomputable def V_r395 : PLift (RootS F_r395 F_r395 I_r395 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w395 : PLift ((goW PATS 4 F_r395 (pp F_r395) (ps F_r395) 31 0 I_r395 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n395 (hP : PatsOK PATS) : Ext F_r395 31 0 4 :=
  (runS hP V_r395.down c_w395.down (by decide) (by decide))

private noncomputable def F_r396 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 1)]
private noncomputable def I_r396 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r396)
private noncomputable def V_r396 : PLift (RootS F_r396 F_r396 I_r396 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w396 : PLift ((goW PATS 4 F_r396 (pp F_r396) (ps F_r396) 31 0 I_r396 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n396 (hP : PatsOK PATS) : Ext F_r396 31 0 4 :=
  (runS hP V_r396.down c_w396.down (by decide) (by decide))

private noncomputable def F_r397 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 2)]
private noncomputable def I_r397 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r397)
private noncomputable def V_r397 : PLift (RootS F_r397 F_r397 I_r397 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w397 : PLift ((goW PATS 4 F_r397 (pp F_r397) (ps F_r397) 31 0 I_r397 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n397 (hP : PatsOK PATS) : Ext F_r397 31 0 4 :=
  (runS hP V_r397.down c_w397.down (by decide) (by decide))

private noncomputable def F_r398 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 3)]
private noncomputable def I_r398 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r398)
private noncomputable def V_r398 : PLift (RootS F_r398 F_r398 I_r398 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w398 : PLift ((goW PATS 4 F_r398 (pp F_r398) (ps F_r398) 31 0 I_r398 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n398 (hP : PatsOK PATS) : Ext F_r398 31 0 4 :=
  (runS hP V_r398.down c_w398.down (by decide) (by decide))

private noncomputable def F_r399 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 4), (23, 1)]
private noncomputable def I_r399 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r399)
private noncomputable def V_r399 : PLift (RootS F_r399 F_r399 I_r399 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w399 : PLift ((goW PATS 4 F_r399 (pp F_r399) (ps F_r399) 31 0 I_r399 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n399 (hP : PatsOK PATS) : Ext F_r399 31 0 4 :=
  (runS hP V_r399.down c_w399.down (by decide) (by decide))

private noncomputable def F_r400 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 4), (23, 2)]
private noncomputable def I_r400 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r400)
private noncomputable def V_r400 : PLift (RootS F_r400 F_r400 I_r400 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w400 : PLift ((goW PATS 4 F_r400 (pp F_r400) (ps F_r400) 31 0 I_r400 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n400 (hP : PatsOK PATS) : Ext F_r400 31 0 4 :=
  (runS hP V_r400.down c_w400.down (by decide) (by decide))

private noncomputable def F_r401 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 5), (23, 1)]
private noncomputable def I_r401 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r401)
private noncomputable def V_r401 : PLift (RootS F_r401 F_r401 I_r401 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w401 : PLift ((goW PATS 4 F_r401 (pp F_r401) (ps F_r401) 31 0 I_r401 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n401 (hP : PatsOK PATS) : Ext F_r401 31 0 4 :=
  (runS hP V_r401.down c_w401.down (by decide) (by decide))

private noncomputable def F_r402 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 5), (23, 2)]
private noncomputable def I_r402 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r402)
private noncomputable def V_r402 : PLift (RootS F_r402 F_r402 I_r402 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w402 : PLift ((goW PATS 4 F_r402 (pp F_r402) (ps F_r402) 31 0 I_r402 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n402 (hP : PatsOK PATS) : Ext F_r402 31 0 4 :=
  (runS hP V_r402.down c_w402.down (by decide) (by decide))

private noncomputable def F_r403 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 6), (23, 1)]
private noncomputable def I_r403 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r403)
private noncomputable def V_r403 : PLift (RootS F_r403 F_r403 I_r403 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w403 : PLift ((goW PATS 4 F_r403 (pp F_r403) (ps F_r403) 31 0 I_r403 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n403 (hP : PatsOK PATS) : Ext F_r403 31 0 4 :=
  (runS hP V_r403.down c_w403.down (by decide) (by decide))

private noncomputable def F_r404 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1)]
private noncomputable def I_r404 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r404)
private noncomputable def V_r404 : PLift (RootS F_r404 F_r404 I_r404 = true) := ⟨by decide +kernel⟩
private noncomputable def F_r405 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 1)]
private noncomputable def I_r405 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r405)
private noncomputable def V_r405 : PLift (RootS F_r405 F_r405 I_r405 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w404 : PLift ((goW PATS 3 F_r405 (pp F_r405) (ps F_r405) 33 0 I_r405 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n404 (hP : PatsOK PATS) : Ext F_r405 33 0 3 :=
  (runS hP V_r405.down c_w404.down (by decide) (by decide))

private noncomputable def F_r406 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 2)]
private noncomputable def I_r406 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r406)
private noncomputable def V_r406 : PLift (RootS F_r406 F_r406 I_r406 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w405 : PLift ((goW PATS 3 F_r406 (pp F_r406) (ps F_r406) 33 0 I_r406 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n405 (hP : PatsOK PATS) : Ext F_r406 33 0 3 :=
  (runS hP V_r406.down c_w405.down (by decide) (by decide))

private noncomputable def F_r407 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 3)]
private noncomputable def I_r407 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r407)
private noncomputable def V_r407 : PLift (RootS F_r407 F_r407 I_r407 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w406 : PLift ((goW PATS 3 F_r407 (pp F_r407) (ps F_r407) 33 0 I_r407 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n406 (hP : PatsOK PATS) : Ext F_r407 33 0 3 :=
  (runS hP V_r407.down c_w406.down (by decide) (by decide))

private noncomputable def F_r408 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 4)]
private noncomputable def I_r408 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r408)
private noncomputable def V_r408 : PLift (RootS F_r408 F_r408 I_r408 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w407 : PLift ((goW PATS 3 F_r408 (pp F_r408) (ps F_r408) 33 0 I_r408 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n407 (hP : PatsOK PATS) : Ext F_r408 33 0 3 :=
  (runS hP V_r408.down c_w407.down (by decide) (by decide))

private noncomputable def c_w408 : PLift ((goW PATS 4 F_r404 (pp F_r404) (ps F_r404) 33 0 I_r404 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n408 (hP : PatsOK PATS) : Ext F_r404 31 0 4 :=
  (ext_split (ext_peel (fs := F_r404) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r404) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n404 hP, n405 hP, n406 hP, n407 hP]) (by decide)) (runS hP V_r404.down c_w408.down (by decide) (by decide)))

private noncomputable def F_r409 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 2)]
private noncomputable def I_r409 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r409)
private noncomputable def V_r409 : PLift (RootS F_r409 F_r409 I_r409 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w409 : PLift ((goW PATS 4 F_r409 (pp F_r409) (ps F_r409) 31 0 I_r409 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n409 (hP : PatsOK PATS) : Ext F_r409 31 0 4 :=
  (runS hP V_r409.down c_w409.down (by decide) (by decide))

private noncomputable def F_r410 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 3)]
private noncomputable def I_r410 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r410)
private noncomputable def V_r410 : PLift (RootS F_r410 F_r410 I_r410 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w410 : PLift ((goW PATS 4 F_r410 (pp F_r410) (ps F_r410) 31 0 I_r410 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n410 (hP : PatsOK PATS) : Ext F_r410 31 0 4 :=
  (runS hP V_r410.down c_w410.down (by decide) (by decide))

private noncomputable def F_r411 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 4)]
private noncomputable def I_r411 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r411)
private noncomputable def V_r411 : PLift (RootS F_r411 F_r411 I_r411 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w411 : PLift ((goW PATS 4 F_r411 (pp F_r411) (ps F_r411) 31 0 I_r411 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n411 (hP : PatsOK PATS) : Ext F_r411 31 0 4 :=
  (runS hP V_r411.down c_w411.down (by decide) (by decide))

private noncomputable def F_r412 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 5)]
private noncomputable def I_r412 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r412)
private noncomputable def V_r412 : PLift (RootS F_r412 F_r412 I_r412 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w412 : PLift ((goW PATS 4 F_r412 (pp F_r412) (ps F_r412) 31 0 I_r412 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n412 (hP : PatsOK PATS) : Ext F_r412 31 0 4 :=
  (runS hP V_r412.down c_w412.down (by decide) (by decide))

private noncomputable def F_r413 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 1)]
private noncomputable def I_r413 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r413)
private noncomputable def V_r413 : PLift (RootS F_r413 F_r413 I_r413 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w413 : PLift ((goW PATS 4 F_r413 (pp F_r413) (ps F_r413) 31 0 I_r413 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n413 (hP : PatsOK PATS) : Ext F_r413 31 0 4 :=
  (runS hP V_r413.down c_w413.down (by decide) (by decide))

private noncomputable def F_r414 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 2)]
private noncomputable def I_r414 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r414)
private noncomputable def V_r414 : PLift (RootS F_r414 F_r414 I_r414 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w414 : PLift ((goW PATS 4 F_r414 (pp F_r414) (ps F_r414) 31 0 I_r414 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n414 (hP : PatsOK PATS) : Ext F_r414 31 0 4 :=
  (runS hP V_r414.down c_w414.down (by decide) (by decide))

private noncomputable def F_r415 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 3)]
private noncomputable def I_r415 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r415)
private noncomputable def V_r415 : PLift (RootS F_r415 F_r415 I_r415 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w415 : PLift ((goW PATS 4 F_r415 (pp F_r415) (ps F_r415) 31 0 I_r415 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n415 (hP : PatsOK PATS) : Ext F_r415 31 0 4 :=
  (runS hP V_r415.down c_w415.down (by decide) (by decide))

private noncomputable def F_r416 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 4)]
private noncomputable def I_r416 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r416)
private noncomputable def V_r416 : PLift (RootS F_r416 F_r416 I_r416 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w416 : PLift ((goW PATS 4 F_r416 (pp F_r416) (ps F_r416) 31 0 I_r416 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n416 (hP : PatsOK PATS) : Ext F_r416 31 0 4 :=
  (runS hP V_r416.down c_w416.down (by decide) (by decide))

private noncomputable def F_r417 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 1)]
private noncomputable def I_r417 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r417)
private noncomputable def V_r417 : PLift (RootS F_r417 F_r417 I_r417 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w417 : PLift ((goW PATS 4 F_r417 (pp F_r417) (ps F_r417) 31 0 I_r417 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n417 (hP : PatsOK PATS) : Ext F_r417 31 0 4 :=
  (runS hP V_r417.down c_w417.down (by decide) (by decide))

private noncomputable def F_r418 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 2)]
private noncomputable def I_r418 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r418)
private noncomputable def V_r418 : PLift (RootS F_r418 F_r418 I_r418 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w418 : PLift ((goW PATS 4 F_r418 (pp F_r418) (ps F_r418) 31 0 I_r418 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n418 (hP : PatsOK PATS) : Ext F_r418 31 0 4 :=
  (runS hP V_r418.down c_w418.down (by decide) (by decide))

private noncomputable def F_r419 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 3)]
private noncomputable def I_r419 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r419)
private noncomputable def V_r419 : PLift (RootS F_r419 F_r419 I_r419 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w419 : PLift ((goW PATS 4 F_r419 (pp F_r419) (ps F_r419) 31 0 I_r419 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n419 (hP : PatsOK PATS) : Ext F_r419 31 0 4 :=
  (runS hP V_r419.down c_w419.down (by decide) (by decide))

private noncomputable def F_r420 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 1)]
private noncomputable def I_r420 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r420)
private noncomputable def V_r420 : PLift (RootS F_r420 F_r420 I_r420 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w420 : PLift ((goW PATS 4 F_r420 (pp F_r420) (ps F_r420) 31 0 I_r420 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n420 (hP : PatsOK PATS) : Ext F_r420 31 0 4 :=
  (runS hP V_r420.down c_w420.down (by decide) (by decide))

private noncomputable def F_r421 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 2)]
private noncomputable def I_r421 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r421)
private noncomputable def V_r421 : PLift (RootS F_r421 F_r421 I_r421 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w421 : PLift ((goW PATS 4 F_r421 (pp F_r421) (ps F_r421) 31 0 I_r421 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n421 (hP : PatsOK PATS) : Ext F_r421 31 0 4 :=
  (runS hP V_r421.down c_w421.down (by decide) (by decide))

private noncomputable def F_r422 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 5), (23, 1)]
private noncomputable def I_r422 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r422)
private noncomputable def V_r422 : PLift (RootS F_r422 F_r422 I_r422 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w422 : PLift ((goW PATS 4 F_r422 (pp F_r422) (ps F_r422) 31 0 I_r422 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n422 (hP : PatsOK PATS) : Ext F_r422 31 0 4 :=
  (runS hP V_r422.down c_w422.down (by decide) (by decide))

private noncomputable def F_r423 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 1)]
private noncomputable def I_r423 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r423)
private noncomputable def V_r423 : PLift (RootS F_r423 F_r423 I_r423 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w423 : PLift ((goW PATS 4 F_r423 (pp F_r423) (ps F_r423) 31 0 I_r423 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n423 (hP : PatsOK PATS) : Ext F_r423 31 0 4 :=
  (runS hP V_r423.down c_w423.down (by decide) (by decide))

private noncomputable def F_r424 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 2)]
private noncomputable def I_r424 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r424)
private noncomputable def V_r424 : PLift (RootS F_r424 F_r424 I_r424 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w424 : PLift ((goW PATS 4 F_r424 (pp F_r424) (ps F_r424) 31 0 I_r424 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n424 (hP : PatsOK PATS) : Ext F_r424 31 0 4 :=
  (runS hP V_r424.down c_w424.down (by decide) (by decide))

private noncomputable def F_r425 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 3)]
private noncomputable def I_r425 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r425)
private noncomputable def V_r425 : PLift (RootS F_r425 F_r425 I_r425 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w425 : PLift ((goW PATS 4 F_r425 (pp F_r425) (ps F_r425) 31 0 I_r425 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n425 (hP : PatsOK PATS) : Ext F_r425 31 0 4 :=
  (runS hP V_r425.down c_w425.down (by decide) (by decide))

private noncomputable def F_r426 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 4)]
private noncomputable def I_r426 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r426)
private noncomputable def V_r426 : PLift (RootS F_r426 F_r426 I_r426 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w426 : PLift ((goW PATS 4 F_r426 (pp F_r426) (ps F_r426) 31 0 I_r426 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n426 (hP : PatsOK PATS) : Ext F_r426 31 0 4 :=
  (runS hP V_r426.down c_w426.down (by decide) (by decide))

private noncomputable def F_r427 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 1)]
private noncomputable def I_r427 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r427)
private noncomputable def V_r427 : PLift (RootS F_r427 F_r427 I_r427 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w427 : PLift ((goW PATS 4 F_r427 (pp F_r427) (ps F_r427) 31 0 I_r427 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n427 (hP : PatsOK PATS) : Ext F_r427 31 0 4 :=
  (runS hP V_r427.down c_w427.down (by decide) (by decide))

private noncomputable def F_r428 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 2)]
private noncomputable def I_r428 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r428)
private noncomputable def V_r428 : PLift (RootS F_r428 F_r428 I_r428 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w428 : PLift ((goW PATS 4 F_r428 (pp F_r428) (ps F_r428) 31 0 I_r428 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n428 (hP : PatsOK PATS) : Ext F_r428 31 0 4 :=
  (runS hP V_r428.down c_w428.down (by decide) (by decide))

private noncomputable def F_r429 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 3)]
private noncomputable def I_r429 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r429)
private noncomputable def V_r429 : PLift (RootS F_r429 F_r429 I_r429 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w429 : PLift ((goW PATS 4 F_r429 (pp F_r429) (ps F_r429) 31 0 I_r429 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n429 (hP : PatsOK PATS) : Ext F_r429 31 0 4 :=
  (runS hP V_r429.down c_w429.down (by decide) (by decide))

private noncomputable def F_r430 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 3), (23, 1)]
private noncomputable def I_r430 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r430)
private noncomputable def V_r430 : PLift (RootS F_r430 F_r430 I_r430 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w430 : PLift ((goW PATS 4 F_r430 (pp F_r430) (ps F_r430) 31 0 I_r430 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n430 (hP : PatsOK PATS) : Ext F_r430 31 0 4 :=
  (runS hP V_r430.down c_w430.down (by decide) (by decide))

private noncomputable def F_r431 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 3), (23, 2)]
private noncomputable def I_r431 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r431)
private noncomputable def V_r431 : PLift (RootS F_r431 F_r431 I_r431 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w431 : PLift ((goW PATS 4 F_r431 (pp F_r431) (ps F_r431) 31 0 I_r431 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n431 (hP : PatsOK PATS) : Ext F_r431 31 0 4 :=
  (runS hP V_r431.down c_w431.down (by decide) (by decide))

private noncomputable def F_r432 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 4), (23, 1)]
private noncomputable def I_r432 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r432)
private noncomputable def V_r432 : PLift (RootS F_r432 F_r432 I_r432 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w432 : PLift ((goW PATS 4 F_r432 (pp F_r432) (ps F_r432) 31 0 I_r432 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n432 (hP : PatsOK PATS) : Ext F_r432 31 0 4 :=
  (runS hP V_r432.down c_w432.down (by decide) (by decide))

private noncomputable def F_r433 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 5), (23, 1)]
private noncomputable def I_r433 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r433)
private noncomputable def V_r433 : PLift (RootS F_r433 F_r433 I_r433 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w433 : PLift ((goW PATS 4 F_r433 (pp F_r433) (ps F_r433) 31 0 I_r433 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n433 (hP : PatsOK PATS) : Ext F_r433 31 0 4 :=
  (runS hP V_r433.down c_w433.down (by decide) (by decide))

private noncomputable def F_r434 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 1)]
private noncomputable def I_r434 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r434)
private noncomputable def V_r434 : PLift (RootS F_r434 F_r434 I_r434 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w434 : PLift ((goW PATS 4 F_r434 (pp F_r434) (ps F_r434) 31 0 I_r434 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n434 (hP : PatsOK PATS) : Ext F_r434 31 0 4 :=
  (runS hP V_r434.down c_w434.down (by decide) (by decide))

private noncomputable def F_r435 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 2)]
private noncomputable def I_r435 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r435)
private noncomputable def V_r435 : PLift (RootS F_r435 F_r435 I_r435 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w435 : PLift ((goW PATS 4 F_r435 (pp F_r435) (ps F_r435) 31 0 I_r435 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n435 (hP : PatsOK PATS) : Ext F_r435 31 0 4 :=
  (runS hP V_r435.down c_w435.down (by decide) (by decide))

private noncomputable def F_r436 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 3)]
private noncomputable def I_r436 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r436)
private noncomputable def V_r436 : PLift (RootS F_r436 F_r436 I_r436 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w436 : PLift ((goW PATS 4 F_r436 (pp F_r436) (ps F_r436) 31 0 I_r436 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n436 (hP : PatsOK PATS) : Ext F_r436 31 0 4 :=
  (runS hP V_r436.down c_w436.down (by decide) (by decide))

private noncomputable def F_r437 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 4)]
private noncomputable def I_r437 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r437)
private noncomputable def V_r437 : PLift (RootS F_r437 F_r437 I_r437 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w437 : PLift ((goW PATS 4 F_r437 (pp F_r437) (ps F_r437) 31 0 I_r437 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n437 (hP : PatsOK PATS) : Ext F_r437 31 0 4 :=
  (runS hP V_r437.down c_w437.down (by decide) (by decide))

private noncomputable def F_r438 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 1)]
private noncomputable def I_r438 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r438)
private noncomputable def V_r438 : PLift (RootS F_r438 F_r438 I_r438 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w438 : PLift ((goW PATS 4 F_r438 (pp F_r438) (ps F_r438) 31 0 I_r438 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n438 (hP : PatsOK PATS) : Ext F_r438 31 0 4 :=
  (runS hP V_r438.down c_w438.down (by decide) (by decide))

private noncomputable def F_r439 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 2)]
private noncomputable def I_r439 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r439)
private noncomputable def V_r439 : PLift (RootS F_r439 F_r439 I_r439 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w439 : PLift ((goW PATS 4 F_r439 (pp F_r439) (ps F_r439) 31 0 I_r439 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n439 (hP : PatsOK PATS) : Ext F_r439 31 0 4 :=
  (runS hP V_r439.down c_w439.down (by decide) (by decide))

private noncomputable def F_r440 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 3)]
private noncomputable def I_r440 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r440)
private noncomputable def V_r440 : PLift (RootS F_r440 F_r440 I_r440 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w440 : PLift ((goW PATS 4 F_r440 (pp F_r440) (ps F_r440) 31 0 I_r440 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n440 (hP : PatsOK PATS) : Ext F_r440 31 0 4 :=
  (runS hP V_r440.down c_w440.down (by decide) (by decide))

private noncomputable def F_r441 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 3), (23, 1)]
private noncomputable def I_r441 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r441)
private noncomputable def V_r441 : PLift (RootS F_r441 F_r441 I_r441 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w441 : PLift ((goW PATS 4 F_r441 (pp F_r441) (ps F_r441) 31 0 I_r441 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n441 (hP : PatsOK PATS) : Ext F_r441 31 0 4 :=
  (runS hP V_r441.down c_w441.down (by decide) (by decide))

private noncomputable def F_r442 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 3), (23, 2)]
private noncomputable def I_r442 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r442)
private noncomputable def V_r442 : PLift (RootS F_r442 F_r442 I_r442 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w442 : PLift ((goW PATS 4 F_r442 (pp F_r442) (ps F_r442) 31 0 I_r442 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n442 (hP : PatsOK PATS) : Ext F_r442 31 0 4 :=
  (runS hP V_r442.down c_w442.down (by decide) (by decide))

private noncomputable def F_r443 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 4), (23, 1)]
private noncomputable def I_r443 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r443)
private noncomputable def V_r443 : PLift (RootS F_r443 F_r443 I_r443 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w443 : PLift ((goW PATS 4 F_r443 (pp F_r443) (ps F_r443) 31 0 I_r443 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n443 (hP : PatsOK PATS) : Ext F_r443 31 0 4 :=
  (runS hP V_r443.down c_w443.down (by decide) (by decide))

private noncomputable def F_r444 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 1)]
private noncomputable def I_r444 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r444)
private noncomputable def V_r444 : PLift (RootS F_r444 F_r444 I_r444 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w444 : PLift ((goW PATS 4 F_r444 (pp F_r444) (ps F_r444) 31 0 I_r444 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n444 (hP : PatsOK PATS) : Ext F_r444 31 0 4 :=
  (runS hP V_r444.down c_w444.down (by decide) (by decide))

private noncomputable def F_r445 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 2)]
private noncomputable def I_r445 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r445)
private noncomputable def V_r445 : PLift (RootS F_r445 F_r445 I_r445 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w445 : PLift ((goW PATS 4 F_r445 (pp F_r445) (ps F_r445) 31 0 I_r445 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n445 (hP : PatsOK PATS) : Ext F_r445 31 0 4 :=
  (runS hP V_r445.down c_w445.down (by decide) (by decide))

private noncomputable def F_r446 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 3)]
private noncomputable def I_r446 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r446)
private noncomputable def V_r446 : PLift (RootS F_r446 F_r446 I_r446 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w446 : PLift ((goW PATS 4 F_r446 (pp F_r446) (ps F_r446) 31 0 I_r446 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n446 (hP : PatsOK PATS) : Ext F_r446 31 0 4 :=
  (runS hP V_r446.down c_w446.down (by decide) (by decide))

private noncomputable def F_r447 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 2), (23, 1)]
private noncomputable def I_r447 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r447)
private noncomputable def V_r447 : PLift (RootS F_r447 F_r447 I_r447 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w447 : PLift ((goW PATS 4 F_r447 (pp F_r447) (ps F_r447) 31 0 I_r447 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n447 (hP : PatsOK PATS) : Ext F_r447 31 0 4 :=
  (runS hP V_r447.down c_w447.down (by decide) (by decide))

private noncomputable def F_r448 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 2), (23, 2)]
private noncomputable def I_r448 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r448)
private noncomputable def V_r448 : PLift (RootS F_r448 F_r448 I_r448 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w448 : PLift ((goW PATS 4 F_r448 (pp F_r448) (ps F_r448) 31 0 I_r448 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n448 (hP : PatsOK PATS) : Ext F_r448 31 0 4 :=
  (runS hP V_r448.down c_w448.down (by decide) (by decide))

private noncomputable def F_r449 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 3), (23, 1)]
private noncomputable def I_r449 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r449)
private noncomputable def V_r449 : PLift (RootS F_r449 F_r449 I_r449 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w449 : PLift ((goW PATS 4 F_r449 (pp F_r449) (ps F_r449) 31 0 I_r449 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n449 (hP : PatsOK PATS) : Ext F_r449 31 0 4 :=
  (runS hP V_r449.down c_w449.down (by decide) (by decide))

private noncomputable def F_r450 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 1), (23, 1)]
private noncomputable def I_r450 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r450)
private noncomputable def V_r450 : PLift (RootS F_r450 F_r450 I_r450 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w450 : PLift ((goW PATS 4 F_r450 (pp F_r450) (ps F_r450) 31 0 I_r450 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n450 (hP : PatsOK PATS) : Ext F_r450 31 0 4 :=
  (runS hP V_r450.down c_w450.down (by decide) (by decide))

private noncomputable def F_r451 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 1), (23, 2)]
private noncomputable def I_r451 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r451)
private noncomputable def V_r451 : PLift (RootS F_r451 F_r451 I_r451 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w451 : PLift ((goW PATS 4 F_r451 (pp F_r451) (ps F_r451) 31 0 I_r451 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n451 (hP : PatsOK PATS) : Ext F_r451 31 0 4 :=
  (runS hP V_r451.down c_w451.down (by decide) (by decide))

private noncomputable def F_r452 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 1), (23, 3)]
private noncomputable def I_r452 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r452)
private noncomputable def V_r452 : PLift (RootS F_r452 F_r452 I_r452 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w452 : PLift ((goW PATS 4 F_r452 (pp F_r452) (ps F_r452) 31 0 I_r452 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n452 (hP : PatsOK PATS) : Ext F_r452 31 0 4 :=
  (runS hP V_r452.down c_w452.down (by decide) (by decide))

private noncomputable def F_r453 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 2), (23, 1)]
private noncomputable def I_r453 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r453)
private noncomputable def V_r453 : PLift (RootS F_r453 F_r453 I_r453 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w453 : PLift ((goW PATS 4 F_r453 (pp F_r453) (ps F_r453) 31 0 I_r453 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n453 (hP : PatsOK PATS) : Ext F_r453 31 0 4 :=
  (runS hP V_r453.down c_w453.down (by decide) (by decide))

private noncomputable def F_r454 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 2), (23, 2)]
private noncomputable def I_r454 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r454)
private noncomputable def V_r454 : PLift (RootS F_r454 F_r454 I_r454 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w454 : PLift ((goW PATS 4 F_r454 (pp F_r454) (ps F_r454) 31 0 I_r454 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n454 (hP : PatsOK PATS) : Ext F_r454 31 0 4 :=
  (runS hP V_r454.down c_w454.down (by decide) (by decide))

private noncomputable def F_r455 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 3), (23, 1)]
private noncomputable def I_r455 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r455)
private noncomputable def V_r455 : PLift (RootS F_r455 F_r455 I_r455 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w455 : PLift ((goW PATS 4 F_r455 (pp F_r455) (ps F_r455) 31 0 I_r455 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n455 (hP : PatsOK PATS) : Ext F_r455 31 0 4 :=
  (runS hP V_r455.down c_w455.down (by decide) (by decide))

private noncomputable def F_r456 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 1), (23, 1)]
private noncomputable def I_r456 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r456)
private noncomputable def V_r456 : PLift (RootS F_r456 F_r456 I_r456 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w456 : PLift ((goW PATS 4 F_r456 (pp F_r456) (ps F_r456) 31 0 I_r456 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n456 (hP : PatsOK PATS) : Ext F_r456 31 0 4 :=
  (runS hP V_r456.down c_w456.down (by decide) (by decide))

private noncomputable def F_r457 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 1), (23, 2)]
private noncomputable def I_r457 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r457)
private noncomputable def V_r457 : PLift (RootS F_r457 F_r457 I_r457 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w457 : PLift ((goW PATS 4 F_r457 (pp F_r457) (ps F_r457) 31 0 I_r457 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n457 (hP : PatsOK PATS) : Ext F_r457 31 0 4 :=
  (runS hP V_r457.down c_w457.down (by decide) (by decide))

private noncomputable def F_r458 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 2), (23, 1)]
private noncomputable def I_r458 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r458)
private noncomputable def V_r458 : PLift (RootS F_r458 F_r458 I_r458 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w458 : PLift ((goW PATS 4 F_r458 (pp F_r458) (ps F_r458) 31 0 I_r458 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n458 (hP : PatsOK PATS) : Ext F_r458 31 0 4 :=
  (runS hP V_r458.down c_w458.down (by decide) (by decide))

private noncomputable def F_r459 : List (ℕ × ℕ) := [(3, 1), (5, 15), (17, 1), (23, 1)]
private noncomputable def I_r459 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r459)
private noncomputable def V_r459 : PLift (RootS F_r459 F_r459 I_r459 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w459 : PLift ((goW PATS 4 F_r459 (pp F_r459) (ps F_r459) 31 0 I_r459 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n459 (hP : PatsOK PATS) : Ext F_r459 31 0 4 :=
  (runS hP V_r459.down c_w459.down (by decide) (by decide))

private noncomputable def F_r460 : List (ℕ × ℕ) := [(3, 1), (5, 15), (17, 1), (23, 2)]
private noncomputable def I_r460 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r460)
private noncomputable def V_r460 : PLift (RootS F_r460 F_r460 I_r460 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w460 : PLift ((goW PATS 4 F_r460 (pp F_r460) (ps F_r460) 31 0 I_r460 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n460 (hP : PatsOK PATS) : Ext F_r460 31 0 4 :=
  (runS hP V_r460.down c_w460.down (by decide) (by decide))

private noncomputable def F_r461 : List (ℕ × ℕ) := [(3, 1), (5, 15), (17, 2), (23, 1)]
private noncomputable def I_r461 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r461)
private noncomputable def V_r461 : PLift (RootS F_r461 F_r461 I_r461 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w461 : PLift ((goW PATS 4 F_r461 (pp F_r461) (ps F_r461) 31 0 I_r461 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n461 (hP : PatsOK PATS) : Ext F_r461 31 0 4 :=
  (runS hP V_r461.down c_w461.down (by decide) (by decide))

private noncomputable def F_r462 : List (ℕ × ℕ) := [(3, 1), (5, 16), (17, 1), (23, 1)]
private noncomputable def I_r462 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r462)
private noncomputable def V_r462 : PLift (RootS F_r462 F_r462 I_r462 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w462 : PLift ((goW PATS 4 F_r462 (pp F_r462) (ps F_r462) 31 0 I_r462 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n462 (hP : PatsOK PATS) : Ext F_r462 31 0 4 :=
  (runS hP V_r462.down c_w462.down (by decide) (by decide))

private noncomputable def F_r463 : List (ℕ × ℕ) := [(3, 1), (5, 17), (17, 1), (23, 1)]
private noncomputable def I_r463 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r463)
private noncomputable def V_r463 : PLift (RootS F_r463 F_r463 I_r463 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w463 : PLift ((goW PATS 4 F_r463 (pp F_r463) (ps F_r463) 31 0 I_r463 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n463 (hP : PatsOK PATS) : Ext F_r463 31 0 4 :=
  (runS hP V_r463.down c_w463.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)] 31 4 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, ha1, _⟩
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  have key : Ext [(3, 1), (5, e1), (17, e2), (23, e3)] 31 0 4 := by
    rcases Nat.lt_or_ge 17 e1 with hk1 | hk1
    · exact ext_kill (l1 := [(3, 1), (5, 18), (17, 1), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
    interval_cases e1
    · rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 10), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 8 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 9)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n8 hP
        · exact n16 hP
        · exact n23 hP
        · exact n24 hP
        · exact n25 hP
        · exact n26 hP
        · exact n27 hP
        · exact n28 hP
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n36 hP
        · exact n43 hP
        · exact n49 hP
        · exact n50 hP
        · exact n51 hP
        · exact n52 hP
        · exact n53 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n60 hP
        · exact n66 hP
        · exact n67 hP
        · exact n68 hP
        · exact n69 hP
        · exact n70 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n76 hP
        · exact n77 hP
        · exact n78 hP
        · exact n79 hP
        · exact n80 hP
        · exact n81 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 5), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n82 hP
        · exact n83 hP
        · exact n84 hP
        · exact n85 hP
        · exact n86 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 6), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n87 hP
        · exact n88 hP
        · exact n89 hP
        · exact n90 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 7), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n91 hP
        · exact n92 hP
        · exact n93 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 8), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n94 hP
        · exact n95 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 9), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n96 hP
    · rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 10), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 8 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 9)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n104 hP
        · exact n111 hP
        · exact n117 hP
        · exact n122 hP
        · exact n123 hP
        · exact n124 hP
        · exact n125 hP
        · exact n126 hP
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n133 hP
        · exact n139 hP
        · exact n144 hP
        · exact n145 hP
        · exact n146 hP
        · exact n147 hP
        · exact n148 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n154 hP
        · exact n159 hP
        · exact n160 hP
        · exact n161 hP
        · exact n162 hP
        · exact n163 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n169 hP
        · exact n170 hP
        · exact n171 hP
        · exact n172 hP
        · exact n173 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 5), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n174 hP
        · exact n175 hP
        · exact n176 hP
        · exact n177 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 6), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n178 hP
        · exact n179 hP
        · exact n180 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 7), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n181 hP
        · exact n182 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 8), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n183 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 9), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n184 hP
    · rcases Nat.lt_or_ge 8 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 9), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n192 hP
        · exact n199 hP
        · exact n205 hP
        · exact n206 hP
        · exact n207 hP
        · exact n208 hP
        · exact n209 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n216 hP
        · exact n222 hP
        · exact n223 hP
        · exact n224 hP
        · exact n225 hP
        · exact n226 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n232 hP
        · exact n233 hP
        · exact n234 hP
        · exact n235 hP
        · exact n236 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 4), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n237 hP
        · exact n238 hP
        · exact n239 hP
        · exact n240 hP
        · exact n241 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 5), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n242 hP
        · exact n243 hP
        · exact n244 hP
        · exact n245 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 6), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n246 hP
        · exact n247 hP
        · exact n248 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 7), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n249 hP
        · exact n250 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 8), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n251 hP
    · rcases Nat.lt_or_ge 7 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 8), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n258 hP
        · exact n264 hP
        · exact n269 hP
        · exact n270 hP
        · exact n271 hP
        · exact n272 hP
        · exact n273 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n279 hP
        · exact n284 hP
        · exact n285 hP
        · exact n286 hP
        · exact n287 hP
        · exact n288 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n293 hP
        · exact n294 hP
        · exact n295 hP
        · exact n296 hP
        · exact n297 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 4), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n298 hP
        · exact n299 hP
        · exact n300 hP
        · exact n301 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 5), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n302 hP
        · exact n303 hP
        · exact n304 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 6), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n305 hP
        · exact n306 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 7), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n307 hP
    · rcases Nat.lt_or_ge 7 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 8), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n314 hP
        · exact n320 hP
        · exact n321 hP
        · exact n322 hP
        · exact n323 hP
        · exact n324 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n330 hP
        · exact n331 hP
        · exact n332 hP
        · exact n333 hP
        · exact n334 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 3), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n335 hP
        · exact n336 hP
        · exact n337 hP
        · exact n338 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 4), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n339 hP
        · exact n340 hP
        · exact n341 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 5), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n342 hP
        · exact n343 hP
        · exact n344 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 6), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n345 hP
        · exact n346 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 7), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n347 hP
    · rcases Nat.lt_or_ge 6 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 7), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n353 hP
        · exact n358 hP
        · exact n359 hP
        · exact n360 hP
        · exact n361 hP
        · exact n362 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n367 hP
        · exact n368 hP
        · exact n369 hP
        · exact n370 hP
        · exact n371 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 3), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n372 hP
        · exact n373 hP
        · exact n374 hP
        · exact n375 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 4), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n376 hP
        · exact n377 hP
        · exact n378 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 5), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n379 hP
        · exact n380 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 6), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n381 hP
    · rcases Nat.lt_or_ge 6 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 7), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n387 hP
        · exact n388 hP
        · exact n389 hP
        · exact n390 hP
        · exact n391 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 2), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n392 hP
        · exact n393 hP
        · exact n394 hP
        · exact n395 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 3), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n396 hP
        · exact n397 hP
        · exact n398 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 4), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n399 hP
        · exact n400 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 5), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n401 hP
        · exact n402 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 6), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n403 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 6), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 1), (23, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n408 hP
        · exact n409 hP
        · exact n410 hP
        · exact n411 hP
        · exact n412 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 2), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n413 hP
        · exact n414 hP
        · exact n415 hP
        · exact n416 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 3), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n417 hP
        · exact n418 hP
        · exact n419 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 4), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n420 hP
        · exact n421 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 5), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n422 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 6), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 1), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n423 hP
        · exact n424 hP
        · exact n425 hP
        · exact n426 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 2), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n427 hP
        · exact n428 hP
        · exact n429 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 3), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n430 hP
        · exact n431 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 4), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n432 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 5), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n433 hP
    · rcases Nat.lt_or_ge 4 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 5), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 1), (23, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n434 hP
        · exact n435 hP
        · exact n436 hP
        · exact n437 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 2), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n438 hP
        · exact n439 hP
        · exact n440 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 3), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n441 hP
        · exact n442 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 4), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n443 hP
    · rcases Nat.lt_or_ge 3 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 4), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 1), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n444 hP
        · exact n445 hP
        · exact n446 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 2), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n447 hP
        · exact n448 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 3), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n449 hP
    · rcases Nat.lt_or_ge 3 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 4), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 1), (23, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n450 hP
        · exact n451 hP
        · exact n452 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 2), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n453 hP
        · exact n454 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 3), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n455 hP
    · rcases Nat.lt_or_ge 2 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 3), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 1), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n456 hP
        · exact n457 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 2), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n458 hP
    · rcases Nat.lt_or_ge 2 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 15), (17, 3), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 15), (17, 1), (23, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n459 hP
        · exact n460 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 15), (17, 2), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n461 hP
    · rcases Nat.lt_or_ge 1 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 16), (17, 2), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 16), (17, 1), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n462 hP
    · rcases Nat.lt_or_ge 1 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 17), (17, 2), (23, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 17), (17, 1), (23, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))) (by decide +kernel)
        interval_cases e3
        · exact n463 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S182i0H

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := Erdos470S182i0H.link
