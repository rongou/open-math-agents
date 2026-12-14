import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1: the link for prefix 3*5*13^a*23^b*31^c*37^d (3 and 5 to the first power, the others to any power) with three more primes from 39; the premise covers the first new prime from 45.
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
  [([(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (31, 1, false), (37, 1, false)], 45, 3)]

private def Facts : Prop :=
  Closes [(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (31, 1, false), (37, 1, false)] 45 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl
  · exact hf

private noncomputable def F_r0 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r0 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4661498), (4661500, 4661503), (4661505, 4661516), (4661520, 4661521), (4661523, 4661526), (4661528, 4661529), (5144295, 5144296), (5144298, 5144301), (5144303, 5144304), (5144308, 5144319), (5144321, 5144324), (5144326, 9805793), (9805795, 9805798), (9805800, 9805811), (9805815, 9805816), (9805818, 9805821), (9805823, 9805824)]
private noncomputable def V_r0 : PLift (RootS F_r0 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 1)] I_r0 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w0 : PLift ((goW PATS 3 F_r0 (pp F_r0) (ps F_r0) 39 43 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w1 : PLift ((goW PATS 3 F_r0 (pp F_r0) (ps F_r0) 43 0 I_r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r0 39 0 3 :=
  (ext_split (runS hP V_r0.down c_w0.down (by decide) (by decide)) (runS hP V_r0.down c_w1.down (by decide) (by decide)))

private noncomputable def F_r1 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r1 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 172734590), (172734592, 172734595), (172734597, 172734608), (172734612, 172734613), (172734615, 172734618), (172734620, 172734621), (190338915, 190338916), (190338918, 190338921), (190338923, 190338924), (190338928, 190338939), (190338941, 190338944), (190338946, 363073505), (363073507, 363073510), (363073512, 363073523), (363073527, 363073528), (363073530, 363073533), (363073535, 363073536)]
private noncomputable def V_r1 : PLift (RootS F_r1 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 2)] I_r1 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w2 : PLift ((goW PATS 3 F_r1 (pp F_r1) (ps F_r1) 39 43 I_r1 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w3 : PLift ((goW PATS 3 F_r1 (pp F_r1) (ps F_r1) 43 0 I_r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r1 39 0 3 :=
  (ext_split (runS hP V_r1.down c_w2.down (by decide) (by decide)) (runS hP V_r1.down c_w3.down (by decide) (by decide)))

private noncomputable def F_r2 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 3)]
private noncomputable def I_r2 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 6391438994), (6391438996, 6391438999), (6391439001, 6391439012), (6391439016, 6391439017), (6391439019, 6391439022), (6391439024, 6391439025), (7042539855, 7042539856), (7042539858, 7042539861), (7042539863, 7042539864), (7042539868, 7042539879), (7042539881, 7042539884), (7042539886, 13433978849), (13433978851, 13433978854), (13433978856, 13433978867), (13433978871, 13433978872), (13433978874, 13433978877), (13433978879, 13433978880)]
private noncomputable def V_r2 : PLift (RootS F_r2 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 3)] I_r2 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w4 : PLift ((goW PATS 3 F_r2 (pp F_r2) (ps F_r2) 39 0 I_r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r2 39 0 3 :=
  (runS hP V_r2.down c_w4.down (by decide) (by decide))

private noncomputable def F_r3 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 4)]
private noncomputable def I_r3 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 236483501942), (236483501944, 236483501947), (236483501949, 236483501960), (236483501964, 236483501965), (236483501967, 236483501970), (236483501972, 236483501973), (260573974635, 260573974636), (260573974638, 260573974641), (260573974643, 260573974644), (260573974648, 260573974659), (260573974661, 260573974664), (260573974666, 497057476577), (497057476579, 497057476582), (497057476584, 497057476595), (497057476599, 497057476600), (497057476602, 497057476605), (497057476607, 497057476608)]
private noncomputable def V_r3 : PLift (RootS F_r3 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 4)] I_r3 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w5 : PLift ((goW PATS 3 F_r3 (pp F_r3) (ps F_r3) 39 0 I_r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r3 39 0 3 :=
  (runS hP V_r3.down c_w5.down (by decide) (by decide))

private noncomputable def F_r4 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 5)]
private noncomputable def I_r4 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 8749889831018), (8749889831020, 8749889831023), (8749889831025, 8749889831036), (8749889831040, 8749889831041), (8749889831043, 8749889831046), (8749889831048, 8749889831049), (9641237061495, 9641237061496), (9641237061498, 9641237061501), (9641237061503, 9641237061504), (9641237061508, 9641237061519), (9641237061521, 9641237061524), (9641237061526, 18391126892513), (18391126892515, 18391126892518), (18391126892520, 18391126892531), (18391126892535, 18391126892536), (18391126892538, 18391126892541), (18391126892543, 18391126892544)]
private noncomputable def V_r4 : PLift (RootS F_r4 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 5)] I_r4 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w6 : PLift ((goW PATS 3 F_r4 (pp F_r4) (ps F_r4) 39 0 I_r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r4 39 0 3 :=
  (runS hP V_r4.down c_w6.down (by decide) (by decide))

private noncomputable def F_r5 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 6)]
private noncomputable def I_r5 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 323745924006830), (323745924006832, 323745924006835), (323745924006837, 323745924006848), (323745924006852, 323745924006853), (323745924006855, 323745924006858), (323745924006860, 323745924006861), (356725771275315, 356725771275316), (356725771275318, 356725771275321), (356725771275323, 356725771275324), (356725771275328, 356725771275339), (356725771275341, 356725771275344), (356725771275346, 680471695282145), (680471695282147, 680471695282150), (680471695282152, 680471695282163), (680471695282167, 680471695282168), (680471695282170, 680471695282173), (680471695282175, 680471695282176)]
private noncomputable def V_r5 : PLift (RootS F_r5 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 6)] I_r5 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w7 : PLift ((goW PATS 3 F_r5 (pp F_r5) (ps F_r5) 39 0 I_r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r5 39 0 3 :=
  (runS hP V_r5.down c_w7.down (by decide) (by decide))

private noncomputable def F_r6 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 7)]
private noncomputable def I_r6 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 11978599188511874), (11978599188511876, 11978599188511879), (11978599188511881, 11978599188511892), (11978599188511896, 11978599188511897), (11978599188511899, 11978599188511902), (11978599188511904, 11978599188511905), (13198853537186655, 13198853537186656), (13198853537186658, 13198853537186661), (13198853537186663, 13198853537186664), (13198853537186668, 13198853537186679), (13198853537186681, 13198853537186684), (13198853537186686, 25177452725698529), (25177452725698531, 25177452725698534), (25177452725698536, 25177452725698547), (25177452725698551, 25177452725698552), (25177452725698554, 25177452725698557), (25177452725698559, 25177452725698560)]
private noncomputable def V_r6 : PLift (RootS F_r6 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 7)] I_r6 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w8 : PLift ((goW PATS 3 F_r6 (pp F_r6) (ps F_r6) 39 0 I_r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r6 39 0 3 :=
  (runS hP V_r6.down c_w8.down (by decide) (by decide))

private noncomputable def F_r7 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r7 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 144813800), (144813802, 144813805), (144813807, 144813818), (144813822, 144813823), (144813825, 144813828), (144813830, 144813831), (159473145, 159473146), (159473148, 159473151), (159473153, 159473154), (159473158, 159473169), (159473171, 159473174), (159473176, 304286945), (304286947, 304286950), (304286952, 304286963), (304286967, 304286968), (304286970, 304286973), (304286975, 304286976)]
private noncomputable def V_r7 : PLift (RootS F_r7 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 1)] I_r7 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w9 : PLift ((goW PATS 3 F_r7 (pp F_r7) (ps F_r7) 39 43 I_r7 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w10 : PLift ((goW PATS 3 F_r7 (pp F_r7) (ps F_r7) 43 0 I_r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r7 39 0 3 :=
  (ext_split (runS hP V_r7.down c_w9.down (by decide) (by decide)) (runS hP V_r7.down c_w10.down (by decide) (by decide)))

private noncomputable def F_r8 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 2)]
private noncomputable def I_r8 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 5366119268), (5366119270, 5366119273), (5366119275, 5366119286), (5366119290, 5366119291), (5366119293, 5366119296), (5366119298, 5366119299), (5900506365, 5900506366), (5900506368, 5900506371), (5900506373, 5900506374), (5900506378, 5900506389), (5900506391, 5900506394), (5900506396, 11266625633), (11266625635, 11266625638), (11266625640, 11266625651), (11266625655, 11266625656), (11266625658, 11266625661), (11266625663, 11266625664)]
private noncomputable def V_r8 : PLift (RootS F_r8 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 2)] I_r8 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w11 : PLift ((goW PATS 3 F_r8 (pp F_r8) (ps F_r8) 39 43 I_r8 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w12 : PLift ((goW PATS 3 F_r8 (pp F_r8) (ps F_r8) 43 0 I_r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r8 39 0 3 :=
  (ext_split (runS hP V_r8.down c_w11.down (by decide) (by decide)) (runS hP V_r8.down c_w12.down (by decide) (by decide)))

private noncomputable def F_r9 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 3)]
private noncomputable def I_r9 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 198554421584), (198554421586, 198554421589), (198554421591, 198554421602), (198554421606, 198554421607), (198554421609, 198554421612), (198554421614, 198554421615), (218318735505, 218318735506), (218318735508, 218318735511), (218318735513, 218318735514), (218318735518, 218318735529), (218318735531, 218318735534), (218318735536, 416873157089), (416873157091, 416873157094), (416873157096, 416873157107), (416873157111, 416873157112), (416873157114, 416873157117), (416873157119, 416873157120)]
private noncomputable def V_r9 : PLift (RootS F_r9 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 3)] I_r9 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w13 : PLift ((goW PATS 3 F_r9 (pp F_r9) (ps F_r9) 39 0 I_r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r9 39 0 3 :=
  (runS hP V_r9.down c_w13.down (by decide) (by decide))

private noncomputable def F_r10 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 4)]
private noncomputable def I_r10 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 7346521607276), (7346521607278, 7346521607281), (7346521607283, 7346521607294), (7346521607298, 7346521607299), (7346521607301, 7346521607304), (7346521607306, 7346521607307), (8077793213685, 8077793213686), (8077793213688, 8077793213691), (8077793213693, 8077793213694), (8077793213698, 8077793213709), (8077793213711, 8077793213714), (8077793213716, 15424314820961), (15424314820963, 15424314820966), (15424314820968, 15424314820979), (15424314820983, 15424314820984), (15424314820986, 15424314820989), (15424314820991, 15424314820992)]
private noncomputable def V_r10 : PLift (RootS F_r10 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 4)] I_r10 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w14 : PLift ((goW PATS 3 F_r10 (pp F_r10) (ps F_r10) 39 0 I_r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r10 39 0 3 :=
  (runS hP V_r10.down c_w14.down (by decide) (by decide))

private noncomputable def F_r11 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 5)]
private noncomputable def I_r11 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 271821307477880), (271821307477882, 271821307477885), (271821307477887, 271821307477898), (271821307477902, 271821307477903), (271821307477905, 271821307477908), (271821307477910, 271821307477911), (298878348906345, 298878348906346), (298878348906348, 298878348906351), (298878348906353, 298878348906354), (298878348906358, 298878348906369), (298878348906371, 298878348906374), (298878348906376, 570699656384225), (570699656384227, 570699656384230), (570699656384232, 570699656384243), (570699656384247, 570699656384248), (570699656384250, 570699656384253), (570699656384255, 570699656384256)]
private noncomputable def V_r11 : PLift (RootS F_r11 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 5)] I_r11 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w15 : PLift ((goW PATS 3 F_r11 (pp F_r11) (ps F_r11) 39 0 I_r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r11 39 0 3 :=
  (runS hP V_r11.down c_w15.down (by decide) (by decide))

private noncomputable def F_r12 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 6)]
private noncomputable def I_r12 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 10057388384690228), (10057388384690230, 10057388384690233), (10057388384690235, 10057388384690246), (10057388384690250, 10057388384690251), (10057388384690253, 10057388384690256), (10057388384690258, 10057388384690259), (11058498909534765, 11058498909534766), (11058498909534768, 11058498909534771), (11058498909534773, 11058498909534774), (11058498909534778, 11058498909534789), (11058498909534791, 11058498909534794), (11058498909534796, 21115887294224993), (21115887294224995, 21115887294224998), (21115887294225000, 21115887294225011), (21115887294225015, 21115887294225016), (21115887294225018, 21115887294225021), (21115887294225023, 21115887294225024)]
private noncomputable def V_r12 : PLift (RootS F_r12 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 6)] I_r12 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w16 : PLift ((goW PATS 3 F_r12 (pp F_r12) (ps F_r12) 39 0 I_r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r12 39 0 3 :=
  (runS hP V_r12.down c_w16.down (by decide) (by decide))

private noncomputable def F_r13 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 1)]
private noncomputable def I_r13 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4489535162), (4489535164, 4489535167), (4489535169, 4489535180), (4489535184, 4489535185), (4489535187, 4489535190), (4489535192, 4489535193), (4943667495, 4943667496), (4943667498, 4943667501), (4943667503, 4943667504), (4943667508, 4943667519), (4943667521, 4943667524), (4943667526, 9433202657), (9433202659, 9433202662), (9433202664, 9433202675), (9433202679, 9433202680), (9433202682, 9433202685), (9433202687, 9433202688)]
private noncomputable def V_r13 : PLift (RootS F_r13 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 1)] I_r13 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w17 : PLift ((goW PATS 3 F_r13 (pp F_r13) (ps F_r13) 39 0 I_r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r13 39 0 3 :=
  (runS hP V_r13.down c_w17.down (by decide) (by decide))

private noncomputable def F_r14 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 2)]
private noncomputable def I_r14 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 166361044286), (166361044288, 166361044291), (166361044293, 166361044304), (166361044308, 166361044309), (166361044311, 166361044314), (166361044316, 166361044317), (182915697315, 182915697316), (182915697318, 182915697321), (182915697323, 182915697324), (182915697328, 182915697339), (182915697341, 182915697344), (182915697346, 349276741601), (349276741603, 349276741606), (349276741608, 349276741619), (349276741623, 349276741624), (349276741626, 349276741629), (349276741631, 349276741632)]
private noncomputable def V_r14 : PLift (RootS F_r14 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 2)] I_r14 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w18 : PLift ((goW PATS 3 F_r14 (pp F_r14) (ps F_r14) 39 0 I_r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r14 39 0 3 :=
  (runS hP V_r14.down c_w18.down (by decide) (by decide))

private noncomputable def F_r15 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 3)]
private noncomputable def I_r15 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 6155606881874), (6155606881876, 6155606881879), (6155606881881, 6155606881892), (6155606881896, 6155606881897), (6155606881899, 6155606881902), (6155606881904, 6155606881905), (6767880800655, 6767880800656), (6767880800658, 6767880800661), (6767880800663, 6767880800664), (6767880800668, 6767880800679), (6767880800681, 6767880800684), (6767880800686, 12923487682529), (12923487682531, 12923487682534), (12923487682536, 12923487682547), (12923487682551, 12923487682552), (12923487682554, 12923487682557), (12923487682559, 12923487682560)]
private noncomputable def V_r15 : PLift (RootS F_r15 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 3)] I_r15 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w19 : PLift ((goW PATS 3 F_r15 (pp F_r15) (ps F_r15) 39 0 I_r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r15 39 0 3 :=
  (runS hP V_r15.down c_w19.down (by decide) (by decide))

private noncomputable def F_r16 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 4)]
private noncomputable def I_r16 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 227757702872630), (227757702872632, 227757702872635), (227757702872637, 227757702872648), (227757702872652, 227757702872653), (227757702872655, 227757702872658), (227757702872660, 227757702872661), (250411589624235, 250411589624236), (250411589624238, 250411589624241), (250411589624243, 250411589624244), (250411589624248, 250411589624259), (250411589624261, 250411589624264), (250411589624266, 478169292496865), (478169292496867, 478169292496870), (478169292496872, 478169292496883), (478169292496887, 478169292496888), (478169292496890, 478169292496893), (478169292496895, 478169292496896)]
private noncomputable def V_r16 : PLift (RootS F_r16 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 4)] I_r16 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w20 : PLift ((goW PATS 3 F_r16 (pp F_r16) (ps F_r16) 39 0 I_r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r16 39 0 3 :=
  (runS hP V_r16.down c_w20.down (by decide) (by decide))

private noncomputable def F_r17 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 5)]
private noncomputable def I_r17 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 8427035254530602), (8427035254530604, 8427035254530607), (8427035254530609, 8427035254530620), (8427035254530624, 8427035254530625), (8427035254530627, 8427035254530630), (8427035254530632, 8427035254530633), (9265228816096695, 9265228816096696), (9265228816096698, 9265228816096701), (9265228816096703, 9265228816096704), (9265228816096708, 9265228816096719), (9265228816096721, 9265228816096724), (9265228816096726, 17692264070627297), (17692264070627299, 17692264070627302), (17692264070627304, 17692264070627315), (17692264070627319, 17692264070627320), (17692264070627322, 17692264070627325), (17692264070627327, 17692264070627328)]
private noncomputable def V_r17 : PLift (RootS F_r17 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 5)] I_r17 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w21 : PLift ((goW PATS 3 F_r17 (pp F_r17) (ps F_r17) 39 0 I_r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r17 39 0 3 :=
  (runS hP V_r17.down c_w21.down (by decide) (by decide))

private noncomputable def F_r18 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 1)]
private noncomputable def I_r18 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 139175897384), (139175897386, 139175897389), (139175897391, 139175897402), (139175897406, 139175897407), (139175897409, 139175897412), (139175897414, 139175897415), (153253692345, 153253692346), (153253692348, 153253692351), (153253692353, 153253692354), (153253692358, 153253692369), (153253692371, 153253692374), (153253692376, 292429589729), (292429589731, 292429589734), (292429589736, 292429589747), (292429589751, 292429589752), (292429589754, 292429589757), (292429589759, 292429589760)]
private noncomputable def V_r18 : PLift (RootS F_r18 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 1)] I_r18 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w22 : PLift ((goW PATS 3 F_r18 (pp F_r18) (ps F_r18) 39 0 I_r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r18 39 0 3 :=
  (runS hP V_r18.down c_w22.down (by decide) (by decide))

private noncomputable def F_r19 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 2)]
private noncomputable def I_r19 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 5157203719844), (5157203719846, 5157203719849), (5157203719851, 5157203719862), (5157203719866, 5157203719867), (5157203719869, 5157203719872), (5157203719874, 5157203719875), (5670386616765, 5670386616766), (5670386616768, 5670386616771), (5670386616773, 5670386616774), (5670386616778, 5670386616789), (5670386616791, 5670386616794), (5670386616796, 10827590336609), (10827590336611, 10827590336614), (10827590336616, 10827590336627), (10827590336631, 10827590336632), (10827590336634, 10827590336637), (10827590336639, 10827590336640)]
private noncomputable def V_r19 : PLift (RootS F_r19 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 2)] I_r19 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w23 : PLift ((goW PATS 3 F_r19 (pp F_r19) (ps F_r19) 39 0 I_r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r19 39 0 3 :=
  (runS hP V_r19.down c_w23.down (by decide) (by decide))

private noncomputable def F_r20 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 3)]
private noncomputable def I_r20 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 190824233150864), (190824233150866, 190824233150869), (190824233150871, 190824233150882), (190824233150886, 190824233150887), (190824233150889, 190824233150892), (190824233150894, 190824233150895), (209804304820305, 209804304820306), (209804304820308, 209804304820311), (209804304820313, 209804304820314), (209804304820318, 209804304820329), (209804304820331, 209804304820334), (209804304820336, 400628537971169), (400628537971171, 400628537971174), (400628537971176, 400628537971187), (400628537971191, 400628537971192), (400628537971194, 400628537971197), (400628537971199, 400628537971200)]
private noncomputable def V_r20 : PLift (RootS F_r20 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 3)] I_r20 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w24 : PLift ((goW PATS 3 F_r20 (pp F_r20) (ps F_r20) 39 0 I_r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r20 39 0 3 :=
  (runS hP V_r20.down c_w24.down (by decide) (by decide))

private noncomputable def F_r21 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 4)]
private noncomputable def I_r21 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 7060504322098604), (7060504322098606, 7060504322098609), (7060504322098611, 7060504322098622), (7060504322098626, 7060504322098627), (7060504322098629, 7060504322098632), (7060504322098634, 7060504322098635), (7762759278351285, 7762759278351286), (7762759278351288, 7762759278351291), (7762759278351293, 7762759278351294), (7762759278351298, 7762759278351309), (7762759278351311, 7762759278351314), (7762759278351316, 14823263600449889), (14823263600449891, 14823263600449894), (14823263600449896, 14823263600449907), (14823263600449911, 14823263600449912), (14823263600449914, 14823263600449917), (14823263600449919, 14823263600449920)]
private noncomputable def V_r21 : PLift (RootS F_r21 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 4)] I_r21 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w25 : PLift ((goW PATS 3 F_r21 (pp F_r21) (ps F_r21) 39 0 I_r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r21 39 0 3 :=
  (runS hP V_r21.down c_w25.down (by decide) (by decide))

private noncomputable def F_r22 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 1)]
private noncomputable def I_r22 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4314453126266), (4314453126268, 4314453126271), (4314453126273, 4314453126284), (4314453126288, 4314453126289), (4314453126291, 4314453126294), (4314453126296, 4314453126297), (4750864462695, 4750864462696), (4750864462698, 4750864462701), (4750864462703, 4750864462704), (4750864462708, 4750864462719), (4750864462721, 4750864462724), (4750864462726, 9065317588961), (9065317588963, 9065317588966), (9065317588968, 9065317588979), (9065317588983, 9065317588984), (9065317588986, 9065317588989), (9065317588991, 9065317588992)]
private noncomputable def V_r22 : PLift (RootS F_r22 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 1)] I_r22 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w26 : PLift ((goW PATS 3 F_r22 (pp F_r22) (ps F_r22) 39 0 I_r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r22 39 0 3 :=
  (runS hP V_r22.down c_w26.down (by decide) (by decide))

private noncomputable def F_r23 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 2)]
private noncomputable def I_r23 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 159873326662142), (159873326662144, 159873326662147), (159873326662149, 159873326662160), (159873326662164, 159873326662165), (159873326662167, 159873326662170), (159873326662172, 159873326662173), (175781985119715, 175781985119716), (175781985119718, 175781985119721), (175781985119723, 175781985119724), (175781985119728, 175781985119739), (175781985119741, 175781985119744), (175781985119746, 335655311781857), (335655311781859, 335655311781862), (335655311781864, 335655311781875), (335655311781879, 335655311781880), (335655311781882, 335655311781885), (335655311781887, 335655311781888)]
private noncomputable def V_r23 : PLift (RootS F_r23 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 2)] I_r23 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w27 : PLift ((goW PATS 3 F_r23 (pp F_r23) (ps F_r23) 39 0 I_r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r23 39 0 3 :=
  (runS hP V_r23.down c_w27.down (by decide) (by decide))

private noncomputable def F_r24 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 3)]
private noncomputable def I_r24 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 5915551647489554), (5915551647489556, 5915551647489559), (5915551647489561, 5915551647489572), (5915551647489576, 5915551647489577), (5915551647489579, 5915551647489582), (5915551647489584, 5915551647489585), (6503933449429455, 6503933449429456), (6503933449429458, 6503933449429461), (6503933449429463, 6503933449429464), (6503933449429468, 6503933449429479), (6503933449429481, 6503933449429484), (6503933449429486, 12419485096919009), (12419485096919011, 12419485096919014), (12419485096919016, 12419485096919027), (12419485096919031, 12419485096919032), (12419485096919034, 12419485096919037), (12419485096919039, 12419485096919040)]
private noncomputable def V_r24 : PLift (RootS F_r24 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 3)] I_r24 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w28 : PLift ((goW PATS 3 F_r24 (pp F_r24) (ps F_r24) 39 0 I_r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r24 39 0 3 :=
  (runS hP V_r24.down c_w28.down (by decide) (by decide))

private noncomputable def F_r25 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 6), (37, 1)]
private noncomputable def I_r25 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 133748047221608), (133748047221610, 133748047221613), (133748047221615, 133748047221626), (133748047221630, 133748047221631), (133748047221633, 133748047221636), (133748047221638, 133748047221639), (147276798343545, 147276798343546), (147276798343548, 147276798343551), (147276798343553, 147276798343554), (147276798343558, 147276798343569), (147276798343571, 147276798343574), (147276798343576, 281024845565153), (281024845565155, 281024845565158), (281024845565160, 281024845565171), (281024845565175, 281024845565176), (281024845565178, 281024845565181), (281024845565183, 281024845565184)]
private noncomputable def V_r25 : PLift (RootS F_r25 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 6), (37, 1)] I_r25 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w29 : PLift ((goW PATS 3 F_r25 (pp F_r25) (ps F_r25) 39 0 I_r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r25 39 0 3 :=
  (runS hP V_r25.down c_w29.down (by decide) (by decide))

private noncomputable def F_r26 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 6), (37, 2)]
private noncomputable def I_r26 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4956073137873380), (4956073137873382, 4956073137873385), (4956073137873387, 4956073137873398), (4956073137873402, 4956073137873403), (4956073137873405, 4956073137873408), (4956073137873410, 4956073137873411), (5449241538711165, 5449241538711166), (5449241538711168, 5449241538711171), (5449241538711173, 5449241538711174), (5449241538711178, 5449241538711189), (5449241538711191, 5449241538711194), (5449241538711196, 10405314676584545), (10405314676584547, 10405314676584550), (10405314676584552, 10405314676584563), (10405314676584567, 10405314676584568), (10405314676584570, 10405314676584573), (10405314676584575, 10405314676584576)]
private noncomputable def V_r26 : PLift (RootS F_r26 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 6), (37, 2)] I_r26 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w30 : PLift ((goW PATS 3 F_r26 (pp F_r26) (ps F_r26) 39 0 I_r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r26 39 0 3 :=
  (runS hP V_r26.down c_w30.down (by decide) (by decide))

private noncomputable def F_r27 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 7), (37, 1)]
private noncomputable def I_r27 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4146189464177210), (4146189464177212, 4146189464177215), (4146189464177217, 4146189464177228), (4146189464177232, 4146189464177233), (4146189464177235, 4146189464177238), (4146189464177240, 4146189464177241), (4565580748649895, 4565580748649896), (4565580748649898, 4565580748649901), (4565580748649903, 4565580748649904), (4565580748649908, 4565580748649919), (4565580748649921, 4565580748649924), (4565580748649926, 8711770212827105), (8711770212827107, 8711770212827110), (8711770212827112, 8711770212827123), (8711770212827127, 8711770212827128), (8711770212827130, 8711770212827133), (8711770212827135, 8711770212827136)]
private noncomputable def V_r27 : PLift (RootS F_r27 [(3, 1), (5, 1), (13, 1), (23, 1), (31, 7), (37, 1)] I_r27 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w31 : PLift ((goW PATS 3 F_r27 (pp F_r27) (ps F_r27) 39 0 I_r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r27 39 0 3 :=
  (runS hP V_r27.down c_w31.down (by decide) (by decide))

private noncomputable def F_r28 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r28 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 107623712), (107623714, 107623717), (107623719, 107623730), (107623734, 107623735), (107623737, 107623740), (107623742, 107623743), (118318785, 118318786), (118318788, 118318791), (118318793, 118318794), (118318798, 118318809), (118318811, 118318814), (118318816, 225942497), (225942499, 225942502), (225942504, 225942515), (225942519, 225942520), (225942522, 225942525), (225942527, 225942528)]
private noncomputable def V_r28 : PLift (RootS F_r28 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 1)] I_r28 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w32 : PLift ((goW PATS 3 F_r28 (pp F_r28) (ps F_r28) 39 43 I_r28 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w33 : PLift ((goW PATS 3 F_r28 (pp F_r28) (ps F_r28) 43 0 I_r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r28 39 0 3 :=
  (ext_split (runS hP V_r28.down c_w32.down (by decide) (by decide)) (runS hP V_r28.down c_w33.down (by decide) (by decide)))

private noncomputable def F_r29 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 2)]
private noncomputable def I_r29 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3988024316), (3988024318, 3988024321), (3988024323, 3988024334), (3988024338, 3988024339), (3988024341, 3988024344), (3988024346, 3988024347), (4377795045, 4377795046), (4377795048, 4377795051), (4377795053, 4377795054), (4377795058, 4377795069), (4377795071, 4377795074), (4377795076, 8365819361), (8365819363, 8365819366), (8365819368, 8365819379), (8365819383, 8365819384), (8365819386, 8365819389), (8365819391, 8365819392)]
private noncomputable def V_r29 : PLift (RootS F_r29 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 2)] I_r29 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w34 : PLift ((goW PATS 3 F_r29 (pp F_r29) (ps F_r29) 39 43 I_r29 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w35 : PLift ((goW PATS 3 F_r29 (pp F_r29) (ps F_r29) 43 0 I_r29 [[3852, 2537, 3792, 843, 1656, 628, 1441, 32, 26, 4]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r29 39 0 3 :=
  (ext_split (runS hP V_r29.down c_w34.down (by decide) (by decide)) (runS hP V_r29.down c_w35.down (by decide) (by decide)))

private noncomputable def F_r30 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 3)]
private noncomputable def I_r30 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 147562846664), (147562846666, 147562846669), (147562846671, 147562846682), (147562846686, 147562846687), (147562846689, 147562846692), (147562846694, 147562846695), (161978416665, 161978416666), (161978416668, 161978416671), (161978416673, 161978416674), (161978416678, 161978416689), (161978416691, 161978416694), (161978416696, 309541263329), (309541263331, 309541263334), (309541263336, 309541263347), (309541263351, 309541263352), (309541263354, 309541263357), (309541263359, 309541263360)]
private noncomputable def V_r30 : PLift (RootS F_r30 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 3)] I_r30 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w36 : PLift ((goW PATS 3 F_r30 (pp F_r30) (ps F_r30) 39 0 I_r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r30 39 0 3 :=
  (runS hP V_r30.down c_w36.down (by decide) (by decide))

private noncomputable def F_r31 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 4)]
private noncomputable def I_r31 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 5459831273540), (5459831273542, 5459831273545), (5459831273547, 5459831273558), (5459831273562, 5459831273563), (5459831273565, 5459831273568), (5459831273570, 5459831273571), (5993201416605, 5993201416606), (5993201416608, 5993201416611), (5993201416613, 5993201416614), (5993201416618, 5993201416629), (5993201416631, 5993201416634), (5993201416636, 11453032690145), (11453032690147, 11453032690150), (11453032690152, 11453032690163), (11453032690167, 11453032690168), (11453032690170, 11453032690173), (11453032690175, 11453032690176)]
private noncomputable def V_r31 : PLift (RootS F_r31 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 4)] I_r31 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w37 : PLift ((goW PATS 3 F_r31 (pp F_r31) (ps F_r31) 39 0 I_r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r31 39 0 3 :=
  (runS hP V_r31.down c_w37.down (by decide) (by decide))

private noncomputable def F_r32 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 5)]
private noncomputable def I_r32 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 202013763067952), (202013763067954, 202013763067957), (202013763067959, 202013763067970), (202013763067974, 202013763067975), (202013763067977, 202013763067980), (202013763067982, 202013763067983), (221748452414385, 221748452414386), (221748452414388, 221748452414391), (221748452414393, 221748452414394), (221748452414398, 221748452414409), (221748452414411, 221748452414414), (221748452414416, 423762215482337), (423762215482339, 423762215482342), (423762215482344, 423762215482355), (423762215482359, 423762215482360), (423762215482362, 423762215482365), (423762215482367, 423762215482368)]
private noncomputable def V_r32 : PLift (RootS F_r32 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 5)] I_r32 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w38 : PLift ((goW PATS 3 F_r32 (pp F_r32) (ps F_r32) 39 0 I_r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r32 39 0 3 :=
  (runS hP V_r32.down c_w38.down (by decide) (by decide))

private noncomputable def F_r33 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 6)]
private noncomputable def I_r33 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 7474509239461196), (7474509239461198, 7474509239461201), (7474509239461203, 7474509239461214), (7474509239461218, 7474509239461219), (7474509239461221, 7474509239461224), (7474509239461226, 7474509239461227), (8204692739332245, 8204692739332246), (8204692739332248, 8204692739332251), (8204692739332253, 8204692739332254), (8204692739332258, 8204692739332269), (8204692739332271, 8204692739332274), (8204692739332276, 15679201978793441), (15679201978793443, 15679201978793446), (15679201978793448, 15679201978793459), (15679201978793463, 15679201978793464), (15679201978793466, 15679201978793469), (15679201978793471, 15679201978793472)]
private noncomputable def V_r33 : PLift (RootS F_r33 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 6)] I_r33 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w39 : PLift ((goW PATS 3 F_r33 (pp F_r33) (ps F_r33) 39 0 I_r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r33 39 0 3 :=
  (runS hP V_r33.down c_w39.down (by decide) (by decide))

private noncomputable def F_r34 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 1)]
private noncomputable def I_r34 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3343396706), (3343396708, 3343396711), (3343396713, 3343396724), (3343396728, 3343396729), (3343396731, 3343396734), (3343396736, 3343396737), (3667882335, 3667882336), (3667882338, 3667882341), (3667882343, 3667882344), (3667882348, 3667882359), (3667882361, 3667882364), (3667882366, 7011279041), (7011279043, 7011279046), (7011279048, 7011279059), (7011279063, 7011279064), (7011279066, 7011279069), (7011279071, 7011279072)]
private noncomputable def V_r34 : PLift (RootS F_r34 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 1)] I_r34 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w40 : PLift ((goW PATS 3 F_r34 (pp F_r34) (ps F_r34) 39 43 I_r34 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w41 : PLift ((goW PATS 3 F_r34 (pp F_r34) (ps F_r34) 43 0 I_r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r34 39 0 3 :=
  (ext_split (runS hP V_r34.down c_w40.down (by decide) (by decide)) (runS hP V_r34.down c_w41.down (by decide) (by decide)))

private noncomputable def F_r35 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 2)]
private noncomputable def I_r35 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 123890186582), (123890186584, 123890186587), (123890186589, 123890186600), (123890186604, 123890186605), (123890186607, 123890186610), (123890186612, 123890186613), (135711646395, 135711646396), (135711646398, 135711646401), (135711646403, 135711646404), (135711646408, 135711646419), (135711646421, 135711646424), (135711646426, 259601832977), (259601832979, 259601832982), (259601832984, 259601832995), (259601832999, 259601833000), (259601833002, 259601833005), (259601833007, 259601833008)]
private noncomputable def V_r35 : PLift (RootS F_r35 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 2)] I_r35 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w42 : PLift ((goW PATS 3 F_r35 (pp F_r35) (ps F_r35) 39 0 I_r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r35 39 0 3 :=
  (runS hP V_r35.down c_w42.down (by decide) (by decide))

private noncomputable def F_r36 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 3)]
private noncomputable def I_r36 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4584121411994), (4584121411996, 4584121411999), (4584121412001, 4584121412012), (4584121412016, 4584121412017), (4584121412019, 4584121412022), (4584121412024, 4584121412025), (5021330916615, 5021330916616), (5021330916618, 5021330916621), (5021330916623, 5021330916624), (5021330916628, 5021330916639), (5021330916641, 5021330916644), (5021330916646, 9605452328609), (9605452328611, 9605452328614), (9605452328616, 9605452328627), (9605452328631, 9605452328632), (9605452328634, 9605452328637), (9605452328639, 9605452328640)]
private noncomputable def V_r36 : PLift (RootS F_r36 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 3)] I_r36 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w43 : PLift ((goW PATS 3 F_r36 (pp F_r36) (ps F_r36) 39 0 I_r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r36 39 0 3 :=
  (runS hP V_r36.down c_w43.down (by decide) (by decide))

private noncomputable def F_r37 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 4)]
private noncomputable def I_r37 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 169612676752238), (169612676752240, 169612676752243), (169612676752245, 169612676752256), (169612676752260, 169612676752261), (169612676752263, 169612676752266), (169612676752268, 169612676752269), (185789243914755, 185789243914756), (185789243914758, 185789243914761), (185789243914763, 185789243914764), (185789243914768, 185789243914779), (185789243914781, 185789243914784), (185789243914786, 355401920666993), (355401920666995, 355401920666998), (355401920667000, 355401920667011), (355401920667015, 355401920667016), (355401920667018, 355401920667021), (355401920667023, 355401920667024)]
private noncomputable def V_r37 : PLift (RootS F_r37 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 4)] I_r37 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w44 : PLift ((goW PATS 3 F_r37 (pp F_r37) (ps F_r37) 39 0 I_r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r37 39 0 3 :=
  (runS hP V_r37.down c_w44.down (by decide) (by decide))

private noncomputable def F_r38 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 5)]
private noncomputable def I_r38 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 6275669224341266), (6275669224341268, 6275669224341271), (6275669224341273, 6275669224341284), (6275669224341288, 6275669224341289), (6275669224341291, 6275669224341294), (6275669224341296, 6275669224341297), (6874202024845935, 6874202024845936), (6874202024845938, 6874202024845941), (6874202024845943, 6874202024845944), (6874202024845948, 6874202024845959), (6874202024845961, 6874202024845964), (6874202024845966, 13149871249187201), (13149871249187203, 13149871249187206), (13149871249187208, 13149871249187219), (13149871249187223, 13149871249187224), (13149871249187226, 13149871249187229), (13149871249187231, 13149871249187232)]
private noncomputable def V_r38 : PLift (RootS F_r38 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 5)] I_r38 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w45 : PLift ((goW PATS 3 F_r38 (pp F_r38) (ps F_r38) 39 0 I_r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r38 39 0 3 :=
  (runS hP V_r38.down c_w45.down (by decide) (by decide))

private noncomputable def F_r39 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 1)]
private noncomputable def I_r39 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 103652359520), (103652359522, 103652359525), (103652359527, 103652359538), (103652359542, 103652359543), (103652359545, 103652359548), (103652359550, 103652359551), (113704352385, 113704352386), (113704352388, 113704352391), (113704352393, 113704352394), (113704352398, 113704352409), (113704352411, 113704352414), (113704352416, 217356711905), (217356711907, 217356711910), (217356711912, 217356711923), (217356711927, 217356711928), (217356711930, 217356711933), (217356711935, 217356711936)]
private noncomputable def V_r39 : PLift (RootS F_r39 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 1)] I_r39 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w46 : PLift ((goW PATS 3 F_r39 (pp F_r39) (ps F_r39) 39 0 I_r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r39 39 0 3 :=
  (runS hP V_r39.down c_w46.down (by decide) (by decide))

private noncomputable def F_r40 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 2)]
private noncomputable def I_r40 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3840857216828), (3840857216830, 3840857216833), (3840857216835, 3840857216846), (3840857216850, 3840857216851), (3840857216853, 3840857216856), (3840857216858, 3840857216859), (4207061038245, 4207061038246), (4207061038248, 4207061038251), (4207061038253, 4207061038254), (4207061038258, 4207061038269), (4207061038271, 4207061038274), (4207061038276, 8047918255073), (8047918255075, 8047918255078), (8047918255080, 8047918255091), (8047918255095, 8047918255096), (8047918255098, 8047918255101), (8047918255103, 8047918255104)]
private noncomputable def V_r40 : PLift (RootS F_r40 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 2)] I_r40 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w47 : PLift ((goW PATS 3 F_r40 (pp F_r40) (ps F_r40) 39 0 I_r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r40 39 0 3 :=
  (runS hP V_r40.down c_w47.down (by decide) (by decide))

private noncomputable def F_r41 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 3)]
private noncomputable def I_r41 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 142117436937224), (142117436937226, 142117436937229), (142117436937231, 142117436937242), (142117436937246, 142117436937247), (142117436937249, 142117436937252), (142117436937254, 142117436937255), (155661258415065, 155661258415066), (155661258415068, 155661258415071), (155661258415073, 155661258415074), (155661258415078, 155661258415089), (155661258415091, 155661258415094), (155661258415096, 297778695352289), (297778695352291, 297778695352294), (297778695352296, 297778695352307), (297778695352311, 297778695352312), (297778695352314, 297778695352317), (297778695352319, 297778695352320)]
private noncomputable def V_r41 : PLift (RootS F_r41 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 3)] I_r41 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w48 : PLift ((goW PATS 3 F_r41 (pp F_r41) (ps F_r41) 39 0 I_r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r41 39 0 3 :=
  (runS hP V_r41.down c_w48.down (by decide) (by decide))

private noncomputable def F_r42 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 4)]
private noncomputable def I_r42 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 142117436937224), (142117436937226, 142117436937229), (142117436937231, 142117436937242), (142117436937246, 142117436937247), (142117436937249, 142117436937252), (142117436937254, 142117436937255), (155661258415065, 155661258415066), (155661258415068, 155661258415071), (155661258415073, 155661258415074), (155661258415078, 155661258415089), (155661258415091, 155661258415094), (155661258415096, 297778695352289), (297778695352291, 297778695352294), (297778695352296, 297778695352307), (297778695352311, 297778695352312), (297778695352314, 297778695352317), (297778695352319, 297778695352320)]
private noncomputable def V_r42 : PLift (RootS F_r42 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 3)] I_r42 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w49 : PLift ((goW PATS 3 F_r42 (pp F_r42) (ps F_r42) 39 0 I_r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r42 39 0 3 :=
  (runS hP V_r42.down c_w49.down (by decide) (by decide))

private noncomputable def F_r43 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 4), (37, 1)]
private noncomputable def I_r43 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3213230206754), (3213230206756, 3213230206759), (3213230206761, 3213230206772), (3213230206776, 3213230206777), (3213230206779, 3213230206782), (3213230206784, 3213230206785), (3524834923935, 3524834923936), (3524834923938, 3524834923941), (3524834923943, 3524834923944), (3524834923948, 3524834923959), (3524834923961, 3524834923964), (3524834923966, 6738065130689), (6738065130691, 6738065130694), (6738065130696, 6738065130707), (6738065130711, 6738065130712), (6738065130714, 6738065130717), (6738065130719, 6738065130720)]
private noncomputable def V_r43 : PLift (RootS F_r43 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 4), (37, 1)] I_r43 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w50 : PLift ((goW PATS 3 F_r43 (pp F_r43) (ps F_r43) 39 0 I_r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r43 39 0 3 :=
  (runS hP V_r43.down c_w50.down (by decide) (by decide))

private noncomputable def F_r44 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 4), (37, 2)]
private noncomputable def I_r44 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 119066835154454), (119066835154456, 119066835154459), (119066835154461, 119066835154472), (119066835154476, 119066835154477), (119066835154479, 119066835154482), (119066835154484, 119066835154485), (130418892185595, 130418892185596), (130418892185598, 130418892185601), (130418892185603, 130418892185604), (130418892185608, 130418892185619), (130418892185621, 130418892185624), (130418892185626, 249485727340049), (249485727340051, 249485727340054), (249485727340056, 249485727340067), (249485727340071, 249485727340072), (249485727340074, 249485727340077), (249485727340079, 249485727340080)]
private noncomputable def V_r44 : PLift (RootS F_r44 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 4), (37, 2)] I_r44 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w51 : PLift ((goW PATS 3 F_r44 (pp F_r44) (ps F_r44) 39 0 I_r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r44 39 0 3 :=
  (runS hP V_r44.down c_w51.down (by decide) (by decide))

private noncomputable def F_r45 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 4), (37, 3)]
private noncomputable def I_r45 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 142117436937224), (142117436937226, 142117436937229), (142117436937231, 142117436937242), (142117436937246, 142117436937247), (142117436937249, 142117436937252), (142117436937254, 142117436937255), (155661258415065, 155661258415066), (155661258415068, 155661258415071), (155661258415073, 155661258415074), (155661258415078, 155661258415089), (155661258415091, 155661258415094), (155661258415096, 297778695352289), (297778695352291, 297778695352294), (297778695352296, 297778695352307), (297778695352311, 297778695352312), (297778695352314, 297778695352317), (297778695352319, 297778695352320)]
private noncomputable def V_r45 : PLift (RootS F_r45 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 3)] I_r45 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w52 : PLift ((goW PATS 3 F_r45 (pp F_r45) (ps F_r45) 39 0 I_r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r45 39 0 3 :=
  (runS hP V_r45.down c_w52.down (by decide) (by decide))

private noncomputable def F_r46 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 5), (37, 1)]
private noncomputable def I_r46 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 99610143471008), (99610143471010, 99610143471013), (99610143471015, 99610143471026), (99610143471030, 99610143471031), (99610143471033, 99610143471036), (99610143471038, 99610143471039), (109269882641985, 109269882641986), (109269882641988, 109269882641991), (109269882641993, 109269882641994), (109269882641998, 109269882642009), (109269882642011, 109269882642014), (109269882642016, 208880026112993), (208880026112995, 208880026112998), (208880026113000, 208880026113011), (208880026113015, 208880026113016), (208880026113018, 208880026113021), (208880026113023, 208880026113024)]
private noncomputable def V_r46 : PLift (RootS F_r46 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 5), (37, 1)] I_r46 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w53 : PLift ((goW PATS 3 F_r46 (pp F_r46) (ps F_r46) 39 0 I_r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r46 39 0 3 :=
  (runS hP V_r46.down c_w53.down (by decide) (by decide))

private noncomputable def F_r47 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 5), (37, 2)]
private noncomputable def I_r47 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3691072151220860), (3691072151220862, 3691072151220865), (3691072151220867, 3691072151220878), (3691072151220882, 3691072151220883), (3691072151220885, 3691072151220888), (3691072151220890, 3691072151220891), (4042985657753445, 4042985657753446), (4042985657753448, 4042985657753451), (4042985657753453, 4042985657753454), (4042985657753458, 4042985657753469), (4042985657753471, 4042985657753474), (4042985657753476, 7734057808974305), (7734057808974307, 7734057808974310), (7734057808974312, 7734057808974323), (7734057808974327, 7734057808974328), (7734057808974330, 7734057808974333), (7734057808974335, 7734057808974336)]
private noncomputable def V_r47 : PLift (RootS F_r47 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 5), (37, 2)] I_r47 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w54 : PLift ((goW PATS 3 F_r47 (pp F_r47) (ps F_r47) 39 0 I_r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r47 39 0 3 :=
  (runS hP V_r47.down c_w54.down (by decide) (by decide))

private noncomputable def F_r48 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 6), (37, 1)]
private noncomputable def I_r48 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3087914454662882), (3087914454662884, 3087914454662887), (3087914454662889, 3087914454662900), (3087914454662904, 3087914454662905), (3087914454662907, 3087914454662910), (3087914454662912, 3087914454662913), (3387366361901535, 3387366361901536), (3387366361901538, 3387366361901541), (3387366361901543, 3387366361901544), (3387366361901548, 3387366361901559), (3387366361901561, 3387366361901564), (3387366361901566, 6475280816564417), (6475280816564419, 6475280816564422), (6475280816564424, 6475280816564435), (6475280816564439, 6475280816564440), (6475280816564442, 6475280816564445), (6475280816564447, 6475280816564448)]
private noncomputable def V_r48 : PLift (RootS F_r48 [(3, 1), (5, 1), (13, 1), (23, 2), (31, 6), (37, 1)] I_r48 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w55 : PLift ((goW PATS 3 F_r48 (pp F_r48) (ps F_r48) 39 0 I_r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r48 39 0 3 :=
  (runS hP V_r48.down c_w55.down (by decide) (by decide))

private noncomputable def F_r49 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r49 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2475754634), (2475754636, 2475754639), (2475754641, 2475754652), (2475754656, 2475754657), (2475754659, 2475754662), (2475754664, 2475754665), (2721332055, 2721332056), (2721332058, 2721332061), (2721332063, 2721332064), (2721332068, 2721332079), (2721332081, 2721332084), (2721332086, 5197086689), (5197086691, 5197086694), (5197086696, 5197086707), (5197086711, 5197086712), (5197086714, 5197086717), (5197086719, 5197086720)]
private noncomputable def V_r49 : PLift (RootS F_r49 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 1)] I_r49 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w56 : PLift ((goW PATS 3 F_r49 (pp F_r49) (ps F_r49) 39 43 I_r49 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w57 : PLift ((goW PATS 3 F_r49 (pp F_r49) (ps F_r49) 43 0 I_r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r49 39 0 3 :=
  (ext_split (runS hP V_r49.down c_w56.down (by decide) (by decide)) (runS hP V_r49.down c_w57.down (by decide) (by decide)))

private noncomputable def F_r50 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 2)]
private noncomputable def I_r50 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 91739688014), (91739688016, 91739688019), (91739688021, 91739688032), (91739688036, 91739688037), (91739688039, 91739688042), (91739688044, 91739688045), (100689286035, 100689286036), (100689286038, 100689286041), (100689286043, 100689286044), (100689286048, 100689286059), (100689286061, 100689286064), (100689286066, 192428974049), (192428974051, 192428974054), (192428974056, 192428974067), (192428974071, 192428974072), (192428974074, 192428974077), (192428974079, 192428974080)]
private noncomputable def V_r50 : PLift (RootS F_r50 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 2)] I_r50 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w58 : PLift ((goW PATS 3 F_r50 (pp F_r50) (ps F_r50) 39 0 I_r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r50 39 0 3 :=
  (runS hP V_r50.down c_w58.down (by decide) (by decide))

private noncomputable def F_r51 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 3)]
private noncomputable def I_r51 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3394505223074), (3394505223076, 3394505223079), (3394505223081, 3394505223092), (3394505223096, 3394505223097), (3394505223099, 3394505223102), (3394505223104, 3394505223105), (3725503583295, 3725503583296), (3725503583298, 3725503583301), (3725503583303, 3725503583304), (3725503583308, 3725503583319), (3725503583321, 3725503583324), (3725503583326, 7120008806369), (7120008806371, 7120008806374), (7120008806376, 7120008806387), (7120008806391, 7120008806392), (7120008806394, 7120008806397), (7120008806399, 7120008806400)]
private noncomputable def V_r51 : PLift (RootS F_r51 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 3)] I_r51 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w59 : PLift ((goW PATS 3 F_r51 (pp F_r51) (ps F_r51) 39 0 I_r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r51 39 0 3 :=
  (runS hP V_r51.down c_w59.down (by decide) (by decide))

private noncomputable def F_r52 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 4)]
private noncomputable def I_r52 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 125596830020294), (125596830020296, 125596830020299), (125596830020301, 125596830020312), (125596830020316, 125596830020317), (125596830020319, 125596830020322), (125596830020324, 125596830020325), (137843632581915, 137843632581916), (137843632581918, 137843632581921), (137843632581923, 137843632581924), (137843632581928, 137843632581939), (137843632581941, 137843632581944), (137843632581946, 263440462602209), (263440462602211, 263440462602214), (263440462602216, 263440462602227), (263440462602231, 263440462602232), (263440462602234, 263440462602237), (263440462602239, 263440462602240)]
private noncomputable def V_r52 : PLift (RootS F_r52 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 4)] I_r52 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w60 : PLift ((goW PATS 3 F_r52 (pp F_r52) (ps F_r52) 39 0 I_r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r52 39 0 3 :=
  (runS hP V_r52.down c_w60.down (by decide) (by decide))

private noncomputable def F_r53 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 5)]
private noncomputable def I_r53 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4647082847517434), (4647082847517436, 4647082847517439), (4647082847517441, 4647082847517452), (4647082847517456, 4647082847517457), (4647082847517459, 4647082847517462), (4647082847517464, 4647082847517465), (5100214405530855, 5100214405530856), (5100214405530858, 5100214405530861), (5100214405530863, 5100214405530864), (5100214405530868, 5100214405530879), (5100214405530881, 5100214405530884), (5100214405530886, 9747297253048289), (9747297253048291, 9747297253048294), (9747297253048296, 9747297253048307), (9747297253048311, 9747297253048312), (9747297253048314, 9747297253048317), (9747297253048319, 9747297253048320)]
private noncomputable def V_r53 : PLift (RootS F_r53 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 5)] I_r53 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w61 : PLift ((goW PATS 3 F_r53 (pp F_r53) (ps F_r53) 39 0 I_r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r53 39 0 3 :=
  (runS hP V_r53.down c_w61.down (by decide) (by decide))

private noncomputable def F_r54 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 1)]
private noncomputable def I_r54 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 76910803544), (76910803546, 76910803549), (76910803551, 76910803562), (76910803566, 76910803567), (76910803569, 76910803572), (76910803574, 76910803575), (84361293705, 84361293706), (84361293708, 84361293711), (84361293713, 84361293714), (84361293718, 84361293729), (84361293731, 84361293734), (84361293736, 161272097249), (161272097251, 161272097254), (161272097256, 161272097267), (161272097271, 161272097272), (161272097274, 161272097277), (161272097279, 161272097280)]
private noncomputable def V_r54 : PLift (RootS F_r54 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 1)] I_r54 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w62 : PLift ((goW PATS 3 F_r54 (pp F_r54) (ps F_r54) 39 0 I_r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r54 39 0 3 :=
  (runS hP V_r54.down c_w62.down (by decide) (by decide))

private noncomputable def F_r55 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 2)]
private noncomputable def I_r55 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2849943734804), (2849943734806, 2849943734809), (2849943734811, 2849943734822), (2849943734826, 2849943734827), (2849943734829, 2849943734832), (2849943734834, 2849943734835), (3121367867085, 3121367867086), (3121367867088, 3121367867091), (3121367867093, 3121367867094), (3121367867098, 3121367867109), (3121367867111, 3121367867114), (3121367867116, 5971311601889), (5971311601891, 5971311601894), (5971311601896, 5971311601907), (5971311601911, 5971311601912), (5971311601914, 5971311601917), (5971311601919, 5971311601920)]
private noncomputable def V_r55 : PLift (RootS F_r55 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 2)] I_r55 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w63 : PLift ((goW PATS 3 F_r55 (pp F_r55) (ps F_r55) 39 0 I_r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r55 39 0 3 :=
  (runS hP V_r55.down c_w63.down (by decide) (by decide))

private noncomputable def F_r56 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 3)]
private noncomputable def I_r56 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 105452162191424), (105452162191426, 105452162191429), (105452162191431, 105452162191442), (105452162191446, 105452162191447), (105452162191449, 105452162191452), (105452162191454, 105452162191455), (115490611082145, 115490611082146), (115490611082148, 115490611082151), (115490611082153, 115490611082154), (115490611082158, 115490611082169), (115490611082171, 115490611082174), (115490611082176, 220942773273569), (220942773273571, 220942773273574), (220942773273576, 220942773273587), (220942773273591, 220942773273592), (220942773273594, 220942773273597), (220942773273599, 220942773273600)]
private noncomputable def V_r56 : PLift (RootS F_r56 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 3)] I_r56 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w64 : PLift ((goW PATS 3 F_r56 (pp F_r56) (ps F_r56) 39 0 I_r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r56 39 0 3 :=
  (runS hP V_r56.down c_w64.down (by decide) (by decide))

private noncomputable def F_r57 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 4)]
private noncomputable def I_r57 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 105452162191424), (105452162191426, 105452162191429), (105452162191431, 105452162191442), (105452162191446, 105452162191447), (105452162191449, 105452162191452), (105452162191454, 105452162191455), (115490611082145, 115490611082146), (115490611082148, 115490611082151), (115490611082153, 115490611082154), (115490611082158, 115490611082169), (115490611082171, 115490611082174), (115490611082176, 220942773273569), (220942773273571, 220942773273574), (220942773273576, 220942773273587), (220942773273591, 220942773273592), (220942773273594, 220942773273597), (220942773273599, 220942773273600)]
private noncomputable def V_r57 : PLift (RootS F_r57 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 3)] I_r57 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w65 : PLift ((goW PATS 3 F_r57 (pp F_r57) (ps F_r57) 39 0 I_r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r57 39 0 3 :=
  (runS hP V_r57.down c_w65.down (by decide) (by decide))

private noncomputable def F_r58 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 1)]
private noncomputable def I_r58 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2384397319754), (2384397319756, 2384397319759), (2384397319761, 2384397319772), (2384397319776, 2384397319777), (2384397319779, 2384397319782), (2384397319784, 2384397319785), (2615200104855, 2615200104856), (2615200104858, 2615200104861), (2615200104863, 2615200104864), (2615200104868, 2615200104879), (2615200104881, 2615200104884), (2615200104886, 4999597424609), (4999597424611, 4999597424614), (4999597424616, 4999597424627), (4999597424631, 4999597424632), (4999597424634, 4999597424637), (4999597424639, 4999597424640)]
private noncomputable def V_r58 : PLift (RootS F_r58 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 1)] I_r58 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w66 : PLift ((goW PATS 3 F_r58 (pp F_r58) (ps F_r58) 39 0 I_r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r58 39 0 3 :=
  (runS hP V_r58.down c_w66.down (by decide) (by decide))

private noncomputable def F_r59 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 2)]
private noncomputable def I_r59 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 88354269185294), (88354269185296, 88354269185299), (88354269185301, 88354269185312), (88354269185316, 88354269185317), (88354269185319, 88354269185322), (88354269185324, 88354269185325), (96762403879635, 96762403879636), (96762403879638, 96762403879641), (96762403879643, 96762403879644), (96762403879648, 96762403879659), (96762403879661, 96762403879664), (96762403879666, 185116673064929), (185116673064931, 185116673064934), (185116673064936, 185116673064947), (185116673064951, 185116673064952), (185116673064954, 185116673064957), (185116673064959, 185116673064960)]
private noncomputable def V_r59 : PLift (RootS F_r59 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 2)] I_r59 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w67 : PLift ((goW PATS 3 F_r59 (pp F_r59) (ps F_r59) 39 0 I_r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r59 39 0 3 :=
  (runS hP V_r59.down c_w67.down (by decide) (by decide))

private noncomputable def F_r60 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 3)]
private noncomputable def I_r60 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 88354269185294), (88354269185296, 88354269185299), (88354269185301, 88354269185312), (88354269185316, 88354269185317), (88354269185319, 88354269185322), (88354269185324, 88354269185325), (96762403879635, 96762403879636), (96762403879638, 96762403879641), (96762403879643, 96762403879644), (96762403879648, 96762403879659), (96762403879661, 96762403879664), (96762403879666, 185116673064929), (185116673064931, 185116673064934), (185116673064936, 185116673064947), (185116673064951, 185116673064952), (185116673064954, 185116673064957), (185116673064959, 185116673064960)]
private noncomputable def V_r60 : PLift (RootS F_r60 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 2)] I_r60 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w68 : PLift ((goW PATS 3 F_r60 (pp F_r60) (ps F_r60) 39 0 I_r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r60 39 0 3 :=
  (runS hP V_r60.down c_w68.down (by decide) (by decide))

private noncomputable def F_r61 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 4), (37, 1)]
private noncomputable def I_r61 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 73916479322264), (73916479322266, 73916479322269), (73916479322271, 73916479322282), (73916479322286, 73916479322287), (73916479322289, 73916479322292), (73916479322294, 73916479322295), (81071203250505, 81071203250506), (81071203250508, 81071203250511), (81071203250513, 81071203250514), (81071203250518, 81071203250529), (81071203250531, 81071203250534), (81071203250536, 154987682572769), (154987682572771, 154987682572774), (154987682572776, 154987682572787), (154987682572791, 154987682572792), (154987682572794, 154987682572797), (154987682572799, 154987682572800)]
private noncomputable def V_r61 : PLift (RootS F_r61 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 4), (37, 1)] I_r61 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w69 : PLift ((goW PATS 3 F_r61 (pp F_r61) (ps F_r61) 39 0 I_r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r61 39 0 3 :=
  (runS hP V_r61.down c_w69.down (by decide) (by decide))

private noncomputable def F_r62 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 4), (37, 2)]
private noncomputable def I_r62 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 88354269185294), (88354269185296, 88354269185299), (88354269185301, 88354269185312), (88354269185316, 88354269185317), (88354269185319, 88354269185322), (88354269185324, 88354269185325), (96762403879635, 96762403879636), (96762403879638, 96762403879641), (96762403879643, 96762403879644), (96762403879648, 96762403879659), (96762403879661, 96762403879664), (96762403879666, 185116673064929), (185116673064931, 185116673064934), (185116673064936, 185116673064947), (185116673064951, 185116673064952), (185116673064954, 185116673064957), (185116673064959, 185116673064960)]
private noncomputable def V_r62 : PLift (RootS F_r62 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 2)] I_r62 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w70 : PLift ((goW PATS 3 F_r62 (pp F_r62) (ps F_r62) 39 0 I_r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r62 39 0 3 :=
  (runS hP V_r62.down c_w70.down (by decide) (by decide))

private noncomputable def F_r63 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 5), (37, 1)]
private noncomputable def I_r63 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2291411021400074), (2291411021400076, 2291411021400079), (2291411021400081, 2291411021400092), (2291411021400096, 2291411021400097), (2291411021400099, 2291411021400102), (2291411021400104, 2291411021400105), (2513207300765655, 2513207300765656), (2513207300765658, 2513207300765661), (2513207300765663, 2513207300765664), (2513207300765668, 2513207300765679), (2513207300765681, 2513207300765684), (2513207300765686, 4804618322165729), (4804618322165731, 4804618322165734), (4804618322165736, 4804618322165747), (4804618322165751, 4804618322165752), (4804618322165754, 4804618322165757), (4804618322165759, 4804618322165760)]
private noncomputable def V_r63 : PLift (RootS F_r63 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 5), (37, 1)] I_r63 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w71 : PLift ((goW PATS 3 F_r63 (pp F_r63) (ps F_r63) 39 0 I_r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r63 39 0 3 :=
  (runS hP V_r63.down c_w71.down (by decide) (by decide))

private noncomputable def F_r64 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 1)]
private noncomputable def I_r64 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 56942765840), (56942765842, 56942765845), (56942765847, 56942765858), (56942765862, 56942765863), (56942765865, 56942765868), (56942765870, 56942765871), (62590637265, 62590637266), (62590637268, 62590637271), (62590637273, 62590637274), (62590637278, 62590637289), (62590637291, 62590637294), (62590637296, 119533403105), (119533403107, 119533403110), (119533403112, 119533403123), (119533403127, 119533403128), (119533403130, 119533403133), (119533403135, 119533403136)]
private noncomputable def V_r64 : PLift (RootS F_r64 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 1)] I_r64 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w72 : PLift ((goW PATS 3 F_r64 (pp F_r64) (ps F_r64) 39 0 I_r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r64 39 0 3 :=
  (runS hP V_r64.down c_w72.down (by decide) (by decide))

private noncomputable def F_r65 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 2)]
private noncomputable def I_r65 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2110027953068), (2110027953070, 2110027953073), (2110027953075, 2110027953086), (2110027953090, 2110027953091), (2110027953093, 2110027953096), (2110027953098, 2110027953099), (2315853578805, 2315853578806), (2315853578808, 2315853578811), (2315853578813, 2315853578814), (2315853578818, 2315853578829), (2315853578831, 2315853578834), (2315853578836, 4425881531873), (4425881531875, 4425881531878), (4425881531880, 4425881531891), (4425881531895, 4425881531896), (4425881531898, 4425881531901), (4425881531903, 4425881531904)]
private noncomputable def V_r65 : PLift (RootS F_r65 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 2)] I_r65 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w73 : PLift ((goW PATS 3 F_r65 (pp F_r65) (ps F_r65) 39 0 I_r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r65 39 0 3 :=
  (runS hP V_r65.down c_w73.down (by decide) (by decide))

private noncomputable def F_r66 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 3)]
private noncomputable def I_r66 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 78074179880504), (78074179880506, 78074179880509), (78074179880511, 78074179880522), (78074179880526, 78074179880527), (78074179880529, 78074179880532), (78074179880534, 78074179880535), (85686582415785, 85686582415786), (85686582415788, 85686582415791), (85686582415793, 85686582415794), (85686582415798, 85686582415809), (85686582415811, 85686582415814), (85686582415816, 163760762296289), (163760762296291, 163760762296294), (163760762296296, 163760762296307), (163760762296311, 163760762296312), (163760762296314, 163760762296317), (163760762296319, 163760762296320)]
private noncomputable def V_r66 : PLift (RootS F_r66 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 3)] I_r66 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w74 : PLift ((goW PATS 3 F_r66 (pp F_r66) (ps F_r66) 39 0 I_r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r66 39 0 3 :=
  (runS hP V_r66.down c_w74.down (by decide) (by decide))

private noncomputable def F_r67 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 4)]
private noncomputable def I_r67 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2888747801195636), (2888747801195638, 2888747801195641), (2888747801195643, 2888747801195654), (2888747801195658, 2888747801195659), (2888747801195661, 2888747801195664), (2888747801195666, 2888747801195667), (3170403549384045, 3170403549384046), (3170403549384048, 3170403549384051), (3170403549384053, 3170403549384054), (3170403549384058, 3170403549384069), (3170403549384071, 3170403549384074), (3170403549384076, 6059151350579681), (6059151350579683, 6059151350579686), (6059151350579688, 6059151350579699), (6059151350579703, 6059151350579704), (6059151350579706, 6059151350579709), (6059151350579711, 6059151350579712)]
private noncomputable def V_r67 : PLift (RootS F_r67 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 4)] I_r67 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w75 : PLift ((goW PATS 3 F_r67 (pp F_r67) (ps F_r67) 39 0 I_r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r67 39 0 3 :=
  (runS hP V_r67.down c_w75.down (by decide) (by decide))

private noncomputable def F_r68 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 2), (37, 1)]
private noncomputable def I_r68 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1768961160818), (1768961160820, 1768961160823), (1768961160825, 1768961160836), (1768961160840, 1768961160841), (1768961160843, 1768961160846), (1768961160848, 1768961160849), (1940309755215, 1940309755216), (1940309755218, 1940309755221), (1940309755223, 1940309755224), (1940309755228, 1940309755239), (1940309755241, 1940309755244), (1940309755246, 3709270916033), (3709270916035, 3709270916038), (3709270916040, 3709270916051), (3709270916055, 3709270916056), (3709270916058, 3709270916061), (3709270916063, 3709270916064)]
private noncomputable def V_r68 : PLift (RootS F_r68 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 2), (37, 1)] I_r68 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w76 : PLift ((goW PATS 3 F_r68 (pp F_r68) (ps F_r68) 39 0 I_r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r68 39 0 3 :=
  (runS hP V_r68.down c_w76.down (by decide) (by decide))

private noncomputable def F_r69 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 2), (37, 2)]
private noncomputable def I_r69 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 65549175343910), (65549175343912, 65549175343915), (65549175343917, 65549175343928), (65549175343932, 65549175343933), (65549175343935, 65549175343938), (65549175343940, 65549175343941), (71791460942955, 71791460942956), (71791460942958, 71791460942961), (71791460942963, 71791460942964), (71791460942968, 71791460942979), (71791460942981, 71791460942984), (71791460942986, 137340636286865), (137340636286867, 137340636286870), (137340636286872, 137340636286883), (137340636286887, 137340636286888), (137340636286890, 137340636286893), (137340636286895, 137340636286896)]
private noncomputable def V_r69 : PLift (RootS F_r69 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 2), (37, 2)] I_r69 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w77 : PLift ((goW PATS 3 F_r69 (pp F_r69) (ps F_r69) 39 0 I_r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r69 39 0 3 :=
  (runS hP V_r69.down c_w77.down (by decide) (by decide))

private noncomputable def F_r70 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 2), (37, 3)]
private noncomputable def I_r70 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 105452162191424), (105452162191426, 105452162191429), (105452162191431, 105452162191442), (105452162191446, 105452162191447), (105452162191449, 105452162191452), (105452162191454, 105452162191455), (115490611082145, 115490611082146), (115490611082148, 115490611082151), (115490611082153, 115490611082154), (115490611082158, 115490611082169), (115490611082171, 115490611082174), (115490611082176, 220942773273569), (220942773273571, 220942773273574), (220942773273576, 220942773273587), (220942773273591, 220942773273592), (220942773273594, 220942773273597), (220942773273599, 220942773273600)]
private noncomputable def V_r70 : PLift (RootS F_r70 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 3)] I_r70 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w78 : PLift ((goW PATS 3 F_r70 (pp F_r70) (ps F_r70) 39 0 I_r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r70 39 0 3 :=
  (runS hP V_r70.down c_w78.down (by decide) (by decide))

private noncomputable def F_r71 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 3), (37, 1)]
private noncomputable def I_r71 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 54841531405136), (54841531405138, 54841531405141), (54841531405143, 54841531405154), (54841531405158, 54841531405159), (54841531405161, 54841531405164), (54841531405166, 54841531405167), (60149602411665, 60149602411666), (60149602411668, 60149602411671), (60149602411673, 60149602411674), (60149602411678, 60149602411689), (60149602411691, 60149602411694), (60149602411696, 114991133816801), (114991133816803, 114991133816806), (114991133816808, 114991133816819), (114991133816823, 114991133816824), (114991133816826, 114991133816829), (114991133816831, 114991133816832)]
private noncomputable def V_r71 : PLift (RootS F_r71 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 3), (37, 1)] I_r71 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w79 : PLift ((goW PATS 3 F_r71 (pp F_r71) (ps F_r71) 39 0 I_r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r71 39 0 3 :=
  (runS hP V_r71.down c_w79.down (by decide) (by decide))

private noncomputable def F_r72 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 3), (37, 2)]
private noncomputable def I_r72 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 88354269185294), (88354269185296, 88354269185299), (88354269185301, 88354269185312), (88354269185316, 88354269185317), (88354269185319, 88354269185322), (88354269185324, 88354269185325), (96762403879635, 96762403879636), (96762403879638, 96762403879641), (96762403879643, 96762403879644), (96762403879648, 96762403879659), (96762403879661, 96762403879664), (96762403879666, 185116673064929), (185116673064931, 185116673064934), (185116673064936, 185116673064947), (185116673064951, 185116673064952), (185116673064954, 185116673064957), (185116673064959, 185116673064960)]
private noncomputable def V_r72 : PLift (RootS F_r72 [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 2)] I_r72 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w80 : PLift ((goW PATS 3 F_r72 (pp F_r72) (ps F_r72) 39 0 I_r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r72 39 0 3 :=
  (runS hP V_r72.down c_w80.down (by decide) (by decide))

private noncomputable def F_r73 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 4), (37, 1)]
private noncomputable def I_r73 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1700091208978994), (1700091208978996, 1700091208978999), (1700091208979001, 1700091208979012), (1700091208979016, 1700091208979017), (1700091208979019, 1700091208979022), (1700091208979024, 1700091208979025), (1864637674761615, 1864637674761616), (1864637674761618, 1864637674761621), (1864637674761623, 1864637674761624), (1864637674761628, 1864637674761639), (1864637674761641, 1864637674761644), (1864637674761646, 3564728883740609), (3564728883740611, 3564728883740614), (3564728883740616, 3564728883740627), (3564728883740631, 3564728883740632), (3564728883740634, 3564728883740637), (3564728883740639, 3564728883740640)]
private noncomputable def V_r73 : PLift (RootS F_r73 [(3, 1), (5, 1), (13, 1), (23, 4), (31, 4), (37, 1)] I_r73 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w81 : PLift ((goW PATS 3 F_r73 (pp F_r73) (ps F_r73) 39 0 I_r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r73 39 0 3 :=
  (runS hP V_r73.down c_w81.down (by decide) (by decide))

private noncomputable def F_r74 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 1)]
private noncomputable def I_r74 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1309684023578), (1309684023580, 1309684023583), (1309684023585, 1309684023596), (1309684023600, 1309684023601), (1309684023603, 1309684023606), (1309684023608, 1309684023609), (1439584657095, 1439584657096), (1439584657098, 1439584657101), (1439584657103, 1439584657104), (1439584657108, 1439584657119), (1439584657121, 1439584657124), (1439584657126, 2749268680673), (2749268680675, 2749268680678), (2749268680680, 2749268680691), (2749268680695, 2749268680696), (2749268680698, 2749268680701), (2749268680703, 2749268680704)]
private noncomputable def V_r74 : PLift (RootS F_r74 [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 1)] I_r74 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w82 : PLift ((goW PATS 3 F_r74 (pp F_r74) (ps F_r74) 39 0 I_r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r74 39 0 3 :=
  (runS hP V_r74.down c_w82.down (by decide) (by decide))

private noncomputable def F_r75 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 2)]
private noncomputable def I_r75 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 48530658049310), (48530658049312, 48530658049315), (48530658049317, 48530658049328), (48530658049332, 48530658049333), (48530658049335, 48530658049338), (48530658049340, 48530658049341), (53264632312515, 53264632312516), (53264632312518, 53264632312521), (53264632312523, 53264632312524), (53264632312528, 53264632312539), (53264632312541, 53264632312544), (53264632312546, 101795290361825), (101795290361827, 101795290361830), (101795290361832, 101795290361843), (101795290361847, 101795290361848), (101795290361850, 101795290361853), (101795290361855, 101795290361856)]
private noncomputable def V_r75 : PLift (RootS F_r75 [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 2)] I_r75 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w83 : PLift ((goW PATS 3 F_r75 (pp F_r75) (ps F_r75) 39 0 I_r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r75 39 0 3 :=
  (runS hP V_r75.down c_w83.down (by decide) (by decide))

private noncomputable def F_r76 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 3)]
private noncomputable def I_r76 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1795706697001394), (1795706697001396, 1795706697001399), (1795706697001401, 1795706697001412), (1795706697001416, 1795706697001417), (1795706697001419, 1795706697001422), (1795706697001424, 1795706697001425), (1970791395563055, 1970791395563056), (1970791395563058, 1970791395563061), (1970791395563063, 1970791395563064), (1970791395563068, 1970791395563079), (1970791395563081, 1970791395563084), (1970791395563086, 3766498092564449), (3766498092564451, 3766498092564454), (3766498092564456, 3766498092564467), (3766498092564471, 3766498092564472), (3766498092564474, 3766498092564477), (3766498092564479, 3766498092564480)]
private noncomputable def V_r76 : PLift (RootS F_r76 [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 3)] I_r76 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w84 : PLift ((goW PATS 3 F_r76 (pp F_r76) (ps F_r76) 39 0 I_r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r76 39 0 3 :=
  (runS hP V_r76.down c_w84.down (by decide) (by decide))

private noncomputable def F_r77 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 2), (37, 1)]
private noncomputable def I_r77 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 40686119378120), (40686119378122, 40686119378125), (40686119378127, 40686119378138), (40686119378142, 40686119378143), (40686119378145, 40686119378148), (40686119378150, 40686119378151), (44627124369945, 44627124369946), (44627124369948, 44627124369951), (44627124369953, 44627124369954), (44627124369958, 44627124369969), (44627124369971, 44627124369974), (44627124369976, 85313243748065), (85313243748067, 85313243748070), (85313243748072, 85313243748083), (85313243748087, 85313243748088), (85313243748090, 85313243748093), (85313243748095, 85313243748096)]
private noncomputable def V_r77 : PLift (RootS F_r77 [(3, 1), (5, 1), (13, 1), (23, 5), (31, 2), (37, 1)] I_r77 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w85 : PLift ((goW PATS 3 F_r77 (pp F_r77) (ps F_r77) 39 0 I_r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r77 39 0 3 :=
  (runS hP V_r77.down c_w85.down (by decide) (by decide))

private noncomputable def F_r78 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 2), (37, 2)]
private noncomputable def I_r78 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1507631502353348), (1507631502353350, 1507631502353353), (1507631502353355, 1507631502353366), (1507631502353370, 1507631502353371), (1507631502353373, 1507631502353376), (1507631502353378, 1507631502353379), (1651203601687965, 1651203601687966), (1651203601687968, 1651203601687971), (1651203601687973, 1651203601687974), (1651203601687978, 1651203601687989), (1651203601687991, 1651203601687994), (1651203601687996, 3158835104041313), (3158835104041315, 3158835104041318), (3158835104041320, 3158835104041331), (3158835104041335, 3158835104041336), (3158835104041338, 3158835104041341), (3158835104041343, 3158835104041344)]
private noncomputable def V_r78 : PLift (RootS F_r78 [(3, 1), (5, 1), (13, 1), (23, 5), (31, 2), (37, 2)] I_r78 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w86 : PLift ((goW PATS 3 F_r78 (pp F_r78) (ps F_r78) 39 0 I_r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r78 39 0 3 :=
  (runS hP V_r78.down c_w86.down (by decide) (by decide))

private noncomputable def F_r79 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 3), (37, 1)]
private noncomputable def I_r79 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1261355615368922), (1261355615368924, 1261355615368927), (1261355615368929, 1261355615368940), (1261355615368944, 1261355615368945), (1261355615368947, 1261355615368950), (1261355615368952, 1261355615368953), (1383440855468295, 1383440855468296), (1383440855468298, 1383440855468301), (1383440855468303, 1383440855468304), (1383440855468308, 1383440855468319), (1383440855468321, 1383440855468324), (1383440855468326, 2644796470837217), (2644796470837219, 2644796470837222), (2644796470837224, 2644796470837235), (2644796470837239, 2644796470837240), (2644796470837242, 2644796470837245), (2644796470837247, 2644796470837248)]
private noncomputable def V_r79 : PLift (RootS F_r79 [(3, 1), (5, 1), (13, 1), (23, 5), (31, 3), (37, 1)] I_r79 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w87 : PLift ((goW PATS 3 F_r79 (pp F_r79) (ps F_r79) 39 0 I_r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r79 39 0 3 :=
  (runS hP V_r79.down c_w87.down (by decide) (by decide))

private noncomputable def F_r80 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 6), (31, 1), (37, 1)]
private noncomputable def I_r80 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 30122732951552), (30122732951554, 30122732951557), (30122732951559, 30122732951570), (30122732951574, 30122732951575), (30122732951577, 30122732951580), (30122732951582, 30122732951583), (33110447113185, 33110447113186), (33110447113188, 33110447113191), (33110447113193, 33110447113194), (33110447113198, 33110447113209), (33110447113211, 33110447113214), (33110447113216, 63233180064737), (63233180064739, 63233180064742), (63233180064744, 63233180064755), (63233180064759, 63233180064760), (63233180064762, 63233180064765), (63233180064767, 63233180064768)]
private noncomputable def V_r80 : PLift (RootS F_r80 [(3, 1), (5, 1), (13, 1), (23, 6), (31, 1), (37, 1)] I_r80 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w88 : PLift ((goW PATS 3 F_r80 (pp F_r80) (ps F_r80) 39 0 I_r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r80 39 0 3 :=
  (runS hP V_r80.down c_w88.down (by decide) (by decide))

private noncomputable def F_r81 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 6), (31, 1), (37, 2)]
private noncomputable def I_r81 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1116205150262876), (1116205150262878, 1116205150262881), (1116205150262883, 1116205150262894), (1116205150262898, 1116205150262899), (1116205150262901, 1116205150262904), (1116205150262906, 1116205150262907), (1225086543187845, 1225086543187846), (1225086543187848, 1225086543187851), (1225086543187853, 1225086543187854), (1225086543187858, 1225086543187869), (1225086543187871, 1225086543187874), (1225086543187876, 2341291693450721), (2341291693450723, 2341291693450726), (2341291693450728, 2341291693450739), (2341291693450743, 2341291693450744), (2341291693450746, 2341291693450749), (2341291693450751, 2341291693450752)]
private noncomputable def V_r81 : PLift (RootS F_r81 [(3, 1), (5, 1), (13, 1), (23, 6), (31, 1), (37, 2)] I_r81 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w89 : PLift ((goW PATS 3 F_r81 (pp F_r81) (ps F_r81) 39 0 I_r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r81 39 0 3 :=
  (runS hP V_r81.down c_w89.down (by decide) (by decide))

private noncomputable def F_r82 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 6), (31, 2), (37, 1)]
private noncomputable def I_r82 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 935780758376066), (935780758376068, 935780758376071), (935780758376073, 935780758376084), (935780758376088, 935780758376089), (935780758376091, 935780758376094), (935780758376096, 935780758376097), (1026423860508735, 1026423860508736), (1026423860508738, 1026423860508741), (1026423860508743, 1026423860508744), (1026423860508748, 1026423860508759), (1026423860508761, 1026423860508764), (1026423860508766, 1962204618884801), (1962204618884803, 1962204618884806), (1962204618884808, 1962204618884819), (1962204618884823, 1962204618884824), (1962204618884826, 1962204618884829), (1962204618884831, 1962204618884832)]
private noncomputable def V_r82 : PLift (RootS F_r82 [(3, 1), (5, 1), (13, 1), (23, 6), (31, 2), (37, 1)] I_r82 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w90 : PLift ((goW PATS 3 F_r82 (pp F_r82) (ps F_r82) 39 0 I_r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r82 39 0 3 :=
  (runS hP V_r82.down c_w90.down (by decide) (by decide))

private noncomputable def F_r83 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (23, 7), (31, 1), (37, 1)]
private noncomputable def I_r83 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 692822858294954), (692822858294956, 692822858294959), (692822858294961, 692822858294972), (692822858294976, 692822858294977), (692822858294979, 692822858294982), (692822858294984, 692822858294985), (761540283603255, 761540283603256), (761540283603258, 761540283603261), (761540283603263, 761540283603264), (761540283603268, 761540283603279), (761540283603281, 761540283603284), (761540283603286, 1454363141898209), (1454363141898211, 1454363141898214), (1454363141898216, 1454363141898227), (1454363141898231, 1454363141898232), (1454363141898234, 1454363141898237), (1454363141898239, 1454363141898240)]
private noncomputable def V_r83 : PLift (RootS F_r83 [(3, 1), (5, 1), (13, 1), (23, 7), (31, 1), (37, 1)] I_r83 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w91 : PLift ((goW PATS 3 F_r83 (pp F_r83) (ps F_r83) 39 0 I_r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r83 39 0 3 :=
  (runS hP V_r83.down c_w91.down (by decide) (by decide))

private noncomputable def F_r84 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r84 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 61300262), (61300264, 61300267), (61300269, 61300280), (61300284, 61300285), (61300287, 61300290), (61300292, 61300293), (66875835, 66875836), (66875838, 66875841), (66875843, 66875844), (66875848, 66875859), (66875861, 66875864), (66875866, 128176097), (128176099, 128176102), (128176104, 128176115), (128176119, 128176120), (128176122, 128176125), (128176127, 128176128)]
private noncomputable def V_r84 : PLift (RootS F_r84 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 1)] I_r84 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w92 : PLift ((goW PATS 3 F_r84 (pp F_r84) (ps F_r84) 39 43 I_r84 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w93 : PLift ((goW PATS 3 F_r84 (pp F_r84) (ps F_r84) 43 0 I_r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r84 39 0 3 :=
  (ext_split (runS hP V_r84.down c_w92.down (by decide) (by decide)) (runS hP V_r84.down c_w93.down (by decide) (by decide)))

private noncomputable def F_r85 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r85 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2271483866), (2271483868, 2271483871), (2271483873, 2271483884), (2271483888, 2271483889), (2271483891, 2271483894), (2271483896, 2271483897), (2474405895, 2474405896), (2474405898, 2474405901), (2474405903, 2474405904), (2474405908, 2474405919), (2474405921, 2474405924), (2474405926, 4745889761), (4745889763, 4745889766), (4745889768, 4745889779), (4745889783, 4745889784), (4745889786, 4745889789), (4745889791, 4745889792)]
private noncomputable def V_r85 : PLift (RootS F_r85 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 2)] I_r85 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w94 : PLift ((goW PATS 3 F_r85 (pp F_r85) (ps F_r85) 39 43 I_r85 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w95 : PLift ((goW PATS 3 F_r85 (pp F_r85) (ps F_r85) 43 0 I_r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r85 39 0 3 :=
  (ext_split (runS hP V_r85.down c_w94.down (by decide) (by decide)) (runS hP V_r85.down c_w95.down (by decide) (by decide)))

private noncomputable def F_r86 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 3)]
private noncomputable def I_r86 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 84048277214), (84048277216, 84048277219), (84048277221, 84048277232), (84048277236, 84048277237), (84048277239, 84048277242), (84048277244, 84048277245), (91553018115, 91553018116), (91553018118, 91553018121), (91553018123, 91553018124), (91553018128, 91553018139), (91553018141, 91553018144), (91553018146, 175601295329), (175601295331, 175601295334), (175601295336, 175601295347), (175601295351, 175601295352), (175601295354, 175601295357), (175601295359, 175601295360)]
private noncomputable def V_r86 : PLift (RootS F_r86 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 3)] I_r86 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w96 : PLift ((goW PATS 3 F_r86 (pp F_r86) (ps F_r86) 39 0 I_r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r86 39 0 3 :=
  (runS hP V_r86.down c_w96.down (by decide) (by decide))

private noncomputable def F_r87 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 4)]
private noncomputable def I_r87 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3109789631090), (3109789631092, 3109789631095), (3109789631097, 3109789631108), (3109789631112, 3109789631113), (3109789631115, 3109789631118), (3109789631120, 3109789631121), (3387461670255, 3387461670256), (3387461670258, 3387461670261), (3387461670263, 3387461670264), (3387461670268, 3387461670279), (3387461670281, 3387461670284), (3387461670286, 6497251301345), (6497251301347, 6497251301350), (6497251301352, 6497251301363), (6497251301367, 6497251301368), (6497251301370, 6497251301373), (6497251301375, 6497251301376)]
private noncomputable def V_r87 : PLift (RootS F_r87 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 4)] I_r87 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w97 : PLift ((goW PATS 3 F_r87 (pp F_r87) (ps F_r87) 39 0 I_r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r87 39 0 3 :=
  (runS hP V_r87.down c_w97.down (by decide) (by decide))

private noncomputable def F_r88 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 5)]
private noncomputable def I_r88 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 115062219724502), (115062219724504, 115062219724507), (115062219724509, 115062219724520), (115062219724524, 115062219724525), (115062219724527, 115062219724530), (115062219724532, 115062219724533), (125336081799435, 125336081799436), (125336081799438, 125336081799441), (125336081799443, 125336081799444), (125336081799448, 125336081799459), (125336081799461, 125336081799464), (125336081799466, 240398301523937), (240398301523939, 240398301523942), (240398301523944, 240398301523955), (240398301523959, 240398301523960), (240398301523962, 240398301523965), (240398301523967, 240398301523968)]
private noncomputable def V_r88 : PLift (RootS F_r88 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 5)] I_r88 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w98 : PLift ((goW PATS 3 F_r88 (pp F_r88) (ps F_r88) 39 0 I_r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r88 39 0 3 :=
  (runS hP V_r88.down c_w98.down (by decide) (by decide))

private noncomputable def F_r89 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 6)]
private noncomputable def I_r89 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4257302133180746), (4257302133180748, 4257302133180751), (4257302133180753, 4257302133180764), (4257302133180768, 4257302133180769), (4257302133180771, 4257302133180774), (4257302133180776, 4257302133180777), (4637435026579095, 4637435026579096), (4637435026579098, 4637435026579101), (4637435026579103, 4637435026579104), (4637435026579108, 4637435026579119), (4637435026579121, 4637435026579124), (4637435026579126, 8894737159759841), (8894737159759843, 8894737159759846), (8894737159759848, 8894737159759859), (8894737159759863, 8894737159759864), (8894737159759866, 8894737159759869), (8894737159759871, 8894737159759872)]
private noncomputable def V_r89 : PLift (RootS F_r89 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 6)] I_r89 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w99 : PLift ((goW PATS 3 F_r89 (pp F_r89) (ps F_r89) 39 0 I_r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r89 39 0 3 :=
  (runS hP V_r89.down c_w99.down (by decide) (by decide))

private noncomputable def F_r90 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r90 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1904314556), (1904314558, 1904314561), (1904314563, 1904314574), (1904314578, 1904314579), (1904314581, 1904314584), (1904314586, 1904314587), (2073150885, 2073150886), (2073150888, 2073150891), (2073150893, 2073150894), (2073150898, 2073150909), (2073150911, 2073150914), (2073150916, 3977465441), (3977465443, 3977465446), (3977465448, 3977465459), (3977465463, 3977465464), (3977465466, 3977465469), (3977465471, 3977465472)]
private noncomputable def V_r90 : PLift (RootS F_r90 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 1)] I_r90 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w100 : PLift ((goW PATS 3 F_r90 (pp F_r90) (ps F_r90) 39 43 I_r90 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w101 : PLift ((goW PATS 3 F_r90 (pp F_r90) (ps F_r90) 43 0 I_r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r90 39 0 3 :=
  (ext_split (runS hP V_r90.down c_w100.down (by decide) (by decide)) (runS hP V_r90.down c_w101.down (by decide) (by decide)))

private noncomputable def F_r91 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 2)]
private noncomputable def I_r91 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 70564309832), (70564309834, 70564309837), (70564309839, 70564309850), (70564309854, 70564309855), (70564309857, 70564309860), (70564309862, 70564309863), (76706582745, 76706582746), (76706582748, 76706582751), (76706582753, 76706582754), (76706582758, 76706582769), (76706582771, 76706582774), (76706582776, 147270892577), (147270892579, 147270892582), (147270892584, 147270892595), (147270892599, 147270892600), (147270892602, 147270892605), (147270892607, 147270892608)]
private noncomputable def V_r91 : PLift (RootS F_r91 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 2)] I_r91 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w102 : PLift ((goW PATS 3 F_r91 (pp F_r91) (ps F_r91) 39 0 I_r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r91 39 0 3 :=
  (runS hP V_r91.down c_w102.down (by decide) (by decide))

private noncomputable def F_r92 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 3)]
private noncomputable def I_r92 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2610984135044), (2610984135046, 2610984135049), (2610984135051, 2610984135062), (2610984135066, 2610984135067), (2610984135069, 2610984135072), (2610984135074, 2610984135075), (2838143561565, 2838143561566), (2838143561568, 2838143561571), (2838143561573, 2838143561574), (2838143561578, 2838143561589), (2838143561591, 2838143561594), (2838143561596, 5449127696609), (5449127696611, 5449127696614), (5449127696616, 5449127696627), (5449127696631, 5449127696632), (5449127696634, 5449127696637), (5449127696639, 5449127696640)]
private noncomputable def V_r92 : PLift (RootS F_r92 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 3)] I_r92 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w103 : PLift ((goW PATS 3 F_r92 (pp F_r92) (ps F_r92) 39 0 I_r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r92 39 0 3 :=
  (runS hP V_r92.down c_w103.down (by decide) (by decide))

private noncomputable def F_r93 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 4)]
private noncomputable def I_r93 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 96606517667888), (96606517667890, 96606517667893), (96606517667895, 96606517667906), (96606517667910, 96606517667911), (96606517667913, 96606517667916), (96606517667918, 96606517667919), (105011311777905, 105011311777906), (105011311777908, 105011311777911), (105011311777913, 105011311777914), (105011311777918, 105011311777929), (105011311777931, 105011311777934), (105011311777936, 201617829445793), (201617829445795, 201617829445798), (201617829445800, 201617829445811), (201617829445815, 201617829445816), (201617829445818, 201617829445821), (201617829445823, 201617829445824)]
private noncomputable def V_r93 : PLift (RootS F_r93 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 4)] I_r93 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w104 : PLift ((goW PATS 3 F_r93 (pp F_r93) (ps F_r93) 39 0 I_r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r93 39 0 3 :=
  (runS hP V_r93.down c_w104.down (by decide) (by decide))

private noncomputable def F_r94 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 5)]
private noncomputable def I_r94 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3574441258383116), (3574441258383118, 3574441258383121), (3574441258383123, 3574441258383134), (3574441258383138, 3574441258383139), (3574441258383141, 3574441258383144), (3574441258383146, 3574441258383147), (3885418535782485, 3885418535782486), (3885418535782488, 3885418535782491), (3885418535782493, 3885418535782494), (3885418535782498, 3885418535782509), (3885418535782511, 3885418535782514), (3885418535782516, 7459859794165601), (7459859794165603, 7459859794165606), (7459859794165608, 7459859794165619), (7459859794165623, 7459859794165624), (7459859794165626, 7459859794165629), (7459859794165631, 7459859794165632)]
private noncomputable def V_r94 : PLift (RootS F_r94 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 5)] I_r94 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w105 : PLift ((goW PATS 3 F_r94 (pp F_r94) (ps F_r94) 39 0 I_r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r94 39 0 3 :=
  (runS hP V_r94.down c_w105.down (by decide) (by decide))

private noncomputable def F_r95 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 1)]
private noncomputable def I_r95 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 59037757670), (59037757672, 59037757675), (59037757677, 59037757688), (59037757692, 59037757693), (59037757695, 59037757698), (59037757700, 59037757701), (64267677435, 64267677436), (64267677438, 64267677441), (64267677443, 64267677444), (64267677448, 64267677459), (64267677461, 64267677464), (64267677466, 123305435105), (123305435107, 123305435110), (123305435112, 123305435123), (123305435127, 123305435128), (123305435130, 123305435133), (123305435135, 123305435136)]
private noncomputable def V_r95 : PLift (RootS F_r95 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 1)] I_r95 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w106 : PLift ((goW PATS 3 F_r95 (pp F_r95) (ps F_r95) 39 0 I_r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r95 39 0 3 :=
  (runS hP V_r95.down c_w106.down (by decide) (by decide))

private noncomputable def F_r96 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 2)]
private noncomputable def I_r96 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2187641914778), (2187641914780, 2187641914783), (2187641914785, 2187641914796), (2187641914800, 2187641914801), (2187641914803, 2187641914806), (2187641914808, 2187641914809), (2377904065095, 2377904065096), (2377904065098, 2377904065101), (2377904065103, 2377904065104), (2377904065108, 2377904065119), (2377904065121, 2377904065124), (2377904065126, 4565545979873), (4565545979875, 4565545979878), (4565545979880, 4565545979891), (4565545979895, 4565545979896), (4565545979898, 4565545979901), (4565545979903, 4565545979904)]
private noncomputable def V_r96 : PLift (RootS F_r96 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 2)] I_r96 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w107 : PLift ((goW PATS 3 F_r96 (pp F_r96) (ps F_r96) 39 0 I_r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r96 39 0 3 :=
  (runS hP V_r96.down c_w107.down (by decide) (by decide))

private noncomputable def F_r97 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 3)]
private noncomputable def I_r97 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 80945995727774), (80945995727776, 80945995727779), (80945995727781, 80945995727792), (80945995727796, 80945995727797), (80945995727799, 80945995727802), (80945995727804, 80945995727805), (87982450408515, 87982450408516), (87982450408518, 87982450408521), (87982450408523, 87982450408524), (87982450408528, 87982450408539), (87982450408541, 87982450408544), (87982450408546, 168928446136289), (168928446136291, 168928446136294), (168928446136296, 168928446136307), (168928446136311, 168928446136312), (168928446136314, 168928446136317), (168928446136319, 168928446136320)]
private noncomputable def V_r97 : PLift (RootS F_r97 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 3)] I_r97 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w108 : PLift ((goW PATS 3 F_r97 (pp F_r97) (ps F_r97) 39 0 I_r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r97 39 0 3 :=
  (runS hP V_r97.down c_w108.down (by decide) (by decide))

private noncomputable def F_r98 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 4)]
private noncomputable def I_r98 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 80945995727774), (80945995727776, 80945995727779), (80945995727781, 80945995727792), (80945995727796, 80945995727797), (80945995727799, 80945995727802), (80945995727804, 80945995727805), (87982450408515, 87982450408516), (87982450408518, 87982450408521), (87982450408523, 87982450408524), (87982450408528, 87982450408539), (87982450408541, 87982450408544), (87982450408546, 168928446136289), (168928446136291, 168928446136294), (168928446136296, 168928446136307), (168928446136311, 168928446136312), (168928446136314, 168928446136317), (168928446136319, 168928446136320)]
private noncomputable def V_r98 : PLift (RootS F_r98 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 3)] I_r98 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w109 : PLift ((goW PATS 3 F_r98 (pp F_r98) (ps F_r98) 39 0 I_r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r98 39 0 3 :=
  (runS hP V_r98.down c_w109.down (by decide) (by decide))

private noncomputable def F_r99 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 4), (37, 1)]
private noncomputable def I_r99 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1830174494204), (1830174494206, 1830174494209), (1830174494211, 1830174494222), (1830174494226, 1830174494227), (1830174494229, 1830174494232), (1830174494234, 1830174494235), (1992298000485, 1992298000486), (1992298000488, 1992298000491), (1992298000493, 1992298000494), (1992298000498, 1992298000509), (1992298000511, 1992298000514), (1992298000516, 3822472494689), (3822472494691, 3822472494694), (3822472494696, 3822472494707), (3822472494711, 3822472494712), (3822472494714, 3822472494717), (3822472494719, 3822472494720)]
private noncomputable def V_r99 : PLift (RootS F_r99 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 4), (37, 1)] I_r99 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w110 : PLift ((goW PATS 3 F_r99 (pp F_r99) (ps F_r99) 39 0 I_r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r99 39 0 3 :=
  (runS hP V_r99.down c_w110.down (by decide) (by decide))

private noncomputable def F_r100 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 4), (37, 2)]
private noncomputable def I_r100 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 67817047668104), (67817047668106, 67817047668109), (67817047668111, 67817047668122), (67817047668126, 67817047668127), (67817047668129, 67817047668132), (67817047668134, 67817047668135), (73715026017945, 73715026017946), (73715026017948, 73715026017951), (73715026017953, 73715026017954), (73715026017958, 73715026017969), (73715026017971, 73715026017974), (73715026017976, 141532073686049), (141532073686051, 141532073686054), (141532073686056, 141532073686067), (141532073686071, 141532073686072), (141532073686074, 141532073686077), (141532073686079, 141532073686080)]
private noncomputable def V_r100 : PLift (RootS F_r100 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 4), (37, 2)] I_r100 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w111 : PLift ((goW PATS 3 F_r100 (pp F_r100) (ps F_r100) 39 0 I_r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r100 39 0 3 :=
  (runS hP V_r100.down c_w111.down (by decide) (by decide))

private noncomputable def F_r101 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 4), (37, 3)]
private noncomputable def I_r101 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 80945995727774), (80945995727776, 80945995727779), (80945995727781, 80945995727792), (80945995727796, 80945995727797), (80945995727799, 80945995727802), (80945995727804, 80945995727805), (87982450408515, 87982450408516), (87982450408518, 87982450408521), (87982450408523, 87982450408524), (87982450408528, 87982450408539), (87982450408541, 87982450408544), (87982450408546, 168928446136289), (168928446136291, 168928446136294), (168928446136296, 168928446136307), (168928446136311, 168928446136312), (168928446136314, 168928446136317), (168928446136319, 168928446136320)]
private noncomputable def V_r101 : PLift (RootS F_r101 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 3)] I_r101 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w112 : PLift ((goW PATS 3 F_r101 (pp F_r101) (ps F_r101) 39 0 I_r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r101 39 0 3 :=
  (runS hP V_r101.down c_w112.down (by decide) (by decide))

private noncomputable def F_r102 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 5), (37, 1)]
private noncomputable def I_r102 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 56735413326758), (56735413326760, 56735413326763), (56735413326765, 56735413326776), (56735413326780, 56735413326781), (56735413326783, 56735413326786), (56735413326788, 56735413326789), (61761238015035, 61761238015036), (61761238015038, 61761238015041), (61761238015043, 61761238015044), (61761238015048, 61761238015059), (61761238015061, 61761238015064), (61761238015066, 118496651341793), (118496651341795, 118496651341798), (118496651341800, 118496651341811), (118496651341815, 118496651341816), (118496651341818, 118496651341821), (118496651341823, 118496651341824)]
private noncomputable def V_r102 : PLift (RootS F_r102 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 5), (37, 1)] I_r102 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w113 : PLift ((goW PATS 3 F_r102 (pp F_r102) (ps F_r102) 39 0 I_r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r102 39 0 3 :=
  (runS hP V_r102.down c_w113.down (by decide) (by decide))

private noncomputable def F_r103 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 5), (37, 2)]
private noncomputable def I_r103 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2102328626021210), (2102328626021212, 2102328626021215), (2102328626021217, 2102328626021228), (2102328626021232, 2102328626021233), (2102328626021235, 2102328626021238), (2102328626021240, 2102328626021241), (2285165806556295, 2285165806556296), (2285165806556298, 2285165806556301), (2285165806556303, 2285165806556304), (2285165806556308, 2285165806556319), (2285165806556321, 2285165806556324), (2285165806556326, 4387494432577505), (4387494432577507, 4387494432577510), (4387494432577512, 4387494432577523), (4387494432577527, 4387494432577528), (4387494432577530, 4387494432577533), (4387494432577535, 4387494432577536)]
private noncomputable def V_r103 : PLift (RootS F_r103 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 5), (37, 2)] I_r103 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w114 : PLift ((goW PATS 3 F_r103 (pp F_r103) (ps F_r103) 39 0 I_r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r103 39 0 3 :=
  (runS hP V_r103.down c_w114.down (by decide) (by decide))

private noncomputable def F_r104 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 6), (37, 1)]
private noncomputable def I_r104 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1758797817135932), (1758797817135934, 1758797817135937), (1758797817135939, 1758797817135950), (1758797817135954, 1758797817135955), (1758797817135957, 1758797817135960), (1758797817135962, 1758797817135963), (1914598378466085, 1914598378466086), (1914598378466088, 1914598378466091), (1914598378466093, 1914598378466094), (1914598378466098, 1914598378466109), (1914598378466111, 1914598378466114), (1914598378466116, 3673396195602017), (3673396195602019, 3673396195602022), (3673396195602024, 3673396195602035), (3673396195602039, 3673396195602040), (3673396195602042, 3673396195602045), (3673396195602047, 3673396195602048)]
private noncomputable def V_r104 : PLift (RootS F_r104 [(3, 1), (5, 1), (13, 2), (23, 1), (31, 6), (37, 1)] I_r104 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w115 : PLift ((goW PATS 3 F_r104 (pp F_r104) (ps F_r104) 39 0 I_r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r104 39 0 3 :=
  (runS hP V_r104.down c_w115.down (by decide) (by decide))

private noncomputable def F_r105 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r105 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1415247380), (1415247382, 1415247385), (1415247387, 1415247398), (1415247402, 1415247403), (1415247405, 1415247408), (1415247410, 1415247411), (1538144205, 1538144206), (1538144208, 1538144211), (1538144213, 1538144214), (1538144218, 1538144229), (1538144231, 1538144234), (1538144236, 2953391585), (2953391587, 2953391590), (2953391592, 2953391603), (2953391607, 2953391608), (2953391610, 2953391613), (2953391615, 2953391616)]
private noncomputable def V_r105 : PLift (RootS F_r105 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 1)] I_r105 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w116 : PLift ((goW PATS 3 F_r105 (pp F_r105) (ps F_r105) 39 43 I_r105 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w117 : PLift ((goW PATS 3 F_r105 (pp F_r105) (ps F_r105) 43 0 I_r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r105 39 0 3 :=
  (ext_split (runS hP V_r105.down c_w116.down (by decide) (by decide)) (runS hP V_r105.down c_w117.down (by decide) (by decide)))

private noncomputable def F_r106 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 2)]
private noncomputable def I_r106 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 52441875008), (52441875010, 52441875013), (52441875015, 52441875026), (52441875030, 52441875031), (52441875033, 52441875036), (52441875038, 52441875039), (56911335585, 56911335586), (56911335588, 56911335591), (56911335593, 56911335594), (56911335598, 56911335609), (56911335611, 56911335614), (56911335616, 109353210593), (109353210595, 109353210598), (109353210600, 109353210611), (109353210615, 109353210616), (109353210618, 109353210621), (109353210623, 109353210624)]
private noncomputable def V_r106 : PLift (RootS F_r106 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 2)] I_r106 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w118 : PLift ((goW PATS 3 F_r106 (pp F_r106) (ps F_r106) 39 43 I_r106 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w119 : PLift ((goW PATS 3 F_r106 (pp F_r106) (ps F_r106) 43 0 I_r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r106 39 0 3 :=
  (ext_split (runS hP V_r106.down c_w118.down (by decide) (by decide)) (runS hP V_r106.down c_w119.down (by decide) (by decide)))

private noncomputable def F_r107 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 3)]
private noncomputable def I_r107 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1940427097244), (1940427097246, 1940427097249), (1940427097251, 1940427097262), (1940427097266, 1940427097267), (1940427097269, 1940427097272), (1940427097274, 1940427097275), (2105719416645, 2105719416646), (2105719416648, 2105719416651), (2105719416653, 2105719416654), (2105719416658, 2105719416669), (2105719416671, 2105719416674), (2105719416676, 4046146513889), (4046146513891, 4046146513894), (4046146513896, 4046146513907), (4046146513911, 4046146513912), (4046146513914, 4046146513917), (4046146513919, 4046146513920)]
private noncomputable def V_r107 : PLift (RootS F_r107 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 3)] I_r107 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w120 : PLift ((goW PATS 3 F_r107 (pp F_r107) (ps F_r107) 39 0 I_r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r107 39 0 3 :=
  (runS hP V_r107.down c_w120.down (by decide) (by decide))

private noncomputable def F_r108 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 4)]
private noncomputable def I_r108 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 71795880319976), (71795880319978, 71795880319981), (71795880319983, 71795880319994), (71795880319998, 71795880319999), (71795880320001, 71795880320004), (71795880320006, 71795880320007), (77911618415865, 77911618415866), (77911618415868, 77911618415871), (77911618415873, 77911618415874), (77911618415878, 77911618415889), (77911618415891, 77911618415894), (77911618415896, 149707498735841), (149707498735843, 149707498735846), (149707498735848, 149707498735859), (149707498735863, 149707498735864), (149707498735866, 149707498735869), (149707498735871, 149707498735872)]
private noncomputable def V_r108 : PLift (RootS F_r108 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 4)] I_r108 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w121 : PLift ((goW PATS 3 F_r108 (pp F_r108) (ps F_r108) 39 0 I_r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r108 39 0 3 :=
  (runS hP V_r108.down c_w121.down (by decide) (by decide))

private noncomputable def F_r109 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 5)]
private noncomputable def I_r109 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 2656447649561060), (2656447649561062, 2656447649561065), (2656447649561067, 2656447649561078), (2656447649561082, 2656447649561083), (2656447649561085, 2656447649561088), (2656447649561090, 2656447649561091), (2882729881387005, 2882729881387006), (2882729881387008, 2882729881387011), (2882729881387013, 2882729881387014), (2882729881387018, 2882729881387029), (2882729881387031, 2882729881387034), (2882729881387036, 5539177530948065), (5539177530948067, 5539177530948070), (5539177530948072, 5539177530948083), (5539177530948087, 5539177530948088), (5539177530948090, 5539177530948093), (5539177530948095, 5539177530948096)]
private noncomputable def V_r109 : PLift (RootS F_r109 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 5)] I_r109 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w122 : PLift ((goW PATS 3 F_r109 (pp F_r109) (ps F_r109) 39 0 I_r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r109 39 0 3 :=
  (runS hP V_r109.down c_w122.down (by decide) (by decide))

private noncomputable def F_r110 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 1)]
private noncomputable def I_r110 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 43964963198), (43964963200, 43964963203), (43964963205, 43964963216), (43964963220, 43964963221), (43964963223, 43964963226), (43964963228, 43964963229), (47682470355, 47682470356), (47682470358, 47682470361), (47682470363, 47682470364), (47682470368, 47682470379), (47682470381, 47682470384), (47682470386, 91647433553), (91647433555, 91647433558), (91647433560, 91647433571), (91647433575, 91647433576), (91647433578, 91647433581), (91647433583, 91647433584)]
private noncomputable def V_r110 : PLift (RootS F_r110 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 1)] I_r110 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w123 : PLift ((goW PATS 3 F_r110 (pp F_r110) (ps F_r110) 39 43 I_r110 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w124 : PLift ((goW PATS 3 F_r110 (pp F_r110) (ps F_r110) 43 0 I_r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r110 39 0 3 :=
  (ext_split (runS hP V_r110.down c_w123.down (by decide) (by decide)) (runS hP V_r110.down c_w124.down (by decide) (by decide)))

private noncomputable def F_r111 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 2)]
private noncomputable def I_r111 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1629115414010), (1629115414012, 1629115414015), (1629115414017, 1629115414028), (1629115414032, 1629115414033), (1629115414035, 1629115414038), (1629115414040, 1629115414041), (1764251403135, 1764251403136), (1764251403138, 1764251403141), (1764251403143, 1764251403144), (1764251403148, 1764251403159), (1764251403161, 1764251403164), (1764251403166, 3393366817145), (3393366817147, 3393366817150), (3393366817152, 3393366817163), (3393366817167, 3393366817168), (3393366817170, 3393366817173), (3393366817175, 3393366817176)]
private noncomputable def V_r111 : PLift (RootS F_r111 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 2)] I_r111 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w125 : PLift ((goW PATS 3 F_r111 (pp F_r111) (ps F_r111) 39 0 I_r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r111 39 0 3 :=
  (runS hP V_r111.down c_w125.down (by decide) (by decide))

private noncomputable def F_r112 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 3)]
private noncomputable def I_r112 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 60279682094054), (60279682094056, 60279682094059), (60279682094061, 60279682094072), (60279682094076, 60279682094077), (60279682094079, 60279682094082), (60279682094084, 60279682094085), (65277301915995, 65277301915996), (65277301915998, 65277301916001), (65277301916003, 65277301916004), (65277301916008, 65277301916019), (65277301916021, 65277301916024), (65277301916026, 125556984010049), (125556984010051, 125556984010054), (125556984010056, 125556984010067), (125556984010071, 125556984010072), (125556984010074, 125556984010077), (125556984010079, 125556984010080)]
private noncomputable def V_r112 : PLift (RootS F_r112 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 3)] I_r112 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w126 : PLift ((goW PATS 3 F_r112 (pp F_r112) (ps F_r112) 39 0 I_r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r112 39 0 3 :=
  (runS hP V_r112.down c_w126.down (by decide) (by decide))

private noncomputable def F_r113 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 4)]
private noncomputable def I_r113 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 60279682094054), (60279682094056, 60279682094059), (60279682094061, 60279682094072), (60279682094076, 60279682094077), (60279682094079, 60279682094082), (60279682094084, 60279682094085), (65277301915995, 65277301915996), (65277301915998, 65277301916001), (65277301916003, 65277301916004), (65277301916008, 65277301916019), (65277301916021, 65277301916024), (65277301916026, 125556984010049), (125556984010051, 125556984010054), (125556984010056, 125556984010067), (125556984010071, 125556984010072), (125556984010074, 125556984010077), (125556984010079, 125556984010080)]
private noncomputable def V_r113 : PLift (RootS F_r113 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 3)] I_r113 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w127 : PLift ((goW PATS 3 F_r113 (pp F_r113) (ps F_r113) 39 0 I_r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r113 39 0 3 :=
  (runS hP V_r113.down c_w127.down (by decide) (by decide))

private noncomputable def F_r114 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 1)]
private noncomputable def I_r114 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1363006153556), (1363006153558, 1363006153561), (1363006153563, 1363006153574), (1363006153578, 1363006153579), (1363006153581, 1363006153584), (1363006153586, 1363006153587), (1478156581005, 1478156581006), (1478156581008, 1478156581011), (1478156581013, 1478156581014), (1478156581018, 1478156581029), (1478156581031, 1478156581034), (1478156581036, 2841162734561), (2841162734563, 2841162734566), (2841162734568, 2841162734579), (2841162734583, 2841162734584), (2841162734586, 2841162734589), (2841162734591, 2841162734592)]
private noncomputable def V_r114 : PLift (RootS F_r114 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 1)] I_r114 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w128 : PLift ((goW PATS 3 F_r114 (pp F_r114) (ps F_r114) 39 0 I_r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r114 39 0 3 :=
  (runS hP V_r114.down c_w128.down (by decide) (by decide))

private noncomputable def F_r115 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 2)]
private noncomputable def I_r115 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 50505995123072), (50505995123074, 50505995123077), (50505995123079, 50505995123090), (50505995123094, 50505995123095), (50505995123097, 50505995123100), (50505995123102, 50505995123103), (54691793497185, 54691793497186), (54691793497188, 54691793497191), (54691793497193, 54691793497194), (54691793497198, 54691793497209), (54691793497211, 54691793497214), (54691793497216, 105197788620257), (105197788620259, 105197788620262), (105197788620264, 105197788620275), (105197788620279, 105197788620280), (105197788620282, 105197788620285), (105197788620287, 105197788620288)]
private noncomputable def V_r115 : PLift (RootS F_r115 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 2)] I_r115 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w129 : PLift ((goW PATS 3 F_r115 (pp F_r115) (ps F_r115) 39 0 I_r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r115 39 0 3 :=
  (runS hP V_r115.down c_w129.down (by decide) (by decide))

private noncomputable def F_r116 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 3)]
private noncomputable def I_r116 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 50505995123072), (50505995123074, 50505995123077), (50505995123079, 50505995123090), (50505995123094, 50505995123095), (50505995123097, 50505995123100), (50505995123102, 50505995123103), (54691793497185, 54691793497186), (54691793497188, 54691793497191), (54691793497193, 54691793497194), (54691793497198, 54691793497209), (54691793497211, 54691793497214), (54691793497216, 105197788620257), (105197788620259, 105197788620262), (105197788620264, 105197788620275), (105197788620279, 105197788620280), (105197788620282, 105197788620285), (105197788620287, 105197788620288)]
private noncomputable def V_r116 : PLift (RootS F_r116 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 2)] I_r116 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w130 : PLift ((goW PATS 3 F_r116 (pp F_r116) (ps F_r116) 39 0 I_r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r116 39 0 3 :=
  (runS hP V_r116.down c_w130.down (by decide) (by decide))

private noncomputable def F_r117 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 4), (37, 1)]
private noncomputable def I_r117 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 42253283054654), (42253283054656, 42253283054659), (42253283054661, 42253283054672), (42253283054676, 42253283054677), (42253283054679, 42253283054682), (42253283054684, 42253283054685), (45822854011155, 45822854011156), (45822854011158, 45822854011161), (45822854011163, 45822854011164), (45822854011168, 45822854011179), (45822854011181, 45822854011184), (45822854011186, 88076137065809), (88076137065811, 88076137065814), (88076137065816, 88076137065827), (88076137065831, 88076137065832), (88076137065834, 88076137065837), (88076137065839, 88076137065840)]
private noncomputable def V_r117 : PLift (RootS F_r117 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 4), (37, 1)] I_r117 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w131 : PLift ((goW PATS 3 F_r117 (pp F_r117) (ps F_r117) 39 0 I_r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r117 39 0 3 :=
  (runS hP V_r117.down c_w131.down (by decide) (by decide))

private noncomputable def F_r118 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 4), (37, 2)]
private noncomputable def I_r118 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 50505995123072), (50505995123074, 50505995123077), (50505995123079, 50505995123090), (50505995123094, 50505995123095), (50505995123097, 50505995123100), (50505995123102, 50505995123103), (54691793497185, 54691793497186), (54691793497188, 54691793497191), (54691793497193, 54691793497194), (54691793497198, 54691793497209), (54691793497211, 54691793497214), (54691793497216, 105197788620257), (105197788620259, 105197788620262), (105197788620264, 105197788620275), (105197788620279, 105197788620280), (105197788620282, 105197788620285), (105197788620287, 105197788620288)]
private noncomputable def V_r118 : PLift (RootS F_r118 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 2)] I_r118 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w132 : PLift ((goW PATS 3 F_r118 (pp F_r118) (ps F_r118) 39 0 I_r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r118 39 0 3 :=
  (runS hP V_r118.down c_w132.down (by decide) (by decide))

private noncomputable def F_r119 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 5), (37, 1)]
private noncomputable def I_r119 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1309851866988692), (1309851866988694, 1309851866988697), (1309851866988699, 1309851866988710), (1309851866988714, 1309851866988715), (1309851866988717, 1309851866988720), (1309851866988722, 1309851866988723), (1420508474345805, 1420508474345806), (1420508474345808, 1420508474345811), (1420508474345813, 1420508474345814), (1420508474345818, 1420508474345829), (1420508474345831, 1420508474345834), (1420508474345836, 2730360341334497), (2730360341334499, 2730360341334502), (2730360341334504, 2730360341334515), (2730360341334519, 2730360341334520), (2730360341334522, 2730360341334525), (2730360341334527, 2730360341334528)]
private noncomputable def V_r119 : PLift (RootS F_r119 [(3, 1), (5, 1), (13, 2), (23, 2), (31, 5), (37, 1)] I_r119 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w133 : PLift ((goW PATS 3 F_r119 (pp F_r119) (ps F_r119) 39 0 I_r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r119 39 0 3 :=
  (runS hP V_r119.down c_w133.down (by decide) (by decide))

private noncomputable def F_r120 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r120 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 32556031094), (32556031096, 32556031099), (32556031101, 32556031112), (32556031116, 32556031117), (32556031119, 32556031122), (32556031124, 32556031125), (35377316715, 35377316716), (35377316718, 35377316721), (35377316723, 35377316724), (35377316728, 35377316739), (35377316741, 35377316744), (35377316746, 67933347809), (67933347811, 67933347814), (67933347816, 67933347827), (67933347831, 67933347832), (67933347834, 67933347837), (67933347839, 67933347840)]
private noncomputable def V_r120 : PLift (RootS F_r120 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 1)] I_r120 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w134 : PLift ((goW PATS 3 F_r120 (pp F_r120) (ps F_r120) 39 43 I_r120 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w135 : PLift ((goW PATS 3 F_r120 (pp F_r120) (ps F_r120) 43 0 I_r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r120 39 0 3 :=
  (ext_split (runS hP V_r120.down c_w134.down (by decide) (by decide)) (runS hP V_r120.down c_w135.down (by decide) (by decide)))

private noncomputable def F_r121 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 2)]
private noncomputable def I_r121 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1206360871274), (1206360871276, 1206360871279), (1206360871281, 1206360871292), (1206360871296, 1206360871297), (1206360871299, 1206360871302), (1206360871304, 1206360871305), (1308960718455, 1308960718456), (1308960718458, 1308960718461), (1308960718463, 1308960718464), (1308960718468, 1308960718479), (1308960718481, 1308960718484), (1308960718486, 2515321589729), (2515321589731, 2515321589734), (2515321589736, 2515321589747), (2515321589751, 2515321589752), (2515321589754, 2515321589757), (2515321589759, 2515321589760)]
private noncomputable def V_r121 : PLift (RootS F_r121 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 2)] I_r121 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w136 : PLift ((goW PATS 3 F_r121 (pp F_r121) (ps F_r121) 39 0 I_r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r121 39 0 3 :=
  (runS hP V_r121.down c_w136.down (by decide) (by decide))

private noncomputable def F_r122 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 3)]
private noncomputable def I_r122 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 44637139957934), (44637139957936, 44637139957939), (44637139957941, 44637139957952), (44637139957956, 44637139957957), (44637139957959, 44637139957962), (44637139957964, 44637139957965), (48431546582835, 48431546582836), (48431546582838, 48431546582841), (48431546582843, 48431546582844), (48431546582848, 48431546582859), (48431546582861, 48431546582864), (48431546582866, 93068686540769), (93068686540771, 93068686540774), (93068686540776, 93068686540787), (93068686540791, 93068686540792), (93068686540794, 93068686540797), (93068686540799, 93068686540800)]
private noncomputable def V_r122 : PLift (RootS F_r122 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 3)] I_r122 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w137 : PLift ((goW PATS 3 F_r122 (pp F_r122) (ps F_r122) 39 0 I_r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r122 39 0 3 :=
  (runS hP V_r122.down c_w137.down (by decide) (by decide))

private noncomputable def F_r123 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 4)]
private noncomputable def I_r123 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 44637139957934), (44637139957936, 44637139957939), (44637139957941, 44637139957952), (44637139957956, 44637139957957), (44637139957959, 44637139957962), (44637139957964, 44637139957965), (48431546582835, 48431546582836), (48431546582838, 48431546582841), (48431546582843, 48431546582844), (48431546582848, 48431546582859), (48431546582861, 48431546582864), (48431546582866, 93068686540769), (93068686540771, 93068686540774), (93068686540776, 93068686540787), (93068686540791, 93068686540792), (93068686540794, 93068686540797), (93068686540799, 93068686540800)]
private noncomputable def V_r123 : PLift (RootS F_r123 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 3)] I_r123 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w138 : PLift ((goW PATS 3 F_r123 (pp F_r123) (ps F_r123) 39 0 I_r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r123 39 0 3 :=
  (runS hP V_r123.down c_w138.down (by decide) (by decide))

private noncomputable def F_r124 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 1)]
private noncomputable def I_r124 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1011359881964), (1011359881966, 1011359881969), (1011359881971, 1011359881982), (1011359881986, 1011359881987), (1011359881989, 1011359881992), (1011359881994, 1011359881995), (1096696818165, 1096696818166), (1096696818168, 1096696818171), (1096696818173, 1096696818174), (1096696818178, 1096696818189), (1096696818191, 1096696818194), (1096696818196, 2108056700129), (2108056700131, 2108056700134), (2108056700136, 2108056700147), (2108056700151, 2108056700152), (2108056700154, 2108056700157), (2108056700159, 2108056700160)]
private noncomputable def V_r124 : PLift (RootS F_r124 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 1)] I_r124 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w139 : PLift ((goW PATS 3 F_r124 (pp F_r124) (ps F_r124) 39 0 I_r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r124 39 0 3 :=
  (runS hP V_r124.down c_w139.down (by decide) (by decide))

private noncomputable def F_r125 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 2)]
private noncomputable def I_r125 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 37475790810104), (37475790810106, 37475790810109), (37475790810111, 37475790810122), (37475790810126, 37475790810127), (37475790810129, 37475790810132), (37475790810134, 37475790810135), (40577782272105, 40577782272106), (40577782272108, 40577782272111), (40577782272113, 40577782272114), (40577782272118, 40577782272129), (40577782272131, 40577782272134), (40577782272136, 78053573082209), (78053573082211, 78053573082214), (78053573082216, 78053573082227), (78053573082231, 78053573082232), (78053573082234, 78053573082237), (78053573082239, 78053573082240)]
private noncomputable def V_r125 : PLift (RootS F_r125 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 2)] I_r125 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w140 : PLift ((goW PATS 3 F_r125 (pp F_r125) (ps F_r125) 39 0 I_r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r125 39 0 3 :=
  (runS hP V_r125.down c_w140.down (by decide) (by decide))

private noncomputable def F_r126 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 3)]
private noncomputable def I_r126 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 37475790810104), (37475790810106, 37475790810109), (37475790810111, 37475790810122), (37475790810126, 37475790810127), (37475790810129, 37475790810132), (37475790810134, 37475790810135), (40577782272105, 40577782272106), (40577782272108, 40577782272111), (40577782272113, 40577782272114), (40577782272118, 40577782272129), (40577782272131, 40577782272134), (40577782272136, 78053573082209), (78053573082211, 78053573082214), (78053573082216, 78053573082227), (78053573082231, 78053573082232), (78053573082234, 78053573082237), (78053573082239, 78053573082240)]
private noncomputable def V_r126 : PLift (RootS F_r126 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 2)] I_r126 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w141 : PLift ((goW PATS 3 F_r126 (pp F_r126) (ps F_r126) 39 0 I_r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r126 39 0 3 :=
  (runS hP V_r126.down c_w141.down (by decide) (by decide))

private noncomputable def F_r127 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 3), (37, 1)]
private noncomputable def I_r127 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 31354279258934), (31354279258936, 31354279258939), (31354279258941, 31354279258952), (31354279258956, 31354279258957), (31354279258959, 31354279258962), (31354279258964, 31354279258965), (33997601363115, 33997601363116), (33997601363118, 33997601363121), (33997601363123, 33997601363124), (33997601363128, 33997601363139), (33997601363141, 33997601363144), (33997601363146, 65351880622049), (65351880622051, 65351880622054), (65351880622056, 65351880622067), (65351880622071, 65351880622072), (65351880622074, 65351880622077), (65351880622079, 65351880622080)]
private noncomputable def V_r127 : PLift (RootS F_r127 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 3), (37, 1)] I_r127 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w142 : PLift ((goW PATS 3 F_r127 (pp F_r127) (ps F_r127) 39 0 I_r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r127 39 0 3 :=
  (runS hP V_r127.down c_w142.down (by decide) (by decide))

private noncomputable def F_r128 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 3), (37, 2)]
private noncomputable def I_r128 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 37475790810104), (37475790810106, 37475790810109), (37475790810111, 37475790810122), (37475790810126, 37475790810127), (37475790810129, 37475790810132), (37475790810134, 37475790810135), (40577782272105, 40577782272106), (40577782272108, 40577782272111), (40577782272113, 40577782272114), (40577782272118, 40577782272129), (40577782272131, 40577782272134), (40577782272136, 78053573082209), (78053573082211, 78053573082214), (78053573082216, 78053573082227), (78053573082231, 78053573082232), (78053573082234, 78053573082237), (78053573082239, 78053573082240)]
private noncomputable def V_r128 : PLift (RootS F_r128 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 2)] I_r128 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w143 : PLift ((goW PATS 3 F_r128 (pp F_r128) (ps F_r128) 39 0 I_r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r128 39 0 3 :=
  (runS hP V_r128.down c_w143.down (by decide) (by decide))

private noncomputable def F_r129 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 4), (37, 1)]
private noncomputable def I_r129 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 31354279258934), (31354279258936, 31354279258939), (31354279258941, 31354279258952), (31354279258956, 31354279258957), (31354279258959, 31354279258962), (31354279258964, 31354279258965), (33997601363115, 33997601363116), (33997601363118, 33997601363121), (33997601363123, 33997601363124), (33997601363128, 33997601363139), (33997601363141, 33997601363144), (33997601363146, 65351880622049), (65351880622051, 65351880622054), (65351880622056, 65351880622067), (65351880622071, 65351880622072), (65351880622074, 65351880622077), (65351880622079, 65351880622080)]
private noncomputable def V_r129 : PLift (RootS F_r129 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 3), (37, 1)] I_r129 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w144 : PLift ((goW PATS 3 F_r129 (pp F_r129) (ps F_r129) 39 0 I_r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r129 39 0 3 :=
  (runS hP V_r129.down c_w144.down (by decide) (by decide))

private noncomputable def F_r130 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 1), (37, 1)]
private noncomputable def I_r130 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 748794056516), (748794056518, 748794056521), (748794056523, 748794056534), (748794056538, 748794056539), (748794056541, 748794056544), (748794056546, 748794056547), (813678284445, 813678284446), (813678284448, 813678284451), (813678284453, 813678284454), (813678284458, 813678284469), (813678284471, 813678284474), (813678284476, 1562472340961), (1562472340963, 1562472340966), (1562472340968, 1562472340979), (1562472340983, 1562472340984), (1562472340986, 1562472340989), (1562472340991, 1562472340992)]
private noncomputable def V_r130 : PLift (RootS F_r130 [(3, 1), (5, 1), (13, 2), (23, 4), (31, 1), (37, 1)] I_r130 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w145 : PLift ((goW PATS 3 F_r130 (pp F_r130) (ps F_r130) 39 0 I_r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r130 39 0 3 :=
  (runS hP V_r130.down c_w145.down (by decide) (by decide))

private noncomputable def F_r131 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 1), (37, 2)]
private noncomputable def I_r131 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 27746497785392), (27746497785394, 27746497785397), (27746497785399, 27746497785410), (27746497785414, 27746497785415), (27746497785417, 27746497785420), (27746497785422, 27746497785423), (30106096524465, 30106096524466), (30106096524468, 30106096524471), (30106096524473, 30106096524474), (30106096524478, 30106096524489), (30106096524491, 30106096524494), (30106096524496, 57852594309857), (57852594309859, 57852594309862), (57852594309864, 57852594309875), (57852594309879, 57852594309880), (57852594309882, 57852594309885), (57852594309887, 57852594309888)]
private noncomputable def V_r131 : PLift (RootS F_r131 [(3, 1), (5, 1), (13, 2), (23, 4), (31, 1), (37, 2)] I_r131 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w146 : PLift ((goW PATS 3 F_r131 (pp F_r131) (ps F_r131) 39 0 I_r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r131 39 0 3 :=
  (runS hP V_r131.down c_w146.down (by decide) (by decide))

private noncomputable def F_r132 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 1), (37, 3)]
private noncomputable def I_r132 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 44637139957934), (44637139957936, 44637139957939), (44637139957941, 44637139957952), (44637139957956, 44637139957957), (44637139957959, 44637139957962), (44637139957964, 44637139957965), (48431546582835, 48431546582836), (48431546582838, 48431546582841), (48431546582843, 48431546582844), (48431546582848, 48431546582859), (48431546582861, 48431546582864), (48431546582866, 93068686540769), (93068686540771, 93068686540774), (93068686540776, 93068686540787), (93068686540791, 93068686540792), (93068686540794, 93068686540797), (93068686540799, 93068686540800)]
private noncomputable def V_r132 : PLift (RootS F_r132 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 3)] I_r132 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w147 : PLift ((goW PATS 3 F_r132 (pp F_r132) (ps F_r132) 39 0 I_r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r132 39 0 3 :=
  (runS hP V_r132.down c_w147.down (by decide) (by decide))

private noncomputable def F_r133 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 2), (37, 1)]
private noncomputable def I_r133 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 23261443013582), (23261443013584, 23261443013587), (23261443013589, 23261443013600), (23261443013604, 23261443013605), (23261443013607, 23261443013610), (23261443013612, 23261443013613), (25224026817795, 25224026817796), (25224026817798, 25224026817801), (25224026817803, 25224026817804), (25224026817808, 25224026817819), (25224026817821, 25224026817824), (25224026817826, 48485469831377), (48485469831379, 48485469831382), (48485469831384, 48485469831395), (48485469831399, 48485469831400), (48485469831402, 48485469831405), (48485469831407, 48485469831408)]
private noncomputable def V_r133 : PLift (RootS F_r133 [(3, 1), (5, 1), (13, 2), (23, 4), (31, 2), (37, 1)] I_r133 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w148 : PLift ((goW PATS 3 F_r133 (pp F_r133) (ps F_r133) 39 0 I_r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r133 39 0 3 :=
  (runS hP V_r133.down c_w148.down (by decide) (by decide))

private noncomputable def F_r134 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 2), (37, 2)]
private noncomputable def I_r134 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 37475790810104), (37475790810106, 37475790810109), (37475790810111, 37475790810122), (37475790810126, 37475790810127), (37475790810129, 37475790810132), (37475790810134, 37475790810135), (40577782272105, 40577782272106), (40577782272108, 40577782272111), (40577782272113, 40577782272114), (40577782272118, 40577782272129), (40577782272131, 40577782272134), (40577782272136, 78053573082209), (78053573082211, 78053573082214), (78053573082216, 78053573082227), (78053573082231, 78053573082232), (78053573082234, 78053573082237), (78053573082239, 78053573082240)]
private noncomputable def V_r134 : PLift (RootS F_r134 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 2)] I_r134 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w149 : PLift ((goW PATS 3 F_r134 (pp F_r134) (ps F_r134) 39 0 I_r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r134 39 0 3 :=
  (runS hP V_r134.down c_w149.down (by decide) (by decide))

private noncomputable def F_r135 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 3), (37, 1)]
private noncomputable def I_r135 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 31354279258934), (31354279258936, 31354279258939), (31354279258941, 31354279258952), (31354279258956, 31354279258957), (31354279258959, 31354279258962), (31354279258964, 31354279258965), (33997601363115, 33997601363116), (33997601363118, 33997601363121), (33997601363123, 33997601363124), (33997601363128, 33997601363139), (33997601363141, 33997601363144), (33997601363146, 65351880622049), (65351880622051, 65351880622054), (65351880622056, 65351880622067), (65351880622071, 65351880622072), (65351880622074, 65351880622077), (65351880622079, 65351880622080)]
private noncomputable def V_r135 : PLift (RootS F_r135 [(3, 1), (5, 1), (13, 2), (23, 3), (31, 3), (37, 1)] I_r135 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w150 : PLift ((goW PATS 3 F_r135 (pp F_r135) (ps F_r135) 39 0 I_r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r135 39 0 3 :=
  (runS hP V_r135.down c_w150.down (by decide) (by decide))

private noncomputable def F_r136 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 5), (31, 1), (37, 1)]
private noncomputable def I_r136 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 17222268641222), (17222268641224, 17222268641227), (17222268641229, 17222268641240), (17222268641244, 17222268641245), (17222268641247, 17222268641250), (17222268641252, 17222268641253), (18714600542235, 18714600542236), (18714600542238, 18714600542241), (18714600542243, 18714600542244), (18714600542248, 18714600542259), (18714600542261, 18714600542264), (18714600542266, 35936869183457), (35936869183459, 35936869183462), (35936869183464, 35936869183475), (35936869183479, 35936869183480), (35936869183482, 35936869183485), (35936869183487, 35936869183488)]
private noncomputable def V_r136 : PLift (RootS F_r136 [(3, 1), (5, 1), (13, 2), (23, 5), (31, 1), (37, 1)] I_r136 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w151 : PLift ((goW PATS 3 F_r136 (pp F_r136) (ps F_r136) 39 0 I_r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r136 39 0 3 :=
  (runS hP V_r136.down c_w151.down (by decide) (by decide))

private noncomputable def F_r137 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 5), (31, 1), (37, 2)]
private noncomputable def I_r137 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 638169646810106), (638169646810108, 638169646810111), (638169646810113, 638169646810124), (638169646810128, 638169646810129), (638169646810131, 638169646810134), (638169646810136, 638169646810137), (692440220062695, 692440220062696), (692440220062698, 692440220062701), (692440220062703, 692440220062704), (692440220062708, 692440220062719), (692440220062721, 692440220062724), (692440220062726, 1330609866872801), (1330609866872803, 1330609866872806), (1330609866872808, 1330609866872819), (1330609866872823, 1330609866872824), (1330609866872826, 1330609866872829), (1330609866872831, 1330609866872832)]
private noncomputable def V_r137 : PLift (RootS F_r137 [(3, 1), (5, 1), (13, 2), (23, 5), (31, 1), (37, 2)] I_r137 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w152 : PLift ((goW PATS 3 F_r137 (pp F_r137) (ps F_r137) 39 0 I_r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r137 39 0 3 :=
  (runS hP V_r137.down c_w152.down (by decide) (by decide))

private noncomputable def F_r138 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 5), (31, 2), (37, 1)]
private noncomputable def I_r138 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 535013355040796), (535013355040798, 535013355040801), (535013355040803, 535013355040814), (535013355040818, 535013355040819), (535013355040821, 535013355040824), (535013355040826, 535013355040827), (580152616809285, 580152616809286), (580152616809288, 580152616809291), (580152616809293, 580152616809294), (580152616809298, 580152616809309), (580152616809311, 580152616809314), (580152616809316, 1115165971850081), (1115165971850083, 1115165971850086), (1115165971850088, 1115165971850099), (1115165971850103, 1115165971850104), (1115165971850106, 1115165971850109), (1115165971850111, 1115165971850112)]
private noncomputable def V_r138 : PLift (RootS F_r138 [(3, 1), (5, 1), (13, 2), (23, 5), (31, 2), (37, 1)] I_r138 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w153 : PLift ((goW PATS 3 F_r138 (pp F_r138) (ps F_r138) 39 0 I_r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r138 39 0 3 :=
  (runS hP V_r138.down c_w153.down (by decide) (by decide))

private noncomputable def F_r139 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 6), (31, 1), (37, 1)]
private noncomputable def I_r139 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 396112184089460), (396112184089462, 396112184089465), (396112184089467, 396112184089478), (396112184089482, 396112184089483), (396112184089485, 396112184089488), (396112184089490, 396112184089491), (430435812471405, 430435812471406), (430435812471408, 430435812471411), (430435812471413, 430435812471414), (430435812471418, 430435812471429), (430435812471431, 430435812471434), (430435812471436, 826547996560865), (826547996560867, 826547996560870), (826547996560872, 826547996560883), (826547996560887, 826547996560888), (826547996560890, 826547996560893), (826547996560895, 826547996560896)]
private noncomputable def V_r139 : PLift (RootS F_r139 [(3, 1), (5, 1), (13, 2), (23, 6), (31, 1), (37, 1)] I_r139 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w154 : PLift ((goW PATS 3 F_r139 (pp F_r139) (ps F_r139) 39 0 I_r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r139 39 0 3 :=
  (runS hP V_r139.down c_w154.down (by decide) (by decide))

private noncomputable def F_r140 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 6), (31, 1), (37, 2)]
private noncomputable def I_r140 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 638169646810106), (638169646810108, 638169646810111), (638169646810113, 638169646810124), (638169646810128, 638169646810129), (638169646810131, 638169646810134), (638169646810136, 638169646810137), (692440220062695, 692440220062696), (692440220062698, 692440220062701), (692440220062703, 692440220062704), (692440220062708, 692440220062719), (692440220062721, 692440220062724), (692440220062726, 1330609866872801), (1330609866872803, 1330609866872806), (1330609866872808, 1330609866872819), (1330609866872823, 1330609866872824), (1330609866872826, 1330609866872829), (1330609866872831, 1330609866872832)]
private noncomputable def V_r140 : PLift (RootS F_r140 [(3, 1), (5, 1), (13, 2), (23, 5), (31, 1), (37, 2)] I_r140 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w155 : PLift ((goW PATS 3 F_r140 (pp F_r140) (ps F_r140) 39 0 I_r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r140 39 0 3 :=
  (runS hP V_r140.down c_w155.down (by decide) (by decide))

private noncomputable def F_r141 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 6), (31, 2), (37, 1)]
private noncomputable def I_r141 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 535013355040796), (535013355040798, 535013355040801), (535013355040803, 535013355040814), (535013355040818, 535013355040819), (535013355040821, 535013355040824), (535013355040826, 535013355040827), (580152616809285, 580152616809286), (580152616809288, 580152616809291), (580152616809293, 580152616809294), (580152616809298, 580152616809309), (580152616809311, 580152616809314), (580152616809316, 1115165971850081), (1115165971850083, 1115165971850086), (1115165971850088, 1115165971850099), (1115165971850103, 1115165971850104), (1115165971850106, 1115165971850109), (1115165971850111, 1115165971850112)]
private noncomputable def V_r141 : PLift (RootS F_r141 [(3, 1), (5, 1), (13, 2), (23, 5), (31, 2), (37, 1)] I_r141 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w156 : PLift ((goW PATS 3 F_r141 (pp F_r141) (ps F_r141) 39 0 I_r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r141 39 0 3 :=
  (runS hP V_r141.down c_w156.down (by decide) (by decide))

private noncomputable def F_r142 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 2), (23, 7), (31, 1), (37, 1)]
private noncomputable def I_r142 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 9110580239398934), (9110580239398936, 9110580239398939), (9110580239398941, 9110580239398952), (9110580239398956, 9110580239398957), (9110580239398959, 9110580239398962), (9110580239398964, 9110580239398965), (9900023686842315, 9900023686842316), (9900023686842318, 9900023686842321), (9900023686842323, 9900023686842324), (9900023686842328, 9900023686842339), (9900023686842341, 9900023686842344), (9900023686842346, 19010603926241249), (19010603926241251, 19010603926241254), (19010603926241256, 19010603926241267), (19010603926241271, 19010603926241272), (19010603926241274, 19010603926241277), (19010603926241279, 19010603926241280)]
private noncomputable def V_r142 : PLift (RootS F_r142 [(3, 1), (5, 1), (13, 2), (23, 7), (31, 1), (37, 1)] I_r142 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w157 : PLift ((goW PATS 3 F_r142 (pp F_r142) (ps F_r142) 39 0 I_r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r142 39 0 3 :=
  (runS hP V_r142.down c_w157.down (by decide) (by decide))

private noncomputable def F_r143 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r143 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 797604194), (797604196, 797604199), (797604201, 797604212), (797604216, 797604217), (797604219, 797604222), (797604224, 797604225), (869385855, 869385856), (869385858, 869385861), (869385863, 869385864), (869385868, 869385879), (869385881, 869385884), (869385886, 1666990049), (1666990051, 1666990054), (1666990056, 1666990067), (1666990071, 1666990072), (1666990074, 1666990077), (1666990079, 1666990080)]
private noncomputable def V_r143 : PLift (RootS F_r143 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 1)] I_r143 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w158 : PLift ((goW PATS 3 F_r143 (pp F_r143) (ps F_r143) 39 43 I_r143 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w159 : PLift ((goW PATS 3 F_r143 (pp F_r143) (ps F_r143) 43 0 I_r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r143 39 0 3 :=
  (ext_split (runS hP V_r143.down c_w158.down (by decide) (by decide)) (runS hP V_r143.down c_w159.down (by decide) (by decide)))

private noncomputable def F_r144 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r144 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 29555224454), (29555224456, 29555224459), (29555224461, 29555224472), (29555224476, 29555224477), (29555224479, 29555224482), (29555224484, 29555224485), (32167276635, 32167276636), (32167276638, 32167276641), (32167276643, 32167276644), (32167276648, 32167276659), (32167276661, 32167276664), (32167276666, 61722501089), (61722501091, 61722501094), (61722501096, 61722501107), (61722501111, 61722501112), (61722501114, 61722501117), (61722501119, 61722501120)]
private noncomputable def V_r144 : PLift (RootS F_r144 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 2)] I_r144 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w160 : PLift ((goW PATS 3 F_r144 (pp F_r144) (ps F_r144) 39 43 I_r144 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w161 : PLift ((goW PATS 3 F_r144 (pp F_r144) (ps F_r144) 43 0 I_r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r144 39 0 3 :=
  (ext_split (runS hP V_r144.down c_w160.down (by decide) (by decide)) (runS hP V_r144.down c_w161.down (by decide) (by decide)))

private noncomputable def F_r145 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 3)]
private noncomputable def I_r145 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1093587174074), (1093587174076, 1093587174079), (1093587174081, 1093587174092), (1093587174096, 1093587174097), (1093587174099, 1093587174102), (1093587174104, 1093587174105), (1190189235495, 1190189235496), (1190189235498, 1190189235501), (1190189235503, 1190189235504), (1190189235508, 1190189235519), (1190189235521, 1190189235524), (1190189235526, 2283776409569), (2283776409571, 2283776409574), (2283776409576, 2283776409587), (2283776409591, 2283776409592), (2283776409594, 2283776409597), (2283776409599, 2283776409600)]
private noncomputable def V_r145 : PLift (RootS F_r145 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 3)] I_r145 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w162 : PLift ((goW PATS 3 F_r145 (pp F_r145) (ps F_r145) 39 0 I_r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r145 39 0 3 :=
  (runS hP V_r145.down c_w162.down (by decide) (by decide))

private noncomputable def F_r146 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 4)]
private noncomputable def I_r146 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 40462769310014), (40462769310016, 40462769310019), (40462769310021, 40462769310032), (40462769310036, 40462769310037), (40462769310039, 40462769310042), (40462769310044, 40462769310045), (44037001713315, 44037001713316), (44037001713318, 44037001713321), (44037001713323, 44037001713324), (44037001713328, 44037001713339), (44037001713341, 44037001713344), (44037001713346, 84499771023329), (84499771023331, 84499771023334), (84499771023336, 84499771023347), (84499771023351, 84499771023352), (84499771023354, 84499771023357), (84499771023359, 84499771023360)]
private noncomputable def V_r146 : PLift (RootS F_r146 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 4)] I_r146 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w163 : PLift ((goW PATS 3 F_r146 (pp F_r146) (ps F_r146) 39 0 I_r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r146 39 0 3 :=
  (runS hP V_r146.down c_w163.down (by decide) (by decide))

private noncomputable def F_r147 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 5)]
private noncomputable def I_r147 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1497122508339794), (1497122508339796, 1497122508339799), (1497122508339801, 1497122508339812), (1497122508339816, 1497122508339817), (1497122508339819, 1497122508339822), (1497122508339824, 1497122508339825), (1629369063392655, 1629369063392656), (1629369063392658, 1629369063392661), (1629369063392663, 1629369063392664), (1629369063392668, 1629369063392679), (1629369063392681, 1629369063392684), (1629369063392686, 3126491571732449), (3126491571732451, 3126491571732454), (3126491571732456, 3126491571732467), (3126491571732471, 3126491571732472), (3126491571732474, 3126491571732477), (3126491571732479, 3126491571732480)]
private noncomputable def V_r147 : PLift (RootS F_r147 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 5)] I_r147 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w164 : PLift ((goW PATS 3 F_r147 (pp F_r147) (ps F_r147) 39 0 I_r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r147 39 0 3 :=
  (runS hP V_r147.down c_w164.down (by decide) (by decide))

private noncomputable def F_r148 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r148 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 24777824384), (24777824386, 24777824389), (24777824391, 24777824402), (24777824406, 24777824407), (24777824409, 24777824412), (24777824414, 24777824415), (26950961505, 26950961506), (26950961508, 26950961511), (26950961513, 26950961514), (26950961518, 26950961529), (26950961531, 26950961534), (26950961536, 51728785889), (51728785891, 51728785894), (51728785896, 51728785907), (51728785911, 51728785912), (51728785914, 51728785917), (51728785919, 51728785920)]
private noncomputable def V_r148 : PLift (RootS F_r148 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 1)] I_r148 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w165 : PLift ((goW PATS 3 F_r148 (pp F_r148) (ps F_r148) 39 43 I_r148 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w166 : PLift ((goW PATS 3 F_r148 (pp F_r148) (ps F_r148) 43 0 I_r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r148 39 0 3 :=
  (ext_split (runS hP V_r148.down c_w165.down (by decide) (by decide)) (runS hP V_r148.down c_w166.down (by decide) (by decide)))

private noncomputable def F_r149 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 2)]
private noncomputable def I_r149 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 918140787164), (918140787166, 918140787169), (918140787171, 918140787182), (918140787186, 918140787187), (918140787189, 918140787192), (918140787194, 918140787195), (997185575685, 997185575686), (997185575688, 997185575691), (997185575693, 997185575694), (997185575698, 997185575709), (997185575711, 997185575714), (997185575716, 1915326362849), (1915326362851, 1915326362854), (1915326362856, 1915326362867), (1915326362871, 1915326362872), (1915326362874, 1915326362877), (1915326362879, 1915326362880)]
private noncomputable def V_r149 : PLift (RootS F_r149 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 2)] I_r149 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w167 : PLift ((goW PATS 3 F_r149 (pp F_r149) (ps F_r149) 39 0 I_r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r149 39 0 3 :=
  (runS hP V_r149.down c_w167.down (by decide) (by decide))

private noncomputable def F_r150 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 3)]
private noncomputable def I_r150 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 33972570410024), (33972570410026, 33972570410029), (33972570410031, 33972570410042), (33972570410046, 33972570410047), (33972570410049, 33972570410052), (33972570410054, 33972570410055), (36895866300345, 36895866300346), (36895866300348, 36895866300351), (36895866300353, 36895866300354), (36895866300358, 36895866300369), (36895866300371, 36895866300374), (36895866300376, 70868436710369), (70868436710371, 70868436710374), (70868436710376, 70868436710387), (70868436710391, 70868436710392), (70868436710394, 70868436710397), (70868436710399, 70868436710400)]
private noncomputable def V_r150 : PLift (RootS F_r150 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 3)] I_r150 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w168 : PLift ((goW PATS 3 F_r150 (pp F_r150) (ps F_r150) 39 0 I_r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r150 39 0 3 :=
  (runS hP V_r150.down c_w168.down (by decide) (by decide))

private noncomputable def F_r151 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 4)]
private noncomputable def I_r151 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 33972570410024), (33972570410026, 33972570410029), (33972570410031, 33972570410042), (33972570410046, 33972570410047), (33972570410049, 33972570410052), (33972570410054, 33972570410055), (36895866300345, 36895866300346), (36895866300348, 36895866300351), (36895866300353, 36895866300354), (36895866300358, 36895866300369), (36895866300371, 36895866300374), (36895866300376, 70868436710369), (70868436710371, 70868436710374), (70868436710376, 70868436710387), (70868436710391, 70868436710392), (70868436710394, 70868436710397), (70868436710399, 70868436710400)]
private noncomputable def V_r151 : PLift (RootS F_r151 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 3)] I_r151 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w169 : PLift ((goW PATS 3 F_r151 (pp F_r151) (ps F_r151) 39 0 I_r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r151 39 0 3 :=
  (runS hP V_r151.down c_w169.down (by decide) (by decide))

private noncomputable def F_r152 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 1)]
private noncomputable def I_r152 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 768164650274), (768164650276, 768164650279), (768164650281, 768164650292), (768164650296, 768164650297), (768164650299, 768164650302), (768164650304, 768164650305), (835479806655, 835479806656), (835479806658, 835479806661), (835479806663, 835479806664), (835479806668, 835479806679), (835479806681, 835479806684), (835479806686, 1603644456929), (1603644456931, 1603644456934), (1603644456936, 1603644456947), (1603644456951, 1603644456952), (1603644456954, 1603644456957), (1603644456959, 1603644456960)]
private noncomputable def V_r152 : PLift (RootS F_r152 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 1)] I_r152 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w170 : PLift ((goW PATS 3 F_r152 (pp F_r152) (ps F_r152) 39 0 I_r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r152 39 0 3 :=
  (runS hP V_r152.down c_w170.down (by decide) (by decide))

private noncomputable def F_r153 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)]
private noncomputable def I_r153 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r153 : PLift (RootS F_r153 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r153 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w171 : PLift ((goW PATS 3 F_r153 (pp F_r153) (ps F_r153) 39 0 I_r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r153 39 0 3 :=
  (runS hP V_r153.down c_w171.down (by decide) (by decide))

private noncomputable def F_r154 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 3)]
private noncomputable def I_r154 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r154 : PLift (RootS F_r154 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r154 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w172 : PLift ((goW PATS 3 F_r154 (pp F_r154) (ps F_r154) 39 0 I_r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r154 39 0 3 :=
  (runS hP V_r154.down c_w172.down (by decide) (by decide))

private noncomputable def F_r155 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 4), (37, 1)]
private noncomputable def I_r155 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 23813156252864), (23813156252866, 23813156252869), (23813156252871, 23813156252882), (23813156252886, 23813156252887), (23813156252889, 23813156252892), (23813156252894, 23813156252895), (25899874006305, 25899874006306), (25899874006308, 25899874006311), (25899874006313, 25899874006314), (25899874006318, 25899874006329), (25899874006331, 25899874006334), (25899874006336, 49713030259169), (49713030259171, 49713030259174), (49713030259176, 49713030259187), (49713030259191, 49713030259192), (49713030259194, 49713030259197), (49713030259199, 49713030259200)]
private noncomputable def V_r155 : PLift (RootS F_r155 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 4), (37, 1)] I_r155 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w173 : PLift ((goW PATS 3 F_r155 (pp F_r155) (ps F_r155) 39 0 I_r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r155 39 0 3 :=
  (runS hP V_r155.down c_w173.down (by decide) (by decide))

private noncomputable def F_r156 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 4), (37, 2)]
private noncomputable def I_r156 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r156 : PLift (RootS F_r156 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r156 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w174 : PLift ((goW PATS 3 F_r156 (pp F_r156) (ps F_r156) 39 0 I_r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r156 39 0 3 :=
  (runS hP V_r156.down c_w174.down (by decide) (by decide))

private noncomputable def F_r157 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 5), (37, 1)]
private noncomputable def I_r157 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 738207895933154), (738207895933156, 738207895933159), (738207895933161, 738207895933172), (738207895933176, 738207895933177), (738207895933179, 738207895933182), (738207895933184, 738207895933185), (802896094195455, 802896094195456), (802896094195458, 802896094195461), (802896094195463, 802896094195464), (802896094195468, 802896094195479), (802896094195481, 802896094195484), (802896094195486, 1541103990128609), (1541103990128611, 1541103990128614), (1541103990128616, 1541103990128627), (1541103990128631, 1541103990128632), (1541103990128634, 1541103990128637), (1541103990128639, 1541103990128640)]
private noncomputable def V_r157 : PLift (RootS F_r157 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 5), (37, 1)] I_r157 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w175 : PLift ((goW PATS 3 F_r157 (pp F_r157) (ps F_r157) 39 0 I_r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r157 39 0 3 :=
  (runS hP V_r157.down c_w175.down (by decide) (by decide))

private noncomputable def F_r158 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r158 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 18414355064), (18414355066, 18414355069), (18414355071, 18414355082), (18414355086, 18414355087), (18414355089, 18414355092), (18414355094, 18414355095), (19995874665, 19995874666), (19995874668, 19995874671), (19995874673, 19995874674), (19995874678, 19995874689), (19995874691, 19995874694), (19995874696, 38410229729), (38410229731, 38410229734), (38410229736, 38410229747), (38410229751, 38410229752), (38410229754, 38410229757), (38410229759, 38410229760)]
private noncomputable def V_r158 : PLift (RootS F_r158 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 1)] I_r158 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w176 : PLift ((goW PATS 3 F_r158 (pp F_r158) (ps F_r158) 39 43 I_r158 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w177 : PLift ((goW PATS 3 F_r158 (pp F_r158) (ps F_r158) 43 0 I_r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r158 39 0 3 :=
  (ext_split (runS hP V_r158.down c_w176.down (by decide) (by decide)) (runS hP V_r158.down c_w177.down (by decide) (by decide)))

private noncomputable def F_r159 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 2)]
private noncomputable def I_r159 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 682341934004), (682341934006, 682341934009), (682341934011, 682341934022), (682341934026, 682341934027), (682341934029, 682341934032), (682341934034, 682341934035), (739847362605, 739847362606), (739847362608, 739847362611), (739847362613, 739847362614), (739847362618, 739847362629), (739847362631, 739847362634), (739847362636, 1422189296609), (1422189296611, 1422189296614), (1422189296616, 1422189296627), (1422189296631, 1422189296632), (1422189296634, 1422189296637), (1422189296639, 1422189296640)]
private noncomputable def V_r159 : PLift (RootS F_r159 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 2)] I_r159 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w178 : PLift ((goW PATS 3 F_r159 (pp F_r159) (ps F_r159) 39 0 I_r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r159 39 0 3 :=
  (runS hP V_r159.down c_w178.down (by decide) (by decide))

private noncomputable def F_r160 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 3)]
private noncomputable def I_r160 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 25247662354784), (25247662354786, 25247662354789), (25247662354791, 25247662354802), (25247662354806, 25247662354807), (25247662354809, 25247662354812), (25247662354814, 25247662354815), (27374352416385, 27374352416386), (27374352416388, 27374352416391), (27374352416393, 27374352416394), (27374352416398, 27374352416409), (27374352416411, 27374352416414), (27374352416416, 52622014771169), (52622014771171, 52622014771174), (52622014771176, 52622014771187), (52622014771191, 52622014771192), (52622014771194, 52622014771197), (52622014771199, 52622014771200)]
private noncomputable def V_r160 : PLift (RootS F_r160 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 3)] I_r160 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w179 : PLift ((goW PATS 3 F_r160 (pp F_r160) (ps F_r160) 39 0 I_r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r160 39 0 3 :=
  (runS hP V_r160.down c_w179.down (by decide) (by decide))

private noncomputable def F_r161 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 4)]
private noncomputable def I_r161 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 25247662354784), (25247662354786, 25247662354789), (25247662354791, 25247662354802), (25247662354806, 25247662354807), (25247662354809, 25247662354812), (25247662354814, 25247662354815), (27374352416385, 27374352416386), (27374352416388, 27374352416391), (27374352416393, 27374352416394), (27374352416398, 27374352416409), (27374352416411, 27374352416414), (27374352416416, 52622014771169), (52622014771171, 52622014771174), (52622014771176, 52622014771187), (52622014771191, 52622014771192), (52622014771194, 52622014771197), (52622014771199, 52622014771200)]
private noncomputable def V_r161 : PLift (RootS F_r161 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 3)] I_r161 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w180 : PLift ((goW PATS 3 F_r161 (pp F_r161) (ps F_r161) 39 0 I_r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r161 39 0 3 :=
  (runS hP V_r161.down c_w180.down (by decide) (by decide))

private noncomputable def F_r162 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 1)]
private noncomputable def I_r162 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 572045327594), (572045327596, 572045327599), (572045327601, 572045327612), (572045327616, 572045327617), (572045327619, 572045327622), (572045327624, 572045327625), (619872114615, 619872114616), (619872114618, 619872114621), (619872114623, 619872114624), (619872114628, 619872114639), (619872114641, 619872114644), (619872114646, 1191917442209), (1191917442211, 1191917442214), (1191917442216, 1191917442227), (1191917442231, 1191917442232), (1191917442234, 1191917442237), (1191917442239, 1191917442240)]
private noncomputable def V_r162 : PLift (RootS F_r162 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 1)] I_r162 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w181 : PLift ((goW PATS 3 F_r162 (pp F_r162) (ps F_r162) 39 0 I_r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r162 39 0 3 :=
  (runS hP V_r162.down c_w181.down (by decide) (by decide))

private noncomputable def F_r163 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)]
private noncomputable def I_r163 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r163 : PLift (RootS F_r163 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r163 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w182 : PLift ((goW PATS 3 F_r163 (pp F_r163) (ps F_r163) 39 0 I_r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r163 39 0 3 :=
  (runS hP V_r163.down c_w182.down (by decide) (by decide))

private noncomputable def F_r164 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 3)]
private noncomputable def I_r164 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r164 : PLift (RootS F_r164 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r164 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w183 : PLift ((goW PATS 3 F_r164 (pp F_r164) (ps F_r164) 39 0 I_r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r164 39 0 3 :=
  (runS hP V_r164.down c_w183.down (by decide) (by decide))

private noncomputable def F_r165 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 1)]
private noncomputable def I_r165 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 17734605476024), (17734605476026, 17734605476029), (17734605476031, 17734605476042), (17734605476046, 17734605476047), (17734605476049, 17734605476052), (17734605476054, 17734605476055), (19216035553065, 19216035553066), (19216035553068, 19216035553071), (19216035553073, 19216035553074), (19216035553078, 19216035553089), (19216035553091, 19216035553094), (19216035553096, 36950641029089), (36950641029091, 36950641029094), (36950641029096, 36950641029107), (36950641029111, 36950641029112), (36950641029114, 36950641029117), (36950641029119, 36950641029120)]
private noncomputable def V_r165 : PLift (RootS F_r165 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 1)] I_r165 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w184 : PLift ((goW PATS 3 F_r165 (pp F_r165) (ps F_r165) 39 0 I_r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r165 39 0 3 :=
  (runS hP V_r165.down c_w184.down (by decide) (by decide))

private noncomputable def F_r166 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 2)]
private noncomputable def I_r166 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r166 : PLift (RootS F_r166 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r166 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w185 : PLift ((goW PATS 3 F_r166 (pp F_r166) (ps F_r166) 39 0 I_r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r166 39 0 3 :=
  (runS hP V_r166.down c_w185.down (by decide) (by decide))

private noncomputable def F_r167 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 4), (37, 1)]
private noncomputable def I_r167 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 17734605476024), (17734605476026, 17734605476029), (17734605476031, 17734605476042), (17734605476046, 17734605476047), (17734605476049, 17734605476052), (17734605476054, 17734605476055), (19216035553065, 19216035553066), (19216035553068, 19216035553071), (19216035553073, 19216035553074), (19216035553078, 19216035553089), (19216035553091, 19216035553094), (19216035553096, 36950641029089), (36950641029091, 36950641029094), (36950641029096, 36950641029107), (36950641029111, 36950641029112), (36950641029114, 36950641029117), (36950641029119, 36950641029120)]
private noncomputable def V_r167 : PLift (RootS F_r167 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 1)] I_r167 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w186 : PLift ((goW PATS 3 F_r167 (pp F_r167) (ps F_r167) 39 0 I_r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r167 39 0 3 :=
  (runS hP V_r167.down c_w186.down (by decide) (by decide))

private noncomputable def F_r168 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r168 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 423599625074), (423599625076, 423599625079), (423599625081, 423599625092), (423599625096, 423599625097), (423599625099, 423599625102), (423599625104, 423599625105), (459905117295, 459905117296), (459905117298, 459905117301), (459905117303, 459905117304), (459905117308, 459905117319), (459905117321, 459905117324), (459905117326, 883504742369), (883504742371, 883504742374), (883504742376, 883504742387), (883504742391, 883504742392), (883504742394, 883504742397), (883504742399, 883504742400)]
private noncomputable def V_r168 : PLift (RootS F_r168 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 1)] I_r168 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w187 : PLift ((goW PATS 3 F_r168 (pp F_r168) (ps F_r168) 39 0 I_r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r168 39 0 3 :=
  (runS hP V_r168.down c_w187.down (by decide) (by decide))

private noncomputable def F_r169 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)]
private noncomputable def I_r169 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r169 : PLift (RootS F_r169 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r169 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w188 : PLift ((goW PATS 3 F_r169 (pp F_r169) (ps F_r169) 39 0 I_r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r169 39 0 3 :=
  (runS hP V_r169.down c_w188.down (by decide) (by decide))

private noncomputable def F_r170 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 3)]
private noncomputable def I_r170 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r170 : PLift (RootS F_r170 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r170 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w189 : PLift ((goW PATS 3 F_r170 (pp F_r170) (ps F_r170) 39 0 I_r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r170 39 0 3 :=
  (runS hP V_r170.down c_w189.down (by decide) (by decide))

private noncomputable def F_r171 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)]
private noncomputable def I_r171 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r171 : PLift (RootS F_r171 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r171 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w190 : PLift ((goW PATS 3 F_r171 (pp F_r171) (ps F_r171) 39 0 I_r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r171 39 0 3 :=
  (runS hP V_r171.down c_w190.down (by decide) (by decide))

private noncomputable def F_r172 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 2)]
private noncomputable def I_r172 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r172 : PLift (RootS F_r172 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r172 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w191 : PLift ((goW PATS 3 F_r172 (pp F_r172) (ps F_r172) 39 0 I_r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r172 39 0 3 :=
  (runS hP V_r172.down c_w191.down (by decide) (by decide))

private noncomputable def F_r173 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 3), (37, 1)]
private noncomputable def I_r173 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r173 : PLift (RootS F_r173 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r173 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w192 : PLift ((goW PATS 3 F_r173 (pp F_r173) (ps F_r173) 39 0 I_r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r173 39 0 3 :=
  (runS hP V_r173.down c_w192.down (by decide) (by decide))

private noncomputable def F_r174 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 3), (37, 2)]
private noncomputable def I_r174 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r174 : PLift (RootS F_r174 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r174 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w193 : PLift ((goW PATS 3 F_r174 (pp F_r174) (ps F_r174) 39 0 I_r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r174 39 0 3 :=
  (runS hP V_r174.down c_w193.down (by decide) (by decide))

private noncomputable def F_r175 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 4), (37, 1)]
private noncomputable def I_r175 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r175 : PLift (RootS F_r175 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r175 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w194 : PLift ((goW PATS 3 F_r175 (pp F_r175) (ps F_r175) 39 0 I_r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r175 39 0 3 :=
  (runS hP V_r175.down c_w194.down (by decide) (by decide))

private noncomputable def F_r176 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 1), (37, 1)]
private noncomputable def I_r176 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 9742860835304), (9742860835306, 9742860835309), (9742860835311, 9742860835322), (9742860835326, 9742860835327), (9742860835329, 9742860835332), (9742860835334, 9742860835335), (10577817697785, 10577817697786), (10577817697788, 10577817697791), (10577817697793, 10577817697794), (10577817697798, 10577817697809), (10577817697811, 10577817697814), (10577817697816, 20320678533089), (20320678533091, 20320678533094), (20320678533096, 20320678533107), (20320678533111, 20320678533112), (20320678533114, 20320678533117), (20320678533119, 20320678533120)]
private noncomputable def V_r176 : PLift (RootS F_r176 [(3, 1), (5, 1), (13, 3), (23, 4), (31, 1), (37, 1)] I_r176 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w195 : PLift ((goW PATS 3 F_r176 (pp F_r176) (ps F_r176) 39 0 I_r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r176 39 0 3 :=
  (runS hP V_r176.down c_w195.down (by decide) (by decide))

private noncomputable def F_r177 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 1), (37, 2)]
private noncomputable def I_r177 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r177 : PLift (RootS F_r177 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r177 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w196 : PLift ((goW PATS 3 F_r177 (pp F_r177) (ps F_r177) 39 0 I_r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r177 39 0 3 :=
  (runS hP V_r177.down c_w196.down (by decide) (by decide))

private noncomputable def F_r178 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 1), (37, 3)]
private noncomputable def I_r178 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r178 : PLift (RootS F_r178 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r178 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w197 : PLift ((goW PATS 3 F_r178 (pp F_r178) (ps F_r178) 39 0 I_r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r178 39 0 3 :=
  (runS hP V_r178.down c_w197.down (by decide) (by decide))

private noncomputable def F_r179 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 2), (37, 1)]
private noncomputable def I_r179 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r179 : PLift (RootS F_r179 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r179 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w198 : PLift ((goW PATS 3 F_r179 (pp F_r179) (ps F_r179) 39 0 I_r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r179 39 0 3 :=
  (runS hP V_r179.down c_w198.down (by decide) (by decide))

private noncomputable def F_r180 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 2), (37, 2)]
private noncomputable def I_r180 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r180 : PLift (RootS F_r180 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r180 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w199 : PLift ((goW PATS 3 F_r180 (pp F_r180) (ps F_r180) 39 0 I_r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r180 39 0 3 :=
  (runS hP V_r180.down c_w199.down (by decide) (by decide))

private noncomputable def F_r181 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 3), (37, 1)]
private noncomputable def I_r181 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r181 : PLift (RootS F_r181 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r181 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w200 : PLift ((goW PATS 3 F_r181 (pp F_r181) (ps F_r181) 39 0 I_r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r181 39 0 3 :=
  (runS hP V_r181.down c_w200.down (by decide) (by decide))

private noncomputable def F_r182 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 5), (31, 1), (37, 1)]
private noncomputable def I_r182 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 224085868670594), (224085868670596, 224085868670599), (224085868670601, 224085868670612), (224085868670616, 224085868670617), (224085868670619, 224085868670622), (224085868670624, 224085868670625), (243289807049055, 243289807049056), (243289807049058, 243289807049061), (243289807049063, 243289807049064), (243289807049068, 243289807049079), (243289807049081, 243289807049084), (243289807049086, 467375675719649), (467375675719651, 467375675719654), (467375675719656, 467375675719667), (467375675719671, 467375675719672), (467375675719674, 467375675719677), (467375675719679, 467375675719680)]
private noncomputable def V_r182 : PLift (RootS F_r182 [(3, 1), (5, 1), (13, 3), (23, 5), (31, 1), (37, 1)] I_r182 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w201 : PLift ((goW PATS 3 F_r182 (pp F_r182) (ps F_r182) 39 0 I_r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r182 39 0 3 :=
  (runS hP V_r182.down c_w201.down (by decide) (by decide))

private noncomputable def F_r183 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 5), (31, 1), (37, 2)]
private noncomputable def I_r183 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r183 : PLift (RootS F_r183 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r183 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w202 : PLift ((goW PATS 3 F_r183 (pp F_r183) (ps F_r183) 39 0 I_r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r183 39 0 3 :=
  (runS hP V_r183.down c_w202.down (by decide) (by decide))

private noncomputable def F_r184 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 5), (31, 2), (37, 1)]
private noncomputable def I_r184 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r184 : PLift (RootS F_r184 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r184 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w203 : PLift ((goW PATS 3 F_r184 (pp F_r184) (ps F_r184) 39 0 I_r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r184 39 0 3 :=
  (runS hP V_r184.down c_w203.down (by decide) (by decide))

private noncomputable def F_r185 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 3), (23, 6), (31, 1), (37, 1)]
private noncomputable def I_r185 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 224085868670594), (224085868670596, 224085868670599), (224085868670601, 224085868670612), (224085868670616, 224085868670617), (224085868670619, 224085868670622), (224085868670624, 224085868670625), (243289807049055, 243289807049056), (243289807049058, 243289807049061), (243289807049063, 243289807049064), (243289807049068, 243289807049079), (243289807049081, 243289807049084), (243289807049086, 467375675719649), (467375675719651, 467375675719654), (467375675719656, 467375675719667), (467375675719671, 467375675719672), (467375675719674, 467375675719677), (467375675719679, 467375675719680)]
private noncomputable def V_r185 : PLift (RootS F_r185 [(3, 1), (5, 1), (13, 3), (23, 5), (31, 1), (37, 1)] I_r185 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w204 : PLift ((goW PATS 3 F_r185 (pp F_r185) (ps F_r185) 39 0 I_r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r185 39 0 3 :=
  (runS hP V_r185.down c_w204.down (by decide) (by decide))

private noncomputable def F_r186 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r186 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 10369555310), (10369555312, 10369555315), (10369555317, 10369555328), (10369555332, 10369555333), (10369555335, 10369555338), (10369555340, 10369555341), (11302016115, 11302016116), (11302016118, 11302016121), (11302016123, 11302016124), (11302016128, 11302016139), (11302016141, 11302016144), (11302016146, 21671571425), (21671571427, 21671571430), (21671571432, 21671571443), (21671571447, 21671571448), (21671571450, 21671571453), (21671571455, 21671571456)]
private noncomputable def V_r186 : PLift (RootS F_r186 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 1)] I_r186 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w205 : PLift ((goW PATS 3 F_r186 (pp F_r186) (ps F_r186) 39 43 I_r186 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w206 : PLift ((goW PATS 3 F_r186 (pp F_r186) (ps F_r186) 43 0 I_r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r186 39 0 3 :=
  (ext_split (runS hP V_r186.down c_w205.down (by decide) (by decide)) (runS hP V_r186.down c_w206.down (by decide) (by decide)))

private noncomputable def F_r187 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r187 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 384243852098), (384243852100, 384243852103), (384243852105, 384243852116), (384243852120, 384243852121), (384243852123, 384243852126), (384243852128, 384243852129), (418174596255, 418174596256), (418174596258, 418174596261), (418174596263, 418174596264), (418174596268, 418174596279), (418174596281, 418174596284), (418174596286, 802418448353), (802418448355, 802418448358), (802418448360, 802418448371), (802418448375, 802418448376), (802418448378, 802418448381), (802418448383, 802418448384)]
private noncomputable def V_r187 : PLift (RootS F_r187 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 2)] I_r187 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w207 : PLift ((goW PATS 3 F_r187 (pp F_r187) (ps F_r187) 39 0 I_r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r187 39 0 3 :=
  (runS hP V_r187.down c_w207.down (by decide) (by decide))

private noncomputable def F_r188 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 3)]
private noncomputable def I_r188 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 14217592833254), (14217592833256, 14217592833259), (14217592833261, 14217592833272), (14217592833276, 14217592833277), (14217592833279, 14217592833282), (14217592833284, 14217592833285), (15472460061435, 15472460061436), (15472460061438, 15472460061441), (15472460061443, 15472460061444), (15472460061448, 15472460061459), (15472460061461, 15472460061464), (15472460061466, 29690052894689), (29690052894691, 29690052894694), (29690052894696, 29690052894707), (29690052894711, 29690052894712), (29690052894714, 29690052894717), (29690052894719, 29690052894720)]
private noncomputable def V_r188 : PLift (RootS F_r188 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 3)] I_r188 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w208 : PLift ((goW PATS 3 F_r188 (pp F_r188) (ps F_r188) 39 0 I_r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r188 39 0 3 :=
  (runS hP V_r188.down c_w208.down (by decide) (by decide))

private noncomputable def F_r189 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 4)]
private noncomputable def I_r189 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 526051505136026), (526051505136028, 526051505136031), (526051505136033, 526051505136044), (526051505136048, 526051505136049), (526051505136051, 526051505136054), (526051505136056, 526051505136057), (572481022273095, 572481022273096), (572481022273098, 572481022273101), (572481022273103, 572481022273104), (572481022273108, 572481022273119), (572481022273121, 572481022273124), (572481022273126, 1098532527409121), (1098532527409123, 1098532527409126), (1098532527409128, 1098532527409139), (1098532527409143, 1098532527409144), (1098532527409146, 1098532527409149), (1098532527409151, 1098532527409152)]
private noncomputable def V_r189 : PLift (RootS F_r189 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 4)] I_r189 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w209 : PLift ((goW PATS 3 F_r189 (pp F_r189) (ps F_r189) 39 0 I_r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r189 39 0 3 :=
  (runS hP V_r189.down c_w209.down (by decide) (by decide))

private noncomputable def F_r190 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r190 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 322133452148), (322133452150, 322133452153), (322133452155, 322133452166), (322133452170, 322133452171), (322133452173, 322133452176), (322133452178, 322133452179), (350362499565, 350362499566), (350362499568, 350362499571), (350362499573, 350362499574), (350362499578, 350362499589), (350362499591, 350362499594), (350362499596, 672495951713), (672495951715, 672495951718), (672495951720, 672495951731), (672495951735, 672495951736), (672495951738, 672495951741), (672495951743, 672495951744)]
private noncomputable def V_r190 : PLift (RootS F_r190 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 2), (37, 1)] I_r190 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w210 : PLift ((goW PATS 3 F_r190 (pp F_r190) (ps F_r190) 39 0 I_r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r190 39 0 3 :=
  (runS hP V_r190.down c_w210.down (by decide) (by decide))

private noncomputable def F_r191 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 2), (37, 2)]
private noncomputable def I_r191 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 11936634992480), (11936634992482, 11936634992485), (11936634992487, 11936634992498), (11936634992502, 11936634992503), (11936634992505, 11936634992508), (11936634992510, 11936634992511), (12963412483905, 12963412483906), (12963412483908, 12963412483911), (12963412483913, 12963412483914), (12963412483918, 12963412483929), (12963412483931, 12963412483934), (12963412483936, 24900047476385), (24900047476387, 24900047476390), (24900047476392, 24900047476403), (24900047476407, 24900047476408), (24900047476410, 24900047476413), (24900047476415, 24900047476416)]
private noncomputable def V_r191 : PLift (RootS F_r191 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 2), (37, 2)] I_r191 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w211 : PLift ((goW PATS 3 F_r191 (pp F_r191) (ps F_r191) 39 0 I_r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r191 39 0 3 :=
  (runS hP V_r191.down c_w211.down (by decide) (by decide))

private noncomputable def F_r192 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 2), (37, 3)]
private noncomputable def I_r192 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 33972570410024), (33972570410026, 33972570410029), (33972570410031, 33972570410042), (33972570410046, 33972570410047), (33972570410049, 33972570410052), (33972570410054, 33972570410055), (36895866300345, 36895866300346), (36895866300348, 36895866300351), (36895866300353, 36895866300354), (36895866300358, 36895866300369), (36895866300371, 36895866300374), (36895866300376, 70868436710369), (70868436710371, 70868436710374), (70868436710376, 70868436710387), (70868436710391, 70868436710392), (70868436710394, 70868436710397), (70868436710399, 70868436710400)]
private noncomputable def V_r192 : PLift (RootS F_r192 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 3)] I_r192 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w212 : PLift ((goW PATS 3 F_r192 (pp F_r192) (ps F_r192) 39 0 I_r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r192 39 0 3 :=
  (runS hP V_r192.down c_w212.down (by decide) (by decide))

private noncomputable def F_r193 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 3), (37, 1)]
private noncomputable def I_r193 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 9986814254126), (9986814254128, 9986814254131), (9986814254133, 9986814254144), (9986814254148, 9986814254149), (9986814254151, 9986814254154), (9986814254156, 9986814254157), (10861237486515, 10861237486516), (10861237486518, 10861237486521), (10861237486523, 10861237486524), (10861237486528, 10861237486539), (10861237486541, 10861237486544), (10861237486546, 20848051740641), (20848051740643, 20848051740646), (20848051740648, 20848051740659), (20848051740663, 20848051740664), (20848051740666, 20848051740669), (20848051740671, 20848051740672)]
private noncomputable def V_r193 : PLift (RootS F_r193 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 3), (37, 1)] I_r193 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w213 : PLift ((goW PATS 3 F_r193 (pp F_r193) (ps F_r193) 39 0 I_r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r193 39 0 3 :=
  (runS hP V_r193.down c_w213.down (by decide) (by decide))

private noncomputable def F_r194 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 3), (37, 2)]
private noncomputable def I_r194 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r194 : PLift (RootS F_r194 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r194 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w214 : PLift ((goW PATS 3 F_r194 (pp F_r194) (ps F_r194) 39 0 I_r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r194 39 0 3 :=
  (runS hP V_r194.down c_w214.down (by decide) (by decide))

private noncomputable def F_r195 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 3), (37, 3)]
private noncomputable def I_r195 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r195 : PLift (RootS F_r195 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r195 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w215 : PLift ((goW PATS 3 F_r195 (pp F_r195) (ps F_r195) 39 0 I_r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r195 39 0 3 :=
  (runS hP V_r195.down c_w215.down (by decide) (by decide))

private noncomputable def F_r196 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 4), (37, 1)]
private noncomputable def I_r196 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 309591919115444), (309591919115446, 309591919115449), (309591919115451, 309591919115462), (309591919115466, 309591919115467), (309591919115469, 309591919115472), (309591919115474, 309591919115475), (336698362081965, 336698362081966), (336698362081968, 336698362081971), (336698362081973, 336698362081974), (336698362081978, 336698362081989), (336698362081991, 336698362081994), (336698362081996, 646290281197409), (646290281197411, 646290281197414), (646290281197416, 646290281197427), (646290281197431, 646290281197432), (646290281197434, 646290281197437), (646290281197439, 646290281197440)]
private noncomputable def V_r196 : PLift (RootS F_r196 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 4), (37, 1)] I_r196 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w216 : PLift ((goW PATS 3 F_r196 (pp F_r196) (ps F_r196) 39 0 I_r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r196 39 0 3 :=
  (runS hP V_r196.down c_w216.down (by decide) (by decide))

private noncomputable def F_r197 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 4), (37, 2)]
private noncomputable def I_r197 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r197 : PLift (RootS F_r197 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r197 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w217 : PLift ((goW PATS 3 F_r197 (pp F_r197) (ps F_r197) 39 0 I_r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r197 39 0 3 :=
  (runS hP V_r197.down c_w217.down (by decide) (by decide))

private noncomputable def F_r198 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 5), (37, 1)]
private noncomputable def I_r198 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 309591919115444), (309591919115446, 309591919115449), (309591919115451, 309591919115462), (309591919115466, 309591919115467), (309591919115469, 309591919115472), (309591919115474, 309591919115475), (336698362081965, 336698362081966), (336698362081968, 336698362081971), (336698362081973, 336698362081974), (336698362081978, 336698362081989), (336698362081991, 336698362081994), (336698362081996, 646290281197409), (646290281197411, 646290281197414), (646290281197416, 646290281197427), (646290281197431, 646290281197432), (646290281197434, 646290281197437), (646290281197439, 646290281197440)]
private noncomputable def V_r198 : PLift (RootS F_r198 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 4), (37, 1)] I_r198 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w218 : PLift ((goW PATS 3 F_r198 (pp F_r198) (ps F_r198) 39 0 I_r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r198 39 0 3 :=
  (runS hP V_r198.down c_w218.down (by decide) (by decide))

private noncomputable def F_r199 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r199 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 239402754956), (239402754958, 239402754961), (239402754963, 239402754974), (239402754978, 239402754979), (239402754981, 239402754984), (239402754986, 239402754987), (259946370645, 259946370646), (259946370648, 259946370651), (259946370653, 259946370654), (259946370658, 259946370669), (259946370671, 259946370674), (259946370676, 499349125601), (499349125603, 499349125606), (499349125608, 499349125619), (499349125623, 499349125624), (499349125626, 499349125629), (499349125631, 499349125632)]
private noncomputable def V_r199 : PLift (RootS F_r199 [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 1)] I_r199 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w219 : PLift ((goW PATS 3 F_r199 (pp F_r199) (ps F_r199) 39 0 I_r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r199 39 0 3 :=
  (runS hP V_r199.down c_w219.down (by decide) (by decide))

private noncomputable def F_r200 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 2)]
private noncomputable def I_r200 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 8871042700952), (8871042700954, 8871042700957), (8871042700959, 8871042700970), (8871042700974, 8871042700975), (8871042700977, 8871042700980), (8871042700982, 8871042700983), (9618015713865, 9618015713866), (9618015713868, 9618015713871), (9618015713873, 9618015713874), (9618015713878, 9618015713889), (9618015713891, 9618015713894), (9618015713896, 18489058414817), (18489058414819, 18489058414822), (18489058414824, 18489058414835), (18489058414839, 18489058414840), (18489058414842, 18489058414845), (18489058414847, 18489058414848)]
private noncomputable def V_r200 : PLift (RootS F_r200 [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 2)] I_r200 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w220 : PLift ((goW PATS 3 F_r200 (pp F_r200) (ps F_r200) 39 0 I_r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r200 39 0 3 :=
  (runS hP V_r200.down c_w220.down (by decide) (by decide))

private noncomputable def F_r201 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 3)]
private noncomputable def I_r201 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 25247662354784), (25247662354786, 25247662354789), (25247662354791, 25247662354802), (25247662354806, 25247662354807), (25247662354809, 25247662354812), (25247662354814, 25247662354815), (27374352416385, 27374352416386), (27374352416388, 27374352416391), (27374352416393, 27374352416394), (27374352416398, 27374352416409), (27374352416411, 27374352416414), (27374352416416, 52622014771169), (52622014771171, 52622014771174), (52622014771176, 52622014771187), (52622014771191, 52622014771192), (52622014771194, 52622014771197), (52622014771199, 52622014771200)]
private noncomputable def V_r201 : PLift (RootS F_r201 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 3)] I_r201 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w221 : PLift ((goW PATS 3 F_r201 (pp F_r201) (ps F_r201) 39 0 I_r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n201 (hP : PatsOK PATS) : Ext F_r201 39 0 3 :=
  (runS hP V_r201.down c_w221.down (by decide) (by decide))

private noncomputable def F_r202 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 4)]
private noncomputable def I_r202 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 25247662354784), (25247662354786, 25247662354789), (25247662354791, 25247662354802), (25247662354806, 25247662354807), (25247662354809, 25247662354812), (25247662354814, 25247662354815), (27374352416385, 27374352416386), (27374352416388, 27374352416391), (27374352416393, 27374352416394), (27374352416398, 27374352416409), (27374352416411, 27374352416414), (27374352416416, 52622014771169), (52622014771171, 52622014771174), (52622014771176, 52622014771187), (52622014771191, 52622014771192), (52622014771194, 52622014771197), (52622014771199, 52622014771200)]
private noncomputable def V_r202 : PLift (RootS F_r202 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 3)] I_r202 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w222 : PLift ((goW PATS 3 F_r202 (pp F_r202) (ps F_r202) 39 0 I_r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n202 (hP : PatsOK PATS) : Ext F_r202 39 0 3 :=
  (runS hP V_r202.down c_w222.down (by decide) (by decide))

private noncomputable def F_r203 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 2), (37, 1)]
private noncomputable def I_r203 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 7437090064742), (7437090064744, 7437090064747), (7437090064749, 7437090064760), (7437090064764, 7437090064765), (7437090064767, 7437090064770), (7437090064772, 7437090064773), (8058337489995, 8058337489996), (8058337489998, 8058337490001), (8058337490003, 8058337490004), (8058337490008, 8058337490019), (8058337490021, 8058337490024), (8058337490026, 15495427554737), (15495427554739, 15495427554742), (15495427554744, 15495427554755), (15495427554759, 15495427554760), (15495427554762, 15495427554765), (15495427554767, 15495427554768)]
private noncomputable def V_r203 : PLift (RootS F_r203 [(3, 1), (5, 1), (13, 4), (23, 2), (31, 2), (37, 1)] I_r203 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w223 : PLift ((goW PATS 3 F_r203 (pp F_r203) (ps F_r203) 39 0 I_r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n203 (hP : PatsOK PATS) : Ext F_r203 39 0 3 :=
  (runS hP V_r203.down c_w223.down (by decide) (by decide))

private noncomputable def F_r204 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 2), (37, 2)]
private noncomputable def I_r204 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r204 : PLift (RootS F_r204 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r204 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w224 : PLift ((goW PATS 3 F_r204 (pp F_r204) (ps F_r204) 39 0 I_r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n204 (hP : PatsOK PATS) : Ext F_r204 39 0 3 :=
  (runS hP V_r204.down c_w224.down (by decide) (by decide))

private noncomputable def F_r205 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 2), (37, 3)]
private noncomputable def I_r205 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r205 : PLift (RootS F_r205 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r205 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w225 : PLift ((goW PATS 3 F_r205 (pp F_r205) (ps F_r205) 39 0 I_r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n205 (hP : PatsOK PATS) : Ext F_r205 39 0 3 :=
  (runS hP V_r205.down c_w225.down (by decide) (by decide))

private noncomputable def F_r206 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 3), (37, 1)]
private noncomputable def I_r206 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 17734605476024), (17734605476026, 17734605476029), (17734605476031, 17734605476042), (17734605476046, 17734605476047), (17734605476049, 17734605476052), (17734605476054, 17734605476055), (19216035553065, 19216035553066), (19216035553068, 19216035553071), (19216035553073, 19216035553074), (19216035553078, 19216035553089), (19216035553091, 19216035553094), (19216035553096, 36950641029089), (36950641029091, 36950641029094), (36950641029096, 36950641029107), (36950641029111, 36950641029112), (36950641029114, 36950641029117), (36950641029119, 36950641029120)]
private noncomputable def V_r206 : PLift (RootS F_r206 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 1)] I_r206 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w226 : PLift ((goW PATS 3 F_r206 (pp F_r206) (ps F_r206) 39 0 I_r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n206 (hP : PatsOK PATS) : Ext F_r206 39 0 3 :=
  (runS hP V_r206.down c_w226.down (by decide) (by decide))

private noncomputable def F_r207 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 3), (37, 2)]
private noncomputable def I_r207 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r207 : PLift (RootS F_r207 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r207 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w227 : PLift ((goW PATS 3 F_r207 (pp F_r207) (ps F_r207) 39 0 I_r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n207 (hP : PatsOK PATS) : Ext F_r207 39 0 3 :=
  (runS hP V_r207.down c_w227.down (by decide) (by decide))

private noncomputable def F_r208 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 4), (37, 1)]
private noncomputable def I_r208 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 17734605476024), (17734605476026, 17734605476029), (17734605476031, 17734605476042), (17734605476046, 17734605476047), (17734605476049, 17734605476052), (17734605476054, 17734605476055), (19216035553065, 19216035553066), (19216035553068, 19216035553071), (19216035553073, 19216035553074), (19216035553078, 19216035553089), (19216035553091, 19216035553094), (19216035553096, 36950641029089), (36950641029091, 36950641029094), (36950641029096, 36950641029107), (36950641029111, 36950641029112), (36950641029114, 36950641029117), (36950641029119, 36950641029120)]
private noncomputable def V_r208 : PLift (RootS F_r208 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 1)] I_r208 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w228 : PLift ((goW PATS 3 F_r208 (pp F_r208) (ps F_r208) 39 0 I_r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n208 (hP : PatsOK PATS) : Ext F_r208 39 0 3 :=
  (runS hP V_r208.down c_w228.down (by decide) (by decide))

private noncomputable def F_r209 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r209 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 5507166346814), (5507166346816, 5507166346819), (5507166346821, 5507166346832), (5507166346836, 5507166346837), (5507166346839, 5507166346842), (5507166346844, 5507166346845), (5978766524835, 5978766524836), (5978766524838, 5978766524841), (5978766524843, 5978766524844), (5978766524848, 5978766524859), (5978766524861, 5978766524864), (5978766524866, 11485932871649), (11485932871651, 11485932871654), (11485932871656, 11485932871667), (11485932871671, 11485932871672), (11485932871674, 11485932871677), (11485932871679, 11485932871680)]
private noncomputable def V_r209 : PLift (RootS F_r209 [(3, 1), (5, 1), (13, 4), (23, 3), (31, 1), (37, 1)] I_r209 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w229 : PLift ((goW PATS 3 F_r209 (pp F_r209) (ps F_r209) 39 0 I_r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n209 (hP : PatsOK PATS) : Ext F_r209 39 0 3 :=
  (runS hP V_r209.down c_w229.down (by decide) (by decide))

private noncomputable def F_r210 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 1), (37, 2)]
private noncomputable def I_r210 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r210 : PLift (RootS F_r210 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r210 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w230 : PLift ((goW PATS 3 F_r210 (pp F_r210) (ps F_r210) 39 0 I_r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n210 (hP : PatsOK PATS) : Ext F_r210 39 0 3 :=
  (runS hP V_r210.down c_w230.down (by decide) (by decide))

private noncomputable def F_r211 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 1), (37, 3)]
private noncomputable def I_r211 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r211 : PLift (RootS F_r211 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r211 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w231 : PLift ((goW PATS 3 F_r211 (pp F_r211) (ps F_r211) 39 0 I_r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n211 (hP : PatsOK PATS) : Ext F_r211 39 0 3 :=
  (runS hP V_r211.down c_w231.down (by decide) (by decide))

private noncomputable def F_r212 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 2), (37, 1)]
private noncomputable def I_r212 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r212 : PLift (RootS F_r212 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r212 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w232 : PLift ((goW PATS 3 F_r212 (pp F_r212) (ps F_r212) 39 0 I_r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n212 (hP : PatsOK PATS) : Ext F_r212 39 0 3 :=
  (runS hP V_r212.down c_w232.down (by decide) (by decide))

private noncomputable def F_r213 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 2), (37, 2)]
private noncomputable def I_r213 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r213 : PLift (RootS F_r213 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r213 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w233 : PLift ((goW PATS 3 F_r213 (pp F_r213) (ps F_r213) 39 0 I_r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n213 (hP : PatsOK PATS) : Ext F_r213 39 0 3 :=
  (runS hP V_r213.down c_w233.down (by decide) (by decide))

private noncomputable def F_r214 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 3), (37, 1)]
private noncomputable def I_r214 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r214 : PLift (RootS F_r214 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r214 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w234 : PLift ((goW PATS 3 F_r214 (pp F_r214) (ps F_r214) 39 0 I_r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n214 (hP : PatsOK PATS) : Ext F_r214 39 0 3 :=
  (runS hP V_r214.down c_w234.down (by decide) (by decide))

private noncomputable def F_r215 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 4), (31, 1), (37, 1)]
private noncomputable def I_r215 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 126665728959548), (126665728959550, 126665728959553), (126665728959555, 126665728959566), (126665728959570, 126665728959571), (126665728959573, 126665728959576), (126665728959578, 126665728959579), (137511630071205, 137511630071206), (137511630071208, 137511630071211), (137511630071213, 137511630071214), (137511630071218, 137511630071229), (137511630071231, 137511630071234), (137511630071236, 264177359030753), (264177359030755, 264177359030758), (264177359030760, 264177359030771), (264177359030775, 264177359030776), (264177359030778, 264177359030781), (264177359030783, 264177359030784)]
private noncomputable def V_r215 : PLift (RootS F_r215 [(3, 1), (5, 1), (13, 4), (23, 4), (31, 1), (37, 1)] I_r215 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w235 : PLift ((goW PATS 3 F_r215 (pp F_r215) (ps F_r215) 39 0 I_r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n215 (hP : PatsOK PATS) : Ext F_r215 39 0 3 :=
  (runS hP V_r215.down c_w235.down (by decide) (by decide))

private noncomputable def F_r216 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 4), (31, 1), (37, 2)]
private noncomputable def I_r216 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r216 : PLift (RootS F_r216 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r216 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w236 : PLift ((goW PATS 3 F_r216 (pp F_r216) (ps F_r216) 39 0 I_r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n216 (hP : PatsOK PATS) : Ext F_r216 39 0 3 :=
  (runS hP V_r216.down c_w236.down (by decide) (by decide))

private noncomputable def F_r217 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 4), (31, 2), (37, 1)]
private noncomputable def I_r217 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r217 : PLift (RootS F_r217 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r217 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w237 : PLift ((goW PATS 3 F_r217 (pp F_r217) (ps F_r217) 39 0 I_r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n217 (hP : PatsOK PATS) : Ext F_r217 39 0 3 :=
  (runS hP V_r217.down c_w237.down (by decide) (by decide))

private noncomputable def F_r218 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 4), (23, 5), (31, 1), (37, 1)]
private noncomputable def I_r218 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 126665728959548), (126665728959550, 126665728959553), (126665728959555, 126665728959566), (126665728959570, 126665728959571), (126665728959573, 126665728959576), (126665728959578, 126665728959579), (137511630071205, 137511630071206), (137511630071208, 137511630071211), (137511630071213, 137511630071214), (137511630071218, 137511630071229), (137511630071231, 137511630071234), (137511630071236, 264177359030753), (264177359030755, 264177359030758), (264177359030760, 264177359030771), (264177359030775, 264177359030776), (264177359030778, 264177359030781), (264177359030783, 264177359030784)]
private noncomputable def V_r218 : PLift (RootS F_r218 [(3, 1), (5, 1), (13, 4), (23, 4), (31, 1), (37, 1)] I_r218 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w238 : PLift ((goW PATS 3 F_r218 (pp F_r218) (ps F_r218) 39 0 I_r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n218 (hP : PatsOK PATS) : Ext F_r218 39 0 3 :=
  (runS hP V_r218.down c_w238.down (by decide) (by decide))

private noncomputable def F_r219 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r219 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 134804919818), (134804919820, 134804919823), (134804919825, 134804919836), (134804919840, 134804919841), (134804919843, 134804919846), (134804919848, 134804919849), (146926209495, 146926209496), (146926209498, 146926209501), (146926209503, 146926209504), (146926209508, 146926209519), (146926209521, 146926209524), (146926209526, 281731129313), (281731129315, 281731129318), (281731129320, 281731129331), (281731129335, 281731129336), (281731129338, 281731129341), (281731129343, 281731129344)]
private noncomputable def V_r219 : PLift (RootS F_r219 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 1)] I_r219 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w239 : PLift ((goW PATS 3 F_r219 (pp F_r219) (ps F_r219) 39 0 I_r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n219 (hP : PatsOK PATS) : Ext F_r219 39 0 3 :=
  (runS hP V_r219.down c_w239.down (by decide) (by decide))

private noncomputable def F_r220 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r220 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4995196011470), (4995196011472, 4995196011475), (4995196011477, 4995196011488), (4995196011492, 4995196011493), (4995196011495, 4995196011498), (4995196011500, 4995196011501), (5436269751315, 5436269751316), (5436269751318, 5436269751321), (5436269751323, 5436269751324), (5436269751328, 5436269751339), (5436269751341, 5436269751344), (5436269751346, 10431465762785), (10431465762787, 10431465762790), (10431465762792, 10431465762803), (10431465762807, 10431465762808), (10431465762810, 10431465762813), (10431465762815, 10431465762816)]
private noncomputable def V_r220 : PLift (RootS F_r220 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 2)] I_r220 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w240 : PLift ((goW PATS 3 F_r220 (pp F_r220) (ps F_r220) 39 0 I_r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n220 (hP : PatsOK PATS) : Ext F_r220 39 0 3 :=
  (runS hP V_r220.down c_w240.down (by decide) (by decide))

private noncomputable def F_r221 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 3)]
private noncomputable def I_r221 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 184829666402594), (184829666402596, 184829666402599), (184829666402601, 184829666402612), (184829666402616, 184829666402617), (184829666402619, 184829666402622), (184829666402624, 184829666402625), (201141980798655, 201141980798656), (201141980798658, 201141980798661), (201141980798663, 201141980798664), (201141980798668, 201141980798679), (201141980798681, 201141980798684), (201141980798686, 385971647201249), (385971647201251, 385971647201254), (385971647201256, 385971647201267), (385971647201271, 385971647201272), (385971647201274, 385971647201277), (385971647201279, 385971647201280)]
private noncomputable def V_r221 : PLift (RootS F_r221 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 3)] I_r221 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w241 : PLift ((goW PATS 3 F_r221 (pp F_r221) (ps F_r221) 39 0 I_r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n221 (hP : PatsOK PATS) : Ext F_r221 39 0 3 :=
  (runS hP V_r221.down c_w241.down (by decide) (by decide))

private noncomputable def F_r222 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 4)]
private noncomputable def I_r222 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 526051505136026), (526051505136028, 526051505136031), (526051505136033, 526051505136044), (526051505136048, 526051505136049), (526051505136051, 526051505136054), (526051505136056, 526051505136057), (572481022273095, 572481022273096), (572481022273098, 572481022273101), (572481022273103, 572481022273104), (572481022273108, 572481022273119), (572481022273121, 572481022273124), (572481022273126, 1098532527409121), (1098532527409123, 1098532527409126), (1098532527409128, 1098532527409139), (1098532527409143, 1098532527409144), (1098532527409146, 1098532527409149), (1098532527409151, 1098532527409152)]
private noncomputable def V_r222 : PLift (RootS F_r222 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 4)] I_r222 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w242 : PLift ((goW PATS 3 F_r222 (pp F_r222) (ps F_r222) 39 0 I_r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n222 (hP : PatsOK PATS) : Ext F_r222 39 0 3 :=
  (runS hP V_r222.down c_w242.down (by decide) (by decide))

private noncomputable def F_r223 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r223 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 4187756613080), (4187756613082, 4187756613085), (4187756613087, 4187756613098), (4187756613102, 4187756613103), (4187756613105, 4187756613108), (4187756613110, 4187756613111), (4554712494345, 4554712494346), (4554712494348, 4554712494351), (4554712494353, 4554712494354), (4554712494358, 4554712494369), (4554712494371, 4554712494374), (4554712494376, 8742469107425), (8742469107427, 8742469107430), (8742469107432, 8742469107443), (8742469107447, 8742469107448), (8742469107450, 8742469107453), (8742469107455, 8742469107456)]
private noncomputable def V_r223 : PLift (RootS F_r223 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 1)] I_r223 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w243 : PLift ((goW PATS 3 F_r223 (pp F_r223) (ps F_r223) 39 0 I_r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n223 (hP : PatsOK PATS) : Ext F_r223 39 0 3 :=
  (runS hP V_r223.down c_w243.down (by decide) (by decide))

private noncomputable def F_r224 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 2)]
private noncomputable def I_r224 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 155177059661588), (155177059661590, 155177059661593), (155177059661595, 155177059661606), (155177059661610, 155177059661611), (155177059661613, 155177059661616), (155177059661618, 155177059661619), (168524362290765, 168524362290766), (168524362290768, 168524362290771), (168524362290773, 168524362290774), (168524362290778, 168524362290789), (168524362290791, 168524362290794), (168524362290796, 323701421952353), (323701421952355, 323701421952358), (323701421952360, 323701421952371), (323701421952375, 323701421952376), (323701421952378, 323701421952381), (323701421952383, 323701421952384)]
private noncomputable def V_r224 : PLift (RootS F_r224 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 2)] I_r224 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w244 : PLift ((goW PATS 3 F_r224 (pp F_r224) (ps F_r224) 39 0 I_r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n224 (hP : PatsOK PATS) : Ext F_r224 39 0 3 :=
  (runS hP V_r224.down c_w244.down (by decide) (by decide))

private noncomputable def F_r225 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 3)]
private noncomputable def I_r225 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 33972570410024), (33972570410026, 33972570410029), (33972570410031, 33972570410042), (33972570410046, 33972570410047), (33972570410049, 33972570410052), (33972570410054, 33972570410055), (36895866300345, 36895866300346), (36895866300348, 36895866300351), (36895866300353, 36895866300354), (36895866300358, 36895866300369), (36895866300371, 36895866300374), (36895866300376, 70868436710369), (70868436710371, 70868436710374), (70868436710376, 70868436710387), (70868436710391, 70868436710392), (70868436710394, 70868436710397), (70868436710399, 70868436710400)]
private noncomputable def V_r225 : PLift (RootS F_r225 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 3)] I_r225 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w245 : PLift ((goW PATS 3 F_r225 (pp F_r225) (ps F_r225) 39 0 I_r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n225 (hP : PatsOK PATS) : Ext F_r225 39 0 3 :=
  (runS hP V_r225.down c_w245.down (by decide) (by decide))

private noncomputable def F_r226 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 3), (37, 1)]
private noncomputable def I_r226 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 129829259104202), (129829259104204, 129829259104207), (129829259104209, 129829259104220), (129829259104224, 129829259104225), (129829259104227, 129829259104230), (129829259104232, 129829259104233), (141196087324695, 141196087324696), (141196087324698, 141196087324701), (141196087324703, 141196087324704), (141196087324708, 141196087324719), (141196087324721, 141196087324724), (141196087324726, 271025346428897), (271025346428899, 271025346428902), (271025346428904, 271025346428915), (271025346428919, 271025346428920), (271025346428922, 271025346428925), (271025346428927, 271025346428928)]
private noncomputable def V_r226 : PLift (RootS F_r226 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 3), (37, 1)] I_r226 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w246 : PLift ((goW PATS 3 F_r226 (pp F_r226) (ps F_r226) 39 0 I_r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n226 (hP : PatsOK PATS) : Ext F_r226 39 0 3 :=
  (runS hP V_r226.down c_w246.down (by decide) (by decide))

private noncomputable def F_r227 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 3), (37, 2)]
private noncomputable def I_r227 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 28464293231174), (28464293231176, 28464293231179), (28464293231181, 28464293231192), (28464293231196, 28464293231197), (28464293231199, 28464293231202), (28464293231204, 28464293231205), (30912752846235, 30912752846236), (30912752846238, 30912752846241), (30912752846243, 30912752846244), (30912752846248, 30912752846259), (30912752846261, 30912752846264), (30912752846266, 59377046077409), (59377046077411, 59377046077414), (59377046077416, 59377046077427), (59377046077431, 59377046077432), (59377046077434, 59377046077437), (59377046077439, 59377046077440)]
private noncomputable def V_r227 : PLift (RootS F_r227 [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 2)] I_r227 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w247 : PLift ((goW PATS 3 F_r227 (pp F_r227) (ps F_r227) 39 0 I_r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n227 (hP : PatsOK PATS) : Ext F_r227 39 0 3 :=
  (runS hP V_r227.down c_w247.down (by decide) (by decide))

private noncomputable def F_r228 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 4), (37, 1)]
private noncomputable def I_r228 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 309591919115444), (309591919115446, 309591919115449), (309591919115451, 309591919115462), (309591919115466, 309591919115467), (309591919115469, 309591919115472), (309591919115474, 309591919115475), (336698362081965, 336698362081966), (336698362081968, 336698362081971), (336698362081973, 336698362081974), (336698362081978, 336698362081989), (336698362081991, 336698362081994), (336698362081996, 646290281197409), (646290281197411, 646290281197414), (646290281197416, 646290281197427), (646290281197431, 646290281197432), (646290281197434, 646290281197437), (646290281197439, 646290281197440)]
private noncomputable def V_r228 : PLift (RootS F_r228 [(3, 1), (5, 1), (13, 4), (23, 1), (31, 4), (37, 1)] I_r228 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w248 : PLift ((goW PATS 3 F_r228 (pp F_r228) (ps F_r228) 39 0 I_r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n228 (hP : PatsOK PATS) : Ext F_r228 39 0 3 :=
  (runS hP V_r228.down c_w248.down (by decide) (by decide))

private noncomputable def F_r229 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r229 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3112251953552), (3112251953554, 3112251953557), (3112251953559, 3112251953570), (3112251953574, 3112251953575), (3112251953577, 3112251953580), (3112251953582, 3112251953583), (3379302818385, 3379302818386), (3379302818388, 3379302818391), (3379302818393, 3379302818394), (3379302818398, 3379302818409), (3379302818411, 3379302818414), (3379302818416, 6491554771937), (6491554771939, 6491554771942), (6491554771944, 6491554771955), (6491554771959, 6491554771960), (6491554771962, 6491554771965), (6491554771967, 6491554771968)]
private noncomputable def V_r229 : PLift (RootS F_r229 [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 1)] I_r229 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w249 : PLift ((goW PATS 3 F_r229 (pp F_r229) (ps F_r229) 39 0 I_r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n229 (hP : PatsOK PATS) : Ext F_r229 39 0 3 :=
  (runS hP V_r229.down c_w249.down (by decide) (by decide))

private noncomputable def F_r230 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 2)]
private noncomputable def I_r230 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 115324152671276), (115324152671278, 115324152671281), (115324152671283, 115324152671294), (115324152671298, 115324152671299), (115324152671301, 115324152671304), (115324152671306, 115324152671307), (125034204280245, 125034204280246), (125034204280248, 125034204280251), (125034204280253, 125034204280254), (125034204280258, 125034204280269), (125034204280271, 125034204280274), (125034204280276, 240358356951521), (240358356951523, 240358356951526), (240358356951528, 240358356951539), (240358356951543, 240358356951544), (240358356951546, 240358356951549), (240358356951551, 240358356951552)]
private noncomputable def V_r230 : PLift (RootS F_r230 [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 2)] I_r230 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w250 : PLift ((goW PATS 3 F_r230 (pp F_r230) (ps F_r230) 39 0 I_r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n230 (hP : PatsOK PATS) : Ext F_r230 39 0 3 :=
  (runS hP V_r230.down c_w250.down (by decide) (by decide))

private noncomputable def F_r231 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 3)]
private noncomputable def I_r231 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 25247662354784), (25247662354786, 25247662354789), (25247662354791, 25247662354802), (25247662354806, 25247662354807), (25247662354809, 25247662354812), (25247662354814, 25247662354815), (27374352416385, 27374352416386), (27374352416388, 27374352416391), (27374352416393, 27374352416394), (27374352416398, 27374352416409), (27374352416411, 27374352416414), (27374352416416, 52622014771169), (52622014771171, 52622014771174), (52622014771176, 52622014771187), (52622014771191, 52622014771192), (52622014771194, 52622014771197), (52622014771199, 52622014771200)]
private noncomputable def V_r231 : PLift (RootS F_r231 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 3)] I_r231 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w251 : PLift ((goW PATS 3 F_r231 (pp F_r231) (ps F_r231) 39 0 I_r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n231 (hP : PatsOK PATS) : Ext F_r231 39 0 3 :=
  (runS hP V_r231.down c_w251.down (by decide) (by decide))

private noncomputable def F_r232 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 2), (37, 1)]
private noncomputable def I_r232 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 96682671647666), (96682671647668, 96682671647671), (96682671647673, 96682671647684), (96682671647688, 96682671647689), (96682671647691, 96682671647694), (96682671647696, 96682671647697), (104758387369935, 104758387369936), (104758387369938, 104758387369941), (104758387369943, 104758387369944), (104758387369948, 104758387369959), (104758387369961, 104758387369964), (104758387369966, 201441059017601), (201441059017603, 201441059017606), (201441059017608, 201441059017619), (201441059017623, 201441059017624), (201441059017626, 201441059017629), (201441059017631, 201441059017632)]
private noncomputable def V_r232 : PLift (RootS F_r232 [(3, 1), (5, 1), (13, 5), (23, 2), (31, 2), (37, 1)] I_r232 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w252 : PLift ((goW PATS 3 F_r232 (pp F_r232) (ps F_r232) 39 0 I_r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n232 (hP : PatsOK PATS) : Ext F_r232 39 0 3 :=
  (runS hP V_r232.down c_w252.down (by decide) (by decide))

private noncomputable def F_r233 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 2), (37, 2)]
private noncomputable def I_r233 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 21197043370574), (21197043370576, 21197043370579), (21197043370581, 21197043370592), (21197043370596, 21197043370597), (21197043370599, 21197043370602), (21197043370604, 21197043370605), (22935268240755, 22935268240756), (22935268240758, 22935268240761), (22935268240763, 22935268240764), (22935268240768, 22935268240779), (22935268240781, 22935268240784), (22935268240786, 44132311611329), (44132311611331, 44132311611334), (44132311611336, 44132311611347), (44132311611351, 44132311611352), (44132311611354, 44132311611357), (44132311611359, 44132311611360)]
private noncomputable def V_r233 : PLift (RootS F_r233 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 2)] I_r233 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w253 : PLift ((goW PATS 3 F_r233 (pp F_r233) (ps F_r233) 39 0 I_r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n233 (hP : PatsOK PATS) : Ext F_r233 39 0 3 :=
  (runS hP V_r233.down c_w253.down (by decide) (by decide))

private noncomputable def F_r234 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 3), (37, 1)]
private noncomputable def I_r234 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 17734605476024), (17734605476026, 17734605476029), (17734605476031, 17734605476042), (17734605476046, 17734605476047), (17734605476049, 17734605476052), (17734605476054, 17734605476055), (19216035553065, 19216035553066), (19216035553068, 19216035553071), (19216035553073, 19216035553074), (19216035553078, 19216035553089), (19216035553091, 19216035553094), (19216035553096, 36950641029089), (36950641029091, 36950641029094), (36950641029096, 36950641029107), (36950641029111, 36950641029112), (36950641029114, 36950641029117), (36950641029119, 36950641029120)]
private noncomputable def V_r234 : PLift (RootS F_r234 [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 1)] I_r234 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w254 : PLift ((goW PATS 3 F_r234 (pp F_r234) (ps F_r234) 39 0 I_r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n234 (hP : PatsOK PATS) : Ext F_r234 39 0 3 :=
  (runS hP V_r234.down c_w254.down (by decide) (by decide))

private noncomputable def F_r235 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r235 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 71593533729434), (71593533729436, 71593533729439), (71593533729441, 71593533729452), (71593533729456, 71593533729457), (71593533729459, 71593533729462), (71593533729464, 71593533729465), (77723964822855, 77723964822856), (77723964822858, 77723964822861), (77723964822863, 77723964822864), (77723964822868, 77723964822879), (77723964822881, 77723964822884), (77723964822886, 149317498552289), (149317498552291, 149317498552294), (149317498552296, 149317498552307), (149317498552311, 149317498552312), (149317498552314, 149317498552317), (149317498552319, 149317498552320)]
private noncomputable def V_r235 : PLift (RootS F_r235 [(3, 1), (5, 1), (13, 5), (23, 3), (31, 1), (37, 1)] I_r235 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w255 : PLift ((goW PATS 3 F_r235 (pp F_r235) (ps F_r235) 39 0 I_r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n235 (hP : PatsOK PATS) : Ext F_r235 39 0 3 :=
  (runS hP V_r235.down c_w255.down (by decide) (by decide))

private noncomputable def F_r236 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 3), (31, 1), (37, 2)]
private noncomputable def I_r236 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 15696436253654), (15696436253656, 15696436253659), (15696436253661, 15696436253672), (15696436253676, 15696436253677), (15696436253679, 15696436253682), (15696436253684, 15696436253685), (17016489339915, 17016489339916), (17016489339918, 17016489339921), (17016489339923, 17016489339924), (17016489339928, 17016489339939), (17016489339941, 17016489339944), (17016489339946, 32712925593569), (32712925593571, 32712925593574), (32712925593576, 32712925593587), (32712925593591, 32712925593592), (32712925593594, 32712925593597), (32712925593599, 32712925593600)]
private noncomputable def V_r236 : PLift (RootS F_r236 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 2)] I_r236 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w256 : PLift ((goW PATS 3 F_r236 (pp F_r236) (ps F_r236) 39 0 I_r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n236 (hP : PatsOK PATS) : Ext F_r236 39 0 3 :=
  (runS hP V_r236.down c_w256.down (by decide) (by decide))

private noncomputable def F_r237 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 3), (31, 2), (37, 1)]
private noncomputable def I_r237 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 13159197901424), (13159197901426, 13159197901429), (13159197901431, 13159197901442), (13159197901446, 13159197901447), (13159197901449, 13159197901452), (13159197901454, 13159197901455), (14257058636145, 14257058636146), (14257058636148, 14257058636151), (14257058636153, 14257058636154), (14257058636158, 14257058636169), (14257058636171, 14257058636174), (14257058636176, 27416256537569), (27416256537571, 27416256537574), (27416256537576, 27416256537587), (27416256537591, 27416256537592), (27416256537594, 27416256537597), (27416256537599, 27416256537600)]
private noncomputable def V_r237 : PLift (RootS F_r237 [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 1)] I_r237 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w257 : PLift ((goW PATS 3 F_r237 (pp F_r237) (ps F_r237) 39 43 I_r237 []).isSome = true) := ⟨by decide +kernel⟩
private noncomputable def c_w258 : PLift ((goW PATS 3 F_r237 (pp F_r237) (ps F_r237) 43 0 I_r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n237 (hP : PatsOK PATS) : Ext F_r237 39 0 3 :=
  (ext_split (runS hP V_r237.down c_w257.down (by decide) (by decide)) (runS hP V_r237.down c_w258.down (by decide) (by decide)))

private noncomputable def F_r238 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 5), (23, 4), (31, 1), (37, 1)]
private noncomputable def I_r238 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 126665728959548), (126665728959550, 126665728959553), (126665728959555, 126665728959566), (126665728959570, 126665728959571), (126665728959573, 126665728959576), (126665728959578, 126665728959579), (137511630071205, 137511630071206), (137511630071208, 137511630071211), (137511630071213, 137511630071214), (137511630071218, 137511630071229), (137511630071231, 137511630071234), (137511630071236, 264177359030753), (264177359030755, 264177359030758), (264177359030760, 264177359030771), (264177359030775, 264177359030776), (264177359030778, 264177359030781), (264177359030783, 264177359030784)]
private noncomputable def V_r238 : PLift (RootS F_r238 [(3, 1), (5, 1), (13, 4), (23, 4), (31, 1), (37, 1)] I_r238 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w259 : PLift ((goW PATS 3 F_r238 (pp F_r238) (ps F_r238) 39 0 I_r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n238 (hP : PatsOK PATS) : Ext F_r238 39 0 3 :=
  (runS hP V_r238.down c_w259.down (by decide) (by decide))

private noncomputable def F_r239 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r239 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 1752464658422), (1752464658424, 1752464658427), (1752464658429, 1752464658440), (1752464658444, 1752464658445), (1752464658447, 1752464658450), (1752464658452, 1752464658453), (1910040723435, 1910040723436), (1910040723438, 1910040723441), (1910040723443, 1910040723444), (1910040723448, 1910040723459), (1910040723461, 1910040723464), (1910040723466, 3662505381857), (3662505381859, 3662505381862), (3662505381864, 3662505381875), (3662505381879, 3662505381880), (3662505381882, 3662505381885), (3662505381887, 3662505381888)]
private noncomputable def V_r239 : PLift (RootS F_r239 [(3, 1), (5, 1), (13, 6), (23, 1), (31, 1), (37, 1)] I_r239 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w260 : PLift ((goW PATS 3 F_r239 (pp F_r239) (ps F_r239) 39 0 I_r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n239 (hP : PatsOK PATS) : Ext F_r239 39 0 3 :=
  (runS hP V_r239.down c_w260.down (by decide) (by decide))

private noncomputable def F_r240 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r240 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 64937574083306), (64937574083308, 64937574083311), (64937574083313, 64937574083324), (64937574083328, 64937574083329), (64937574083331, 64937574083334), (64937574083336, 64937574083337), (70671506767095, 70671506767096), (70671506767098, 70671506767101), (70671506767103, 70671506767104), (70671506767108, 70671506767119), (70671506767121, 70671506767124), (70671506767126, 135609080850401), (135609080850403, 135609080850406), (135609080850408, 135609080850419), (135609080850423, 135609080850424), (135609080850426, 135609080850429), (135609080850431, 135609080850432)]
private noncomputable def V_r240 : PLift (RootS F_r240 [(3, 1), (5, 1), (13, 6), (23, 1), (31, 1), (37, 2)] I_r240 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w261 : PLift ((goW PATS 3 F_r240 (pp F_r240) (ps F_r240) 39 0 I_r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n240 (hP : PatsOK PATS) : Ext F_r240 39 0 3 :=
  (runS hP V_r240.down c_w261.down (by decide) (by decide))

private noncomputable def F_r241 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 1), (37, 3)]
private noncomputable def I_r241 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 184829666402594), (184829666402596, 184829666402599), (184829666402601, 184829666402612), (184829666402616, 184829666402617), (184829666402619, 184829666402622), (184829666402624, 184829666402625), (201141980798655, 201141980798656), (201141980798658, 201141980798661), (201141980798663, 201141980798664), (201141980798668, 201141980798679), (201141980798681, 201141980798684), (201141980798686, 385971647201249), (385971647201251, 385971647201254), (385971647201256, 385971647201267), (385971647201271, 385971647201272), (385971647201274, 385971647201277), (385971647201279, 385971647201280)]
private noncomputable def V_r241 : PLift (RootS F_r241 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 3)] I_r241 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w262 : PLift ((goW PATS 3 F_r241 (pp F_r241) (ps F_r241) 39 0 I_r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n241 (hP : PatsOK PATS) : Ext F_r241 39 0 3 :=
  (runS hP V_r241.down c_w262.down (by decide) (by decide))

private noncomputable def F_r242 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r242 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 54440857705196), (54440857705198, 54440857705201), (54440857705203, 54440857705214), (54440857705218, 54440857705219), (54440857705221, 54440857705224), (54440857705226, 54440857705227), (59211262426485, 59211262426486), (59211262426488, 59211262426491), (59211262426493, 59211262426494), (59211262426498, 59211262426509), (59211262426511, 59211262426514), (59211262426516, 113652120131681), (113652120131683, 113652120131686), (113652120131688, 113652120131699), (113652120131703, 113652120131704), (113652120131706, 113652120131709), (113652120131711, 113652120131712)]
private noncomputable def V_r242 : PLift (RootS F_r242 [(3, 1), (5, 1), (13, 6), (23, 1), (31, 2), (37, 1)] I_r242 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w263 : PLift ((goW PATS 3 F_r242 (pp F_r242) (ps F_r242) 39 0 I_r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n242 (hP : PatsOK PATS) : Ext F_r242 39 0 3 :=
  (runS hP V_r242.down c_w263.down (by decide) (by decide))

private noncomputable def F_r243 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 2), (37, 2)]
private noncomputable def I_r243 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 155177059661588), (155177059661590, 155177059661593), (155177059661595, 155177059661606), (155177059661610, 155177059661611), (155177059661613, 155177059661616), (155177059661618, 155177059661619), (168524362290765, 168524362290766), (168524362290768, 168524362290771), (168524362290773, 168524362290774), (168524362290778, 168524362290789), (168524362290791, 168524362290794), (168524362290796, 323701421952353), (323701421952355, 323701421952358), (323701421952360, 323701421952371), (323701421952375, 323701421952376), (323701421952378, 323701421952381), (323701421952383, 323701421952384)]
private noncomputable def V_r243 : PLift (RootS F_r243 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 2)] I_r243 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w264 : PLift ((goW PATS 3 F_r243 (pp F_r243) (ps F_r243) 39 0 I_r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n243 (hP : PatsOK PATS) : Ext F_r243 39 0 3 :=
  (runS hP V_r243.down c_w264.down (by decide) (by decide))

private noncomputable def F_r244 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 3), (37, 1)]
private noncomputable def I_r244 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 129829259104202), (129829259104204, 129829259104207), (129829259104209, 129829259104220), (129829259104224, 129829259104225), (129829259104227, 129829259104230), (129829259104232, 129829259104233), (141196087324695, 141196087324696), (141196087324698, 141196087324701), (141196087324703, 141196087324704), (141196087324708, 141196087324719), (141196087324721, 141196087324724), (141196087324726, 271025346428897), (271025346428899, 271025346428902), (271025346428904, 271025346428915), (271025346428919, 271025346428920), (271025346428922, 271025346428925), (271025346428927, 271025346428928)]
private noncomputable def V_r244 : PLift (RootS F_r244 [(3, 1), (5, 1), (13, 5), (23, 1), (31, 3), (37, 1)] I_r244 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w265 : PLift ((goW PATS 3 F_r244 (pp F_r244) (ps F_r244) 39 0 I_r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n244 (hP : PatsOK PATS) : Ext F_r244 39 0 3 :=
  (runS hP V_r244.down c_w265.down (by decide) (by decide))

private noncomputable def F_r245 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r245 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 40459291535300), (40459291535302, 40459291535305), (40459291535307, 40459291535318), (40459291535322, 40459291535323), (40459291535325, 40459291535328), (40459291535330, 40459291535331), (43930936639005, 43930936639006), (43930936639008, 43930936639011), (43930936639013, 43930936639014), (43930936639018, 43930936639029), (43930936639031, 43930936639034), (43930936639036, 84390228174305), (84390228174307, 84390228174310), (84390228174312, 84390228174323), (84390228174327, 84390228174328), (84390228174330, 84390228174333), (84390228174335, 84390228174336)]
private noncomputable def V_r245 : PLift (RootS F_r245 [(3, 1), (5, 1), (13, 6), (23, 2), (31, 1), (37, 1)] I_r245 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w266 : PLift ((goW PATS 3 F_r245 (pp F_r245) (ps F_r245) 39 0 I_r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n245 (hP : PatsOK PATS) : Ext F_r245 39 0 3 :=
  (runS hP V_r245.down c_w266.down (by decide) (by decide))

private noncomputable def F_r246 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 2), (31, 1), (37, 2)]
private noncomputable def I_r246 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 115324152671276), (115324152671278, 115324152671281), (115324152671283, 115324152671294), (115324152671298, 115324152671299), (115324152671301, 115324152671304), (115324152671306, 115324152671307), (125034204280245, 125034204280246), (125034204280248, 125034204280251), (125034204280253, 125034204280254), (125034204280258, 125034204280269), (125034204280271, 125034204280274), (125034204280276, 240358356951521), (240358356951523, 240358356951526), (240358356951528, 240358356951539), (240358356951543, 240358356951544), (240358356951546, 240358356951549), (240358356951551, 240358356951552)]
private noncomputable def V_r246 : PLift (RootS F_r246 [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 2)] I_r246 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w267 : PLift ((goW PATS 3 F_r246 (pp F_r246) (ps F_r246) 39 0 I_r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n246 (hP : PatsOK PATS) : Ext F_r246 39 0 3 :=
  (runS hP V_r246.down c_w267.down (by decide) (by decide))

private noncomputable def F_r247 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 2), (31, 2), (37, 1)]
private noncomputable def I_r247 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 96682671647666), (96682671647668, 96682671647671), (96682671647673, 96682671647684), (96682671647688, 96682671647689), (96682671647691, 96682671647694), (96682671647696, 96682671647697), (104758387369935, 104758387369936), (104758387369938, 104758387369941), (104758387369943, 104758387369944), (104758387369948, 104758387369959), (104758387369961, 104758387369964), (104758387369966, 201441059017601), (201441059017603, 201441059017606), (201441059017608, 201441059017619), (201441059017623, 201441059017624), (201441059017626, 201441059017629), (201441059017631, 201441059017632)]
private noncomputable def V_r247 : PLift (RootS F_r247 [(3, 1), (5, 1), (13, 5), (23, 2), (31, 2), (37, 1)] I_r247 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w268 : PLift ((goW PATS 3 F_r247 (pp F_r247) (ps F_r247) 39 0 I_r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n247 (hP : PatsOK PATS) : Ext F_r247 39 0 3 :=
  (runS hP V_r247.down c_w268.down (by decide) (by decide))

private noncomputable def F_r248 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 6), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r248 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 71593533729434), (71593533729436, 71593533729439), (71593533729441, 71593533729452), (71593533729456, 71593533729457), (71593533729459, 71593533729462), (71593533729464, 71593533729465), (77723964822855, 77723964822856), (77723964822858, 77723964822861), (77723964822863, 77723964822864), (77723964822868, 77723964822879), (77723964822881, 77723964822884), (77723964822886, 149317498552289), (149317498552291, 149317498552294), (149317498552296, 149317498552307), (149317498552311, 149317498552312), (149317498552314, 149317498552317), (149317498552319, 149317498552320)]
private noncomputable def V_r248 : PLift (RootS F_r248 [(3, 1), (5, 1), (13, 5), (23, 3), (31, 1), (37, 1)] I_r248 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w269 : PLift ((goW PATS 3 F_r248 (pp F_r248) (ps F_r248) 39 0 I_r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n248 (hP : PatsOK PATS) : Ext F_r248 39 0 3 :=
  (runS hP V_r248.down c_w269.down (by decide) (by decide))

private noncomputable def F_r249 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r249 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 22782041260274), (22782041260276, 22782041260279), (22782041260281, 22782041260292), (22782041260296, 22782041260297), (22782041260299, 22782041260302), (22782041260304, 22782041260305), (24830529404655, 24830529404656), (24830529404658, 24830529404661), (24830529404663, 24830529404664), (24830529404668, 24830529404679), (24830529404681, 24830529404684), (24830529404686, 47612570664929), (47612570664931, 47612570664934), (47612570664936, 47612570664947), (47612570664951, 47612570664952), (47612570664954, 47612570664957), (47612570664959, 47612570664960)]
private noncomputable def V_r249 : PLift (RootS F_r249 [(3, 1), (5, 1), (13, 7), (23, 1), (31, 1), (37, 1)] I_r249 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w270 : PLift ((goW PATS 3 F_r249 (pp F_r249) (ps F_r249) 39 0 I_r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n249 (hP : PatsOK PATS) : Ext F_r249 39 0 3 :=
  (runS hP V_r249.down c_w270.down (by decide) (by decide))

private noncomputable def F_r250 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r250 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 844188489017174), (844188489017176, 844188489017179), (844188489017181, 844188489017192), (844188489017196, 844188489017197), (844188489017199, 844188489017202), (844188489017204, 844188489017205), (918729587972235, 918729587972236), (918729587972238, 918729587972241), (918729587972243, 918729587972244), (918729587972248, 918729587972259), (918729587972261, 918729587972264), (918729587972266, 1762918076989409), (1762918076989411, 1762918076989414), (1762918076989416, 1762918076989427), (1762918076989431, 1762918076989432), (1762918076989434, 1762918076989437), (1762918076989439, 1762918076989440)]
private noncomputable def V_r250 : PLift (RootS F_r250 [(3, 1), (5, 1), (13, 7), (23, 1), (31, 1), (37, 2)] I_r250 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w271 : PLift ((goW PATS 3 F_r250 (pp F_r250) (ps F_r250) 39 0 I_r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n250 (hP : PatsOK PATS) : Ext F_r250 39 0 3 :=
  (runS hP V_r250.down c_w271.down (by decide) (by decide))

private noncomputable def F_r251 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r251 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 707731171902704), (707731171902706, 707731171902709), (707731171902711, 707731171902722), (707731171902726, 707731171902727), (707731171902729, 707731171902732), (707731171902734, 707731171902735), (769746411544305, 769746411544306), (769746411544308, 769746411544311), (769746411544313, 769746411544314), (769746411544318, 769746411544329), (769746411544331, 769746411544334), (769746411544336, 1477477583447009), (1477477583447011, 1477477583447014), (1477477583447016, 1477477583447027), (1477477583447031, 1477477583447032), (1477477583447034, 1477477583447037), (1477477583447039, 1477477583447040)]
private noncomputable def V_r251 : PLift (RootS F_r251 [(3, 1), (5, 1), (13, 7), (23, 1), (31, 2), (37, 1)] I_r251 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w272 : PLift ((goW PATS 3 F_r251 (pp F_r251) (ps F_r251) 39 0 I_r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n251 (hP : PatsOK PATS) : Ext F_r251 39 0 3 :=
  (runS hP V_r251.down c_w272.down (by decide) (by decide))

private noncomputable def F_r252 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r252 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 525970806098024), (525970806098026, 525970806098029), (525970806098031, 525970806098042), (525970806098046, 525970806098047), (525970806098049, 525970806098052), (525970806098054, 525970806098055), (571102176307065, 571102176307066), (571102176307068, 571102176307071), (571102176307073, 571102176307074), (571102176307078, 571102176307089), (571102176307091, 571102176307094), (571102176307096, 1097072982405089), (1097072982405091, 1097072982405094), (1097072982405096, 1097072982405107), (1097072982405111, 1097072982405112), (1097072982405114, 1097072982405117), (1097072982405119, 1097072982405120)]
private noncomputable def V_r252 : PLift (RootS F_r252 [(3, 1), (5, 1), (13, 7), (23, 2), (31, 1), (37, 1)] I_r252 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w273 : PLift ((goW PATS 3 F_r252 (pp F_r252) (ps F_r252) 39 0 I_r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n252 (hP : PatsOK PATS) : Ext F_r252 39 0 3 :=
  (runS hP V_r252.down c_w273.down (by decide) (by decide))

private noncomputable def F_r253 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 7), (23, 3), (31, 1), (37, 1)]
private noncomputable def I_r253 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 71593533729434), (71593533729436, 71593533729439), (71593533729441, 71593533729452), (71593533729456, 71593533729457), (71593533729459, 71593533729462), (71593533729464, 71593533729465), (77723964822855, 77723964822856), (77723964822858, 77723964822861), (77723964822863, 77723964822864), (77723964822868, 77723964822879), (77723964822881, 77723964822884), (77723964822886, 149317498552289), (149317498552291, 149317498552294), (149317498552296, 149317498552307), (149317498552311, 149317498552312), (149317498552314, 149317498552317), (149317498552319, 149317498552320)]
private noncomputable def V_r253 : PLift (RootS F_r253 [(3, 1), (5, 1), (13, 5), (23, 3), (31, 1), (37, 1)] I_r253 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w274 : PLift ((goW PATS 3 F_r253 (pp F_r253) (ps F_r253) 39 0 I_r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n253 (hP : PatsOK PATS) : Ext F_r253 39 0 3 :=
  (runS hP V_r253.down c_w274.down (by decide) (by decide))

private noncomputable def F_r254 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r254 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 296166537084350), (296166537084352, 296166537084355), (296166537084357, 296166537084368), (296166537084372, 296166537084373), (296166537084375, 296166537084378), (296166537084380, 296166537084381), (322796882260515, 322796882260516), (322796882260518, 322796882260521), (322796882260523, 322796882260524), (322796882260528, 322796882260539), (322796882260541, 322796882260544), (322796882260546, 618963419344865), (618963419344867, 618963419344870), (618963419344872, 618963419344883), (618963419344887, 618963419344888), (618963419344890, 618963419344893), (618963419344895, 618963419344896)]
private noncomputable def V_r254 : PLift (RootS F_r254 [(3, 1), (5, 1), (13, 8), (23, 1), (31, 1), (37, 1)] I_r254 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w275 : PLift ((goW PATS 3 F_r254 (pp F_r254) (ps F_r254) 39 0 I_r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n254 (hP : PatsOK PATS) : Ext F_r254 39 0 3 :=
  (runS hP V_r254.down c_w275.down (by decide) (by decide))

private noncomputable def F_r255 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (23, 1), (31, 1), (37, 2)]
private noncomputable def I_r255 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 10974450383157458), (10974450383157460, 10974450383157463), (10974450383157465, 10974450383157476), (10974450383157480, 10974450383157481), (10974450383157483, 10974450383157486), (10974450383157488, 10974450383157489), (11943484643639055, 11943484643639056), (11943484643639058, 11943484643639061), (11943484643639063, 11943484643639064), (11943484643639068, 11943484643639079), (11943484643639081, 11943484643639084), (11943484643639086, 22917935026796513), (22917935026796515, 22917935026796518), (22917935026796520, 22917935026796531), (22917935026796535, 22917935026796536), (22917935026796538, 22917935026796541), (22917935026796543, 22917935026796544)]
private noncomputable def V_r255 : PLift (RootS F_r255 [(3, 1), (5, 1), (13, 8), (23, 1), (31, 1), (37, 2)] I_r255 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w276 : PLift ((goW PATS 3 F_r255 (pp F_r255) (ps F_r255) 39 0 I_r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n255 (hP : PatsOK PATS) : Ext F_r255 39 0 3 :=
  (runS hP V_r255.down c_w276.down (by decide) (by decide))

private noncomputable def F_r256 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (23, 1), (31, 2), (37, 1)]
private noncomputable def I_r256 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 9200505256470308), (9200505256470310, 9200505256470313), (9200505256470315, 9200505256470326), (9200505256470330, 9200505256470331), (9200505256470333, 9200505256470336), (9200505256470338, 9200505256470339), (10006703350075965, 10006703350075966), (10006703350075968, 10006703350075971), (10006703350075973, 10006703350075974), (10006703350075978, 10006703350075989), (10006703350075991, 10006703350075994), (10006703350075996, 19207208606546273), (19207208606546275, 19207208606546278), (19207208606546280, 19207208606546291), (19207208606546295, 19207208606546296), (19207208606546298, 19207208606546301), (19207208606546303, 19207208606546304)]
private noncomputable def V_r256 : PLift (RootS F_r256 [(3, 1), (5, 1), (13, 8), (23, 1), (31, 2), (37, 1)] I_r256 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w277 : PLift ((goW PATS 3 F_r256 (pp F_r256) (ps F_r256) 39 0 I_r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n256 (hP : PatsOK PATS) : Ext F_r256 39 0 3 :=
  (runS hP V_r256.down c_w277.down (by decide) (by decide))

private noncomputable def F_r257 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 8), (23, 2), (31, 1), (37, 1)]
private noncomputable def I_r257 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 6837620495413436), (6837620495413438, 6837620495413441), (6837620495413443, 6837620495413454), (6837620495413458, 6837620495413459), (6837620495413461, 6837620495413464), (6837620495413466, 6837620495413467), (7424328291991845, 7424328291991846), (7424328291991848, 7424328291991851), (7424328291991853, 7424328291991854), (7424328291991858, 7424328291991869), (7424328291991871, 7424328291991874), (7424328291991876, 14261948787405281), (14261948787405283, 14261948787405286), (14261948787405288, 14261948787405299), (14261948787405303, 14261948787405304), (14261948787405306, 14261948787405309), (14261948787405311, 14261948787405312)]
private noncomputable def V_r257 : PLift (RootS F_r257 [(3, 1), (5, 1), (13, 8), (23, 2), (31, 1), (37, 1)] I_r257 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w278 : PLift ((goW PATS 3 F_r257 (pp F_r257) (ps F_r257) 39 0 I_r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n257 (hP : PatsOK PATS) : Ext F_r257 39 0 3 :=
  (runS hP V_r257.down c_w278.down (by decide) (by decide))

private noncomputable def F_r258 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 9), (23, 1), (31, 1), (37, 1)]
private noncomputable def I_r258 : List (ℕ × ℕ) := [(0, 1), (3, 6), (8, 9), (13, 24), (26, 29), (31, 3850164982797338), (3850164982797340, 3850164982797343), (3850164982797345, 3850164982797356), (3850164982797360, 3850164982797361), (3850164982797363, 3850164982797366), (3850164982797368, 3850164982797369), (4196359469386695, 4196359469386696), (4196359469386698, 4196359469386701), (4196359469386703, 4196359469386704), (4196359469386708, 4196359469386719), (4196359469386721, 4196359469386724), (4196359469386726, 8046524452184033), (8046524452184035, 8046524452184038), (8046524452184040, 8046524452184051), (8046524452184055, 8046524452184056), (8046524452184058, 8046524452184061), (8046524452184063, 8046524452184064)]
private noncomputable def V_r258 : PLift (RootS F_r258 [(3, 1), (5, 1), (13, 9), (23, 1), (31, 1), (37, 1)] I_r258 = true) := ⟨by decide +kernel⟩
private noncomputable def c_w279 : PLift ((goW PATS 3 F_r258 (pp F_r258) (ps F_r258) 39 0 I_r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n258 (hP : PatsOK PATS) : Ext F_r258 39 0 3 :=
  (runS hP V_r258.down c_w279.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (31, 1, false), (37, 1, false)] 39 3 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5, e5⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  rcases hs4 with ⟨_, rfl, ha4, _⟩
  rcases hs5 with ⟨_, rfl, ha5, _⟩
  have key : Ext [(3, 1), (5, 1), (13, e2), (23, e3), (31, e4), (37, e5)] 39 0 3 := by
    rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
    · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 10), (23, 1), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
    interval_cases e2
    · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 8), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 7 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 8), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 7 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 1), (37, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n0 hP
          · exact n1 hP
          · exact n2 hP
          · exact n3 hP
          · exact n4 hP
          · exact n5 hP
          · exact n6 hP
        · rcases Nat.lt_or_ge 6 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 2), (37, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n7 hP
          · exact n8 hP
          · exact n9 hP
          · exact n10 hP
          · exact n11 hP
          · exact n12 hP
        · rcases Nat.lt_or_ge 5 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 3), (37, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n13 hP
          · exact n14 hP
          · exact n15 hP
          · exact n16 hP
          · exact n17 hP
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 4), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n18 hP
          · exact n19 hP
          · exact n20 hP
          · exact n21 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 5), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n22 hP
          · exact n23 hP
          · exact n24 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 6), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n25 hP
          · exact n26 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 1), (31, 7), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n27 hP
      · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 7), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 6 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 1), (37, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n28 hP
          · exact n29 hP
          · exact n30 hP
          · exact n31 hP
          · exact n32 hP
          · exact n33 hP
        · rcases Nat.lt_or_ge 5 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 2), (37, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n34 hP
          · exact n35 hP
          · exact n36 hP
          · exact n37 hP
          · exact n38 hP
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 3), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n39 hP
          · exact n40 hP
          · exact n41 hP
          · exact n42 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 4), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n43 hP
          · exact n44 hP
          · exact n45 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 5), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n46 hP
          · exact n47 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 2), (31, 6), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n48 hP
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 6), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 5 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 1), (37, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n49 hP
          · exact n50 hP
          · exact n51 hP
          · exact n52 hP
          · exact n53 hP
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 2), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n54 hP
          · exact n55 hP
          · exact n56 hP
          · exact n57 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 3), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n58 hP
          · exact n59 hP
          · exact n60 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 4), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n61 hP
          · exact n62 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 3), (31, 5), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n63 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 5), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 1), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n64 hP
          · exact n65 hP
          · exact n66 hP
          · exact n67 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 2), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n68 hP
          · exact n69 hP
          · exact n70 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 3), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n71 hP
          · exact n72 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 4), (31, 4), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n73 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 4), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n74 hP
          · exact n75 hP
          · exact n76 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n77 hP
          · exact n78 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 5), (31, 3), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n79 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 6), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 6), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n80 hP
          · exact n81 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 6), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n82 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 7), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 1), (23, 7), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n83 hP
    · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 8), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 7), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 6 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 1), (37, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n84 hP
          · exact n85 hP
          · exact n86 hP
          · exact n87 hP
          · exact n88 hP
          · exact n89 hP
        · rcases Nat.lt_or_ge 5 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 2), (37, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n90 hP
          · exact n91 hP
          · exact n92 hP
          · exact n93 hP
          · exact n94 hP
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 3), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n95 hP
          · exact n96 hP
          · exact n97 hP
          · exact n98 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 4), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n99 hP
          · exact n100 hP
          · exact n101 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 5), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n102 hP
          · exact n103 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 1), (31, 6), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n104 hP
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 6), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 5 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 1), (37, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n105 hP
          · exact n106 hP
          · exact n107 hP
          · exact n108 hP
          · exact n109 hP
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 2), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n110 hP
          · exact n111 hP
          · exact n112 hP
          · exact n113 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 3), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n114 hP
          · exact n115 hP
          · exact n116 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 4), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n117 hP
          · exact n118 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 2), (31, 5), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n119 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 5), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 1), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n120 hP
          · exact n121 hP
          · exact n122 hP
          · exact n123 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 2), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n124 hP
          · exact n125 hP
          · exact n126 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 3), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n127 hP
          · exact n128 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 3), (31, 4), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n129 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 4), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n130 hP
          · exact n131 hP
          · exact n132 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n133 hP
          · exact n134 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 4), (31, 3), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n135 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 5), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 5), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n136 hP
          · exact n137 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 5), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n138 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 6), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 6), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n139 hP
          · exact n140 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 6), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n141 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 7), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 2), (23, 7), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n142 hP
    · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 7), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 6), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 5 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 1), (37, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n143 hP
          · exact n144 hP
          · exact n145 hP
          · exact n146 hP
          · exact n147 hP
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 2), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n148 hP
          · exact n149 hP
          · exact n150 hP
          · exact n151 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 3), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n152 hP
          · exact n153 hP
          · exact n154 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 4), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n155 hP
          · exact n156 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 1), (31, 5), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n157 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 5), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 1), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n158 hP
          · exact n159 hP
          · exact n160 hP
          · exact n161 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 2), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n162 hP
          · exact n163 hP
          · exact n164 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 3), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n165 hP
          · exact n166 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 2), (31, 4), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n167 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 5), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n168 hP
          · exact n169 hP
          · exact n170 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n171 hP
          · exact n172 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 3), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n173 hP
          · exact n174 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 3), (31, 4), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n175 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 4), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n176 hP
          · exact n177 hP
          · exact n178 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n179 hP
          · exact n180 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 4), (31, 3), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n181 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 5), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 5), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n182 hP
          · exact n183 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 5), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n184 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 6), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 3), (23, 6), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n185 hP
    · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 6), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 6), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 1), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n186 hP
          · exact n187 hP
          · exact n188 hP
          · exact n189 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 2), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n190 hP
          · exact n191 hP
          · exact n192 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 3), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n193 hP
          · exact n194 hP
          · exact n195 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 4), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n196 hP
          · exact n197 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 1), (31, 5), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n198 hP
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 5), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 1), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n199 hP
          · exact n200 hP
          · exact n201 hP
          · exact n202 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 2), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n203 hP
          · exact n204 hP
          · exact n205 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 3), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n206 hP
          · exact n207 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 2), (31, 4), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n208 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 4), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n209 hP
          · exact n210 hP
          · exact n211 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n212 hP
          · exact n213 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 3), (31, 3), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n214 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 4), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 4), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n215 hP
          · exact n216 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 4), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n217 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 5), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 4), (23, 5), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n218 hP
    · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 5), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 5), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 4 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 1), (37, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n219 hP
          · exact n220 hP
          · exact n221 hP
          · exact n222 hP
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 2), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n223 hP
          · exact n224 hP
          · exact n225 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 3), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n226 hP
          · exact n227 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 1), (31, 4), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n228 hP
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 4), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n229 hP
          · exact n230 hP
          · exact n231 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n232 hP
          · exact n233 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 2), (31, 3), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n234 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 3), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 3), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n235 hP
          · exact n236 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 3), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n237 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 4), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 5), (23, 4), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n238 hP
    · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 4), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 4), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 3 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 1), (37, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n239 hP
          · exact n240 hP
          · exact n241 hP
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 2), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n242 hP
          · exact n243 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 1), (31, 3), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n244 hP
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 2), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 2), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n245 hP
          · exact n246 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 2), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n247 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 3), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 6), (23, 3), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n248 hP
    · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 4), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 1), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 1), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n249 hP
          · exact n250 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 1), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n251 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 2), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 2), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n252 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 3), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 7), (23, 3), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n253 hP
    · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (23, 3), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (23, 1), (31, 3), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 2 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (23, 1), (31, 1), (37, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n254 hP
          · exact n255 hP
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (23, 1), (31, 2), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n256 hP
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (23, 2), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 8), (23, 2), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n257 hP
    · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
      · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 9), (23, 2), (31, 1), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
      interval_cases e3
      · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
        · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 9), (23, 1), (31, 2), (37, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
        interval_cases e4
        · rcases Nat.lt_or_ge 1 e5 with hk5 | hk5
          · exact ext_kill (l1 := [(3, 1), (5, 1), (13, 9), (23, 1), (31, 1), (37, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil)))))) (by decide +kernel)
          interval_cases e5
          · exact n258 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S175A

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := Erdos470S175A.link
