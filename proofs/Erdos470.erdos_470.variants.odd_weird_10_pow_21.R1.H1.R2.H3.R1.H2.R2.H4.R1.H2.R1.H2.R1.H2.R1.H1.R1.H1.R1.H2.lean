import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace S105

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

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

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


/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 15, 18]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (27 * u) + D ∧ 27 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (27 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (27 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (27 * (u * T)) + D ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (27 * (u * q ^ e * T)) + D := hW
        _ = 2 * (27 * (u * (q ^ e * T))) + D := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D < 27 ∧ D ∣ 90 := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (27 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 27 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (27 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (27 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (27 * u) * (q - 1) ^ ys.length)
          = 2 * (27 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 27 * u * q ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds) (hu : Nat.Coprime u 90)
    (h : Sol D u s lo ys) : s % 27 ≠ 0 ∧ Nat.gcd s u = 1 := by
  obtain ⟨hD0, hD27, hD90⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  constructor
  · intro h27
    have h1 : 27 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h27) W
    rw [hW] at h1
    have h2 : 27 ∣ 2 * (27 * (u * T)) := ⟨2 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (27 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    have hg90 : Nat.Coprime g 90 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg90 (dvd_trans hgD hD90)

private lemma prime_coprime90 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : Nat.Coprime q 90 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h' : q ∣ 2 * 3 * 3 * 5 := by simpa using h
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (27 * u))

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let m := 27 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (27 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (27 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (27 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo


/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (27 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := by
      simp only [leafB, Bool.and_eq_true] at h
      simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨hD0, -, -⟩ := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (27 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 27 * u * q ^ e < NB := by
      calc 27 * u * q ^ e = 27 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s)) = true then
        (s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hq17 : 17 ≤ q) (hu : Nat.Coprime u 90)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (27 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hcop : Nat.Coprime (u * q ^ j) 90 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime90 hq hq17))
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop hsol
        have hok := okB_of hf1 hf2 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hcop hdef D hD ys hlen ?_ hsol
        intro x hx
        have hu0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · subst h0; simp at hu
          · exact h0
        have hx1 := hhd x hx
        have : T ≤ 27 * (u * q ^ j * T) := by
          have hp : 0 < 27 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 27 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 27 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 27 * u * q ^ j * q ^ k' ≤ 27 * (u * q ^ e * T) := by
        calc 27 * u * q ^ j * q ^ k' ≤ 27 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 27 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : Nat.Coprime u 90)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq h17 hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := (Ds_pos hD).1
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hqh, c1, c2⟩

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))


private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_big {k u s lo hi : ℕ} (h : NB ≤ 27 * u * lo ^ k) : Good k u s lo hi := by
  intro _ _ D _ ys hlen _ hsol
  obtain ⟨W, T, -, hsz, hpow, -, -, -⟩ := sol_total D ys _ _ _ hsol
  rw [hlen] at hpow
  have : 27 * u * lo ^ k ≤ 27 * (u * T) := by
    calc 27 * u * lo ^ k ≤ 27 * u * T := Nat.mul_le_mul_left _ hpow
      _ = 27 * (u * T) := by ring
  omega

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro hu hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hu hsol
  rw [okB_of h1 h2 hdef] at h
  cases h

private def h0 : Good 2 574712047 30975956160 43 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 574712047 30975956160 43 1009 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 574712047 30975956160 1009 NB (by decide +kernel) rfl (by decide)))
private def h1 : Good 2 966090951007 52071337377600 43 NB :=
  chkN_sound [] (sk_nil) 2 966090951007 52071337377600 43 NB (by decide +kernel) rfl (by decide)
private def h2 : Good 2 14701141 791028480 45 NB :=
  chkN_sound [] (sk_nil) 2 14701141 791028480 45 NB (by decide +kernel) rfl (by decide)
private def h3 : Good 2 632149063 34032202560 45 NB :=
  chkN_sound [] (sk_nil) 2 632149063 34032202560 45 NB (by decide +kernel) rfl (by decide)
private def h4 : Good 2 27182409709 1463402688000 45 NB :=
  chkN_sound [] (sk_nil) 2 27182409709 1463402688000 45 NB (by decide +kernel) rfl (by decide)
private def h5 : Good 2 1168843617487 62926333561920 45 NB :=
  chkN_sound [] (sk_nil) 2 1168843617487 62926333561920 45 NB (by decide +kernel) rfl (by decide)
private def h6 : Good 2 16068689 862940160 49 NB :=
  chkN_sound [] (sk_nil) 2 16068689 862940160 49 NB (by decide +kernel) rfl (by decide)
private def h7 : Good 2 755228383 40576165440 49 NB :=
  chkN_sound [] (sk_nil) 2 755228383 40576165440 49 NB (by decide +kernel) rfl (by decide)
private def h8 : Good 2 1668299498047 89633612397120 49 NB :=
  chkN_sound [] (sk_nil) 2 1668299498047 89633612397120 49 NB (by decide +kernel) rfl (by decide)
private def h9 : Good 2 2697652877647 144582405760320 55 NB :=
  chkN_sound [] (sk_nil) 2 2697652877647 144582405760320 55 NB (by decide +kernel) rfl (by decide)
private def h10 : Good 2 20171333 1078675200 61 NB :=
  chkN_sound [] (sk_nil) 2 20171333 1078675200 61 NB (by decide +kernel) rfl (by decide)
private def h11 : Good 2 1190108647 63659814720 61 NB :=
  chkN_sound [] (sk_nil) 2 1190108647 63659814720 61 NB (by decide +kernel) rfl (by decide)
private def h12 : Good 2 70216410173 3755947046400 61 NB :=
  chkN_sound [] (sk_nil) 2 70216410173 3755947046400 61 NB (by decide +kernel) rfl (by decide)
private def h13 : Good 2 4142768200207 221600893715520 61 NB :=
  chkN_sound [] (sk_nil) 2 4142768200207 221600893715520 61 NB (by decide +kernel) rfl (by decide)
private def h14 : Good 2 6889406305327 367764259782720 69 NB :=
  chkN_sound [] (sk_nil) 2 6889406305327 367764259782720 69 NB (by decide +kernel) rfl (by decide)
private def h15 : Good 2 1723452367 91921104960 73 NB :=
  chkN_sound [] (sk_nil) 2 1723452367 91921104960 73 NB (by decide +kernel) rfl (by decide)
private def h16 : Good 2 24957751 1330366080 75 NB :=
  chkN_sound [] (sk_nil) 2 24957751 1330366080 75 NB (by decide +kernel) rfl (by decide)
private def h17 : Good 2 1821915823 97134701760 75 NB :=
  chkN_sound [] (sk_nil) 2 1821915823 97134701760 75 NB (by decide +kernel) rfl (by decide)
private def h18 : Good 2 27009073 1438233600 81 NB :=
  chkN_sound [] (sk_nil) 2 27009073 1438233600 81 NB (by decide +kernel) rfl (by decide)
private def h19 : Good 2 2355259543 125360036160 85 NB :=
  chkN_sound [] (sk_nil) 2 2355259543 125360036160 85 NB (by decide +kernel) rfl (by decide)
private def h20 : Good 3 341887 17977920 19 NB :=
  chkN_sound [(2, 574712047, 30975956160, 43), (2, 966090951007, 52071337377600, 43), (2, 14701141, 791028480, 45), (2, 632149063, 34032202560, 45), (2, 27182409709, 1463402688000, 45), (2, 1168843617487, 62926333561920, 45), (2, 16068689, 862940160, 49), (2, 755228383, 40576165440, 49), (2, 1668299498047, 89633612397120, 49), (2, 2697652877647, 144582405760320, 55), (2, 20171333, 1078675200, 61), (2, 1190108647, 63659814720, 61), (2, 70216410173, 3755947046400, 61), (2, 4142768200207, 221600893715520, 61), (2, 6889406305327, 367764259782720, 69), (2, 1723452367, 91921104960, 73), (2, 24957751, 1330366080, 75), (2, 1821915823, 97134701760, 75), (2, 27009073, 1438233600, 81), (2, 2355259543, 125360036160, 85)] (sk_cons h0 (sk_cons h1 (sk_cons h2 (sk_cons h3 (sk_cons h4 (sk_cons h5 (sk_cons h6 (sk_cons h7 (sk_cons h8 (sk_cons h9 (sk_cons h10 (sk_cons h11 (sk_cons h12 (sk_cons h13 (sk_cons h14 (sk_cons h15 (sk_cons h16 (sk_cons h17 (sk_cons h18 (sk_cons h19 (sk_nil))))))))))))))))))))) 3 341887 17977920 19 NB (by decide +kernel) rfl (by decide)
private def h21 : Good 2 166091781583 8953867510080 43 NB :=
  chkN_sound [] (sk_nil) 2 166091781583 8953867510080 43 NB (by decide +kernel) rfl (by decide)
private def h22 : Good 2 4248629749 228653610240 45 NB :=
  chkN_sound [] (sk_nil) 2 4248629749 228653610240 45 NB (by decide +kernel) rfl (by decide)
private def h23 : Good 2 182691079207 9837301913280 45 NB :=
  chkN_sound [] (sk_nil) 2 182691079207 9837301913280 45 NB (by decide +kernel) rfl (by decide)
private def h24 : Good 2 7855716405901 423009178944000 45 NB :=
  chkN_sound [] (sk_nil) 2 7855716405901 423009178944000 45 NB (by decide +kernel) rfl (by decide)
private def h25 : Good 2 4643851121 249440302080 49 NB :=
  chkN_sound [] (sk_nil) 2 4643851121 249440302080 49 NB (by decide +kernel) rfl (by decide)
private def h26 : Good 2 218261002687 11728890870720 49 NB :=
  chkN_sound [] (sk_nil) 2 218261002687 11728890870720 49 NB (by decide +kernel) rfl (by decide)
private def h27 : Good 2 5829515237 311800377600 61 NB :=
  chkN_sound [] (sk_nil) 2 5829515237 311800377600 61 NB (by decide +kernel) rfl (by decide)
private def h28 : Good 2 343941398983 18401418951360 61 NB :=
  chkN_sound [] (sk_nil) 2 343941398983 18401418951360 61 NB (by decide +kernel) rfl (by decide)
private def h29 : Good 2 498077734063 26570588844480 73 NB :=
  chkN_sound [] (sk_nil) 2 498077734063 26570588844480 73 NB (by decide +kernel) rfl (by decide)
private def h30 : Good 2 7212790039 384553799040 75 NB :=
  chkN_sound [] (sk_nil) 2 7212790039 384553799040 75 NB (by decide +kernel) rfl (by decide)
private def h31 : Good 2 7805622097 415733836800 81 NB :=
  chkN_sound [] (sk_nil) 2 7805622097 415733836800 81 NB (by decide +kernel) rfl (by decide)
private def h32 : Good 3 98805343 5196672960 19 NB :=
  chkN_sound [(2, 166091781583, 8953867510080, 43), (2, 4248629749, 228653610240, 45), (2, 182691079207, 9837301913280, 45), (2, 7855716405901, 423009178944000, 45), (2, 4643851121, 249440302080, 49), (2, 218261002687, 11728890870720, 49), (2, 5829515237, 311800377600, 61), (2, 343941398983, 18401418951360, 61), (2, 498077734063, 26570588844480, 73), (2, 7212790039, 384553799040, 75), (2, 7805622097, 415733836800, 81)] (sk_cons h21 (sk_cons h22 (sk_cons h23 (sk_cons h24 (sk_cons h25 (sk_cons h26 (sk_cons h27 (sk_cons h28 (sk_cons h29 (sk_cons h30 (sk_cons h31 (sk_nil)))))))))))) 3 98805343 5196672960 19 NB (by decide +kernel) rfl (by decide)
private def h33 : Good 2 48000524877487 2587669526592960 43 NB :=
  chkN_sound [] (sk_nil) 2 48000524877487 2587669526592960 43 NB (by decide +kernel) rfl (by decide)
private def h34 : Good 2 1227853997461 66080939738880 45 NB :=
  chkN_sound [] (sk_nil) 2 1227853997461 66080939738880 45 NB (by decide +kernel) rfl (by decide)
private def h35 : Good 2 52797721890823 2842982248311360 45 NB :=
  chkN_sound [] (sk_nil) 2 52797721890823 2842982248311360 45 NB (by decide +kernel) rfl (by decide)
private def h36 : Good 2 63077429776543 3389651840696640 49 NB :=
  chkN_sound [] (sk_nil) 2 63077429776543 3389651840696640 49 NB (by decide +kernel) rfl (by decide)
private def h37 : Good 3 28554744127 1501839539520 19 NB :=
  chkN_sound [(2, 48000524877487, 2587669526592960, 43), (2, 1227853997461, 66080939738880, 45), (2, 52797721890823, 2842982248311360, 45), (2, 63077429776543, 3389651840696640, 49)] (sk_cons h33 (sk_cons h34 (sk_cons h35 (sk_cons h36 (sk_nil))))) 3 28554744127 1501839539520 19 NB (by decide +kernel) rfl (by decide)
private def h38 : Good 3 8252321052703 434031627975360 19 NB :=
  chkN_sound [] (sk_nil) 3 8252321052703 434031627975360 19 NB (by decide +kernel) rfl (by decide)
private def h39 : Good 2 651833 35136000 31 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 651833 35136000 31 991 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 651833 35136000 991 NB (by decide +kernel) rfl (by decide)))
private def h40 : Good 2 548191553 29584512000 31 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 548191553 29584512000 31 2047 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 548191553 29584512000 2047 3083 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 548191553 29584512000 3083 NB (by decide +kernel) rfl (by decide)))
private def h41 : Good 2 15897555037 857952019200 31 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 15897555037 857952019200 31 2179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 15897555037 857952019200 2179 NB (by decide +kernel) rfl (by decide)))
private def h42 : Good 2 696787 37478400 33 NB :=
  chkN_sound [] (sk_nil) 2 696787 37478400 33 NB (by decide +kernel) rfl (by decide)
private def h43 : Good 2 21600397 1163001600 33 NB :=
  chkN_sound [] (sk_nil) 2 21600397 1163001600 33 NB (by decide +kernel) rfl (by decide)
private def h44 : Good 2 20757981517 1117682016000 33 NB :=
  chkN_sound [] (sk_nil) 2 20757981517 1117682016000 33 NB (by decide +kernel) rfl (by decide)
private def h45 : Good 2 19948420237837 1074092454854400 33 NB :=
  chkN_sound [] (sk_nil) 2 19948420237837 1074092454854400 33 NB (by decide +kernel) rfl (by decide)
private def h46 : Good 2 42125516797 2255990035200 39 NB :=
  chkN_sound [] (sk_nil) 2 42125516797 2255990035200 39 NB (by decide +kernel) rfl (by decide)
private def h47 : Good 2 57669832495093 3088450402694400 39 NB :=
  chkN_sound [] (sk_nil) 2 57669832495093 3088450402694400 39 NB (by decide +kernel) rfl (by decide)
private def h48 : Good 2 37783837 2017977600 43 NB :=
  chkN_sound [] (sk_nil) 2 37783837 2017977600 43 NB (by decide +kernel) rfl (by decide)
private def h49 : Good 2 63514629997 3392269536000 43 NB :=
  chkN_sound [] (sk_nil) 2 63514629997 3392269536000 43 NB (by decide +kernel) rfl (by decide)
private def h50 : Good 2 966511 51532800 45 NB :=
  chkN_sound [] (sk_nil) 2 966511 51532800 45 NB (by decide +kernel) rfl (by decide)
private def h51 : Good 2 41559973 2217081600 45 NB :=
  chkN_sound [] (sk_nil) 2 41559973 2217081600 45 NB (by decide +kernel) rfl (by decide)
private def h52 : Good 2 1787078839 95335680000 45 NB :=
  chkN_sound [] (sk_nil) 2 1787078839 95335680000 45 NB (by decide +kernel) rfl (by decide)
private def h53 : Good 2 76844390077 4099435411200 45 NB :=
  chkN_sound [] (sk_nil) 2 76844390077 4099435411200 45 NB (by decide +kernel) rfl (by decide)
private def h54 : Good 2 1056419 56217600 49 NB :=
  chkN_sound [] (sk_nil) 2 1056419 56217600 49 NB (by decide +kernel) rfl (by decide)
private def h55 : Good 2 49651693 2643398400 49 NB :=
  chkN_sound [] (sk_nil) 2 49651693 2643398400 49 NB (by decide +kernel) rfl (by decide)
private def h56 : Good 2 109680589837 5839323283200 49 NB :=
  chkN_sound [] (sk_nil) 2 109680589837 5839323283200 49 NB (by decide +kernel) rfl (by decide)
private def h57 : Good 2 177354341437 9419049235200 55 NB :=
  chkN_sound [] (sk_nil) 2 177354341437 9419049235200 55 NB (by decide +kernel) rfl (by decide)
private def h58 : Good 2 1326143 70272000 61 NB :=
  chkN_sound [] (sk_nil) 2 1326143 70272000 61 NB (by decide +kernel) rfl (by decide)
private def h59 : Good 2 78242437 4147219200 61 NB :=
  chkN_sound [] (sk_nil) 2 78242437 4147219200 61 NB (by decide +kernel) rfl (by decide)
private def h60 : Good 2 1505959 79641600 69 NB :=
  chkN_sound [] (sk_nil) 2 1505959 79641600 69 NB (by decide +kernel) rfl (by decide)
private def h61 : Good 3 22477 1171200 21 NB :=
  chkN_sound [(2, 651833, 35136000, 31), (2, 548191553, 29584512000, 31), (2, 15897555037, 857952019200, 31), (2, 696787, 37478400, 33), (2, 21600397, 1163001600, 33), (2, 20757981517, 1117682016000, 33), (2, 19948420237837, 1074092454854400, 33), (2, 42125516797, 2255990035200, 39), (2, 57669832495093, 3088450402694400, 39), (2, 37783837, 2017977600, 43), (2, 63514629997, 3392269536000, 43), (2, 966511, 51532800, 45), (2, 41559973, 2217081600, 45), (2, 1787078839, 95335680000, 45), (2, 76844390077, 4099435411200, 45), (2, 1056419, 56217600, 49), (2, 49651693, 2643398400, 49), (2, 109680589837, 5839323283200, 49), (2, 177354341437, 9419049235200, 55), (2, 1326143, 70272000, 61), (2, 78242437, 4147219200, 61), (2, 1505959, 79641600, 69)] (sk_cons h39 (sk_cons h40 (sk_cons h41 (sk_cons h42 (sk_cons h43 (sk_cons h44 (sk_cons h45 (sk_cons h46 (sk_cons h47 (sk_cons h48 (sk_cons h49 (sk_cons h50 (sk_cons h51 (sk_cons h52 (sk_cons h53 (sk_cons h54 (sk_cons h55 (sk_cons h56 (sk_cons h57 (sk_cons h58 (sk_cons h59 (sk_cons h60 (sk_nil))))))))))))))))))))))) 3 22477 1171200 21 NB (by decide +kernel) rfl (by decide)
private def h62 : Good 2 13238953 713963520 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 13238953 713963520 33 1249 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 13238953 713963520 1249 NB (by decide +kernel) rfl (by decide)))
private def h63 : Good 2 394401648823 21291842404800 33 NB :=
  (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 394401648823 21291842404800 33 3575 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 394401648823 21291842404800 3575 5437 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 394401648823 21291842404800 5437 7081 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 394401648823 21291842404800 7081 NB (by decide +kernel) rfl (by decide)))
private def h64 : Good 2 800384819143 42976610170560 39 NB :=
  chkN_sound [] (sk_nil) 2 800384819143 42976610170560 39 NB (by decide +kernel) rfl (by decide)
private def h65 : Good 2 717892903 38442473280 43 NB :=
  chkN_sound [] (sk_nil) 2 717892903 38442473280 43 NB (by decide +kernel) rfl (by decide)
private def h66 : Good 2 1206777969943 64622734660800 43 NB :=
  chkN_sound [] (sk_nil) 2 1206777969943 64622734660800 43 NB (by decide +kernel) rfl (by decide)
private def h67 : Good 2 18363709 981699840 45 NB :=
  chkN_sound [] (sk_nil) 2 18363709 981699840 45 NB (by decide +kernel) rfl (by decide)
private def h68 : Good 2 33954497941 1816144704000 45 NB :=
  chkN_sound [] (sk_nil) 2 33954497941 1816144704000 45 NB (by decide +kernel) rfl (by decide)
private def h69 : Good 2 943382167 50356739520 49 NB :=
  chkN_sound [] (sk_nil) 2 943382167 50356739520 49 NB (by decide +kernel) rfl (by decide)
private def h70 : Good 2 1486606303 79004525760 61 NB :=
  chkN_sound [] (sk_nil) 2 1486606303 79004525760 61 NB (by decide +kernel) rfl (by decide)
private def h71 : Good 2 28613221 1517172480 69 NB :=
  chkN_sound [] (sk_nil) 2 28613221 1517172480 69 NB (by decide +kernel) rfl (by decide)
private def h72 : Good 3 427063 22311360 21 NB :=
  chkN_sound [(2, 13238953, 713963520, 33), (2, 394401648823, 21291842404800, 33), (2, 800384819143, 42976610170560, 39), (2, 717892903, 38442473280, 43), (2, 1206777969943, 64622734660800, 43), (2, 18363709, 981699840, 45), (2, 33954497941, 1816144704000, 45), (2, 943382167, 50356739520, 49), (2, 1486606303, 79004525760, 61), (2, 28613221, 1517172480, 69)] (sk_cons h62 (sk_cons h63 (sk_cons h64 (sk_cons h65 (sk_cons h66 (sk_cons h67 (sk_cons h68 (sk_cons h69 (sk_cons h70 (sk_cons h71 (sk_nil))))))))))) 3 427063 22311360 21 NB (by decide +kernel) rfl (by decide)
private def h73 : Good 2 251540107 13567180800 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 251540107 13567180800 33 1283 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 251540107 13567180800 1283 NB (by decide +kernel) rfl (by decide)))
private def h74 : Good 2 7797743317 421006579200 33 NB :=
  (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 7797743317 421006579200 33 3061 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 7797743317 421006579200 3061 6301 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 7797743317 421006579200 6301 7963 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 7797743317 421006579200 7963 9649 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 7797743317 421006579200 9649 11299 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 7797743317 421006579200 11299 NB (by decide +kernel) rfl (by decide)))
private def h75 : Good 2 7493631327637 404600889792000 33 NB :=
  chkN_sound [] (sk_nil) 2 7493631327637 404600889792000 33 NB (by decide +kernel) rfl (by decide)
private def h76 : Good 2 15207311563717 816668392742400 39 NB :=
  chkN_sound [] (sk_nil) 2 15207311563717 816668392742400 39 NB (by decide +kernel) rfl (by decide)
private def h77 : Good 2 13639965157 730507891200 43 NB :=
  chkN_sound [] (sk_nil) 2 13639965157 730507891200 43 NB (by decide +kernel) rfl (by decide)
private def h78 : Good 2 22928781428917 1228001572032000 43 NB :=
  chkN_sound [] (sk_nil) 2 22928781428917 1228001572032000 43 NB (by decide +kernel) rfl (by decide)
private def h79 : Good 2 348910471 18654873600 45 NB :=
  chkN_sound [] (sk_nil) 2 348910471 18654873600 45 NB (by decide +kernel) rfl (by decide)
private def h80 : Good 2 15003150253 802583539200 45 NB :=
  chkN_sound [] (sk_nil) 2 15003150253 802583539200 45 NB (by decide +kernel) rfl (by decide)
private def h81 : Good 2 645135460879 34511516160000 45 NB :=
  chkN_sound [] (sk_nil) 2 645135460879 34511516160000 45 NB (by decide +kernel) rfl (by decide)
private def h82 : Good 2 381367259 20350771200 49 NB :=
  chkN_sound [] (sk_nil) 2 381367259 20350771200 49 NB (by decide +kernel) rfl (by decide)
private def h83 : Good 2 17924261173 956910220800 49 NB :=
  chkN_sound [] (sk_nil) 2 17924261173 956910220800 49 NB (by decide +kernel) rfl (by decide)
private def h84 : Good 2 478737623 25438464000 61 NB :=
  chkN_sound [] (sk_nil) 2 478737623 25438464000 61 NB (by decide +kernel) rfl (by decide)
private def h85 : Good 2 28245519757 1501293350400 61 NB :=
  chkN_sound [] (sk_nil) 2 28245519757 1501293350400 61 NB (by decide +kernel) rfl (by decide)
private def h86 : Good 2 543651199 28830259200 69 NB :=
  chkN_sound [] (sk_nil) 2 543651199 28830259200 69 NB (by decide +kernel) rfl (by decide)
private def h87 : Good 3 8114197 423974400 21 NB :=
  chkN_sound [(2, 251540107, 13567180800, 33), (2, 7797743317, 421006579200, 33), (2, 7493631327637, 404600889792000, 33), (2, 15207311563717, 816668392742400, 39), (2, 13639965157, 730507891200, 43), (2, 22928781428917, 1228001572032000, 43), (2, 348910471, 18654873600, 45), (2, 15003150253, 802583539200, 45), (2, 645135460879, 34511516160000, 45), (2, 381367259, 20350771200, 49), (2, 17924261173, 956910220800, 49), (2, 478737623, 25438464000, 61), (2, 28245519757, 1501293350400, 61), (2, 543651199, 28830259200, 69)] (sk_cons h73 (sk_cons h74 (sk_cons h75 (sk_cons h76 (sk_cons h77 (sk_cons h78 (sk_cons h79 (sk_cons h80 (sk_cons h81 (sk_cons h82 (sk_cons h83 (sk_cons h84 (sk_cons h85 (sk_cons h86 (sk_nil))))))))))))))) 3 8114197 423974400 21 NB (by decide +kernel) rfl (by decide)
private def h88 : Good 2 4779262033 257778309120 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 4779262033 257778309120 33 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 4779262033 257778309120 1357 NB (by decide +kernel) rfl (by decide)))
private def h89 : Good 2 148157123023 7999183154880 33 NB :=
  (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 148157123023 7999183154880 33 3499 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 148157123023 7999183154880 3499 6703 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 148157123023 7999183154880 6703 8491 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 148157123023 7999183154880 8491 10183 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 148157123023 7999183154880 10183 11835 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 148157123023 7999183154880 11835 NB (by decide +kernel) rfl (by decide)))
private def h90 : Good 2 142378995225103 7687472790148800 33 NB :=
  chkN_sound [] (sk_nil) 2 142378995225103 7687472790148800 33 NB (by decide +kernel) rfl (by decide)
private def h91 : Good 2 288938919710623 15516812261607360 39 NB :=
  chkN_sound [] (sk_nil) 2 288938919710623 15516812261607360 39 NB (by decide +kernel) rfl (by decide)
private def h92 : Good 2 259159337983 13879750831680 43 NB :=
  chkN_sound [] (sk_nil) 2 259159337983 13879750831680 43 NB (by decide +kernel) rfl (by decide)
private def h93 : Good 2 435646847149423 23332199482084800 43 NB :=
  chkN_sound [] (sk_nil) 2 435646847149423 23332199482084800 43 NB (by decide +kernel) rfl (by decide)
private def h94 : Good 2 6629298949 354445175040 45 NB :=
  chkN_sound [] (sk_nil) 2 6629298949 354445175040 45 NB (by decide +kernel) rfl (by decide)
private def h95 : Good 2 285059854807 15249198098880 45 NB :=
  chkN_sound [] (sk_nil) 2 285059854807 15249198098880 45 NB (by decide +kernel) rfl (by decide)
private def h96 : Good 2 12257573756701 655723573824000 45 NB :=
  chkN_sound [] (sk_nil) 2 12257573756701 655723573824000 45 NB (by decide +kernel) rfl (by decide)
private def h97 : Good 2 7245977921 386667463680 49 NB :=
  chkN_sound [] (sk_nil) 2 7245977921 386667463680 49 NB (by decide +kernel) rfl (by decide)
private def h98 : Good 2 340560962287 18181426365120 49 NB :=
  chkN_sound [] (sk_nil) 2 340560962287 18181426365120 49 NB (by decide +kernel) rfl (by decide)
private def h99 : Good 3 154169743 8055572160 21 NB :=
  chkN_sound [(2, 4779262033, 257778309120, 33), (2, 148157123023, 7999183154880, 33), (2, 142378995225103, 7687472790148800, 33), (2, 288938919710623, 15516812261607360, 39), (2, 259159337983, 13879750831680, 43), (2, 435646847149423, 23332199482084800, 43), (2, 6629298949, 354445175040, 45), (2, 285059854807, 15249198098880, 45), (2, 12257573756701, 655723573824000, 45), (2, 7245977921, 386667463680, 49), (2, 340560962287, 18181426365120, 49)] (sk_cons h88 (sk_cons h89 (sk_cons h90 (sk_cons h91 (sk_cons h92 (sk_cons h93 (sk_cons h94 (sk_cons h95 (sk_cons h96 (sk_cons h97 (sk_cons h98 (sk_nil)))))))))))) 3 154169743 8055572160 21 NB (by decide +kernel) rfl (by decide)
private def h100 : Good 2 1725313593913 93058007070720 33 NB :=
  chkN_sound [] (sk_nil) 2 1725313593913 93058007070720 33 NB (by decide +kernel) rfl (by decide)
private def h101 : Good 2 53484721411303 2887706281913280 33 NB :=
  chkN_sound [] (sk_nil) 2 53484721411303 2887706281913280 33 NB (by decide +kernel) rfl (by decide)
private def h102 : Good 3 55655277223 2908062720960 21 NB :=
  chkN_sound [(2, 1725313593913, 93058007070720, 33), (2, 53484721411303, 2887706281913280, 33)] (sk_cons h100 (sk_cons h101 (sk_nil))) 3 55655277223 2908062720960 21 NB (by decide +kernel) rfl (by decide)
private def h103 : Good 3 1057450267237 55253191756800 21 NB :=
  chkN_sound [] (sk_nil) 3 1057450267237 55253191756800 21 NB (by decide +kernel) rfl (by decide)
private def h104 : Good 2 19244408729 1029542423040 31 NB :=
  chkN_sound [] (sk_nil) 2 19244408729 1029542423040 31 NB (by decide +kernel) rfl (by decide)
private def h105 : Good 2 843479 44974080 33 NB :=
  chkN_sound [] (sk_nil) 2 843479 44974080 33 NB (by decide +kernel) rfl (by decide)
private def h106 : Good 2 25128082889 1341218419200 33 NB :=
  chkN_sound [] (sk_nil) 2 25128082889 1341218419200 33 NB (by decide +kernel) rfl (by decide)
private def h107 : Good 2 1006733 53406720 39 NB :=
  chkN_sound [] (sk_nil) 2 1006733 53406720 39 NB (by decide +kernel) rfl (by decide)
private def h108 : Good 2 1378217477 73167206400 39 NB :=
  chkN_sound [] (sk_nil) 2 1378217477 73167206400 39 NB (by decide +kernel) rfl (by decide)
private def h109 : Good 2 45738329 2421573120 43 NB :=
  chkN_sound [] (sk_nil) 2 45738329 2421573120 43 NB (by decide +kernel) rfl (by decide)
private def h110 : Good 2 1169987 61839360 45 NB :=
  chkN_sound [] (sk_nil) 2 1169987 61839360 45 NB (by decide +kernel) rfl (by decide)
private def h111 : Good 2 60104681 3172078080 49 NB :=
  chkN_sound [] (sk_nil) 2 60104681 3172078080 49 NB (by decide +kernel) rfl (by decide)
private def h112 : Good 3 27209 1405440 25 NB :=
  chkN_sound [(2, 19244408729, 1029542423040, 31), (2, 843479, 44974080, 33), (2, 25128082889, 1341218419200, 33), (2, 1006733, 53406720, 39), (2, 1378217477, 73167206400, 39), (2, 45738329, 2421573120, 43), (2, 1169987, 61839360, 45), (2, 60104681, 3172078080, 49)] (sk_cons h104 (sk_cons h105 (sk_cons h106 (sk_cons h107 (sk_cons h108 (sk_cons h109 (sk_cons h110 (sk_cons h111 (sk_nil))))))))) 3 27209 1405440 25 NB (by decide +kernel) rfl (by decide)
private def h113 : Good 2 446200391 23836262400 33 NB :=
  chkN_sound [] (sk_nil) 2 446200391 23836262400 33 NB (by decide +kernel) rfl (by decide)
private def h114 : Good 2 532561757 28305561600 39 NB :=
  chkN_sound [] (sk_nil) 2 532561757 28305561600 39 NB (by decide +kernel) rfl (by decide)
private def h115 : Good 2 618923123 32774860800 45 NB :=
  chkN_sound [] (sk_nil) 2 618923123 32774860800 45 NB (by decide +kernel) rfl (by decide)
private def h116 : Good 3 14393561 744883200 25 NB :=
  chkN_sound [(2, 446200391, 23836262400, 33), (2, 532561757, 28305561600, 39), (2, 618923123, 32774860800, 45)] (sk_cons h113 (sk_cons h114 (sk_cons h115 (sk_nil)))) 3 14393561 744883200 25 NB (by decide +kernel) rfl (by decide)
private def h117 : Good 2 9600505187 513971164800 31 NB :=
  chkN_sound [] (sk_nil) 2 9600505187 513971164800 31 NB (by decide +kernel) rfl (by decide)
private def h118 : Good 2 8074024862267 432763720761600 31 NB :=
  chkN_sound [] (sk_nil) 2 8074024862267 432763720761600 31 NB (by decide +kernel) rfl (by decide)
private def h119 : Good 2 234146721005743 12550165034458560 31 NB :=
  chkN_sound [] (sk_nil) 2 234146721005743 12550165034458560 31 NB (by decide +kernel) rfl (by decide)
private def h120 : Good 2 10262608993 548235909120 33 NB :=
  chkN_sound [] (sk_nil) 2 10262608993 548235909120 33 NB (by decide +kernel) rfl (by decide)
private def h121 : Good 2 318140878783 17012445554880 33 NB :=
  chkN_sound [] (sk_nil) 2 318140878783 17012445554880 33 NB (by decide +kernel) rfl (by decide)
private def h122 : Good 2 12248920411 651030142080 39 NB :=
  chkN_sound [] (sk_nil) 2 12248920411 651030142080 39 NB (by decide +kernel) rfl (by decide)
private def h123 : Good 2 556498248943 29519077231680 43 NB :=
  chkN_sound [] (sk_nil) 2 556498248943 29519077231680 43 NB (by decide +kernel) rfl (by decide)
private def h124 : Good 2 14235231829 753824375040 45 NB :=
  chkN_sound [] (sk_nil) 2 14235231829 753824375040 45 NB (by decide +kernel) rfl (by decide)
private def h125 : Good 3 331051903 17132372160 25 NB :=
  chkN_sound [(2, 9600505187, 513971164800, 31), (2, 8074024862267, 432763720761600, 31), (2, 234146721005743, 12550165034458560, 31), (2, 10262608993, 548235909120, 33), (2, 318140878783, 17012445554880, 33), (2, 12248920411, 651030142080, 39), (2, 556498248943, 29519077231680, 43), (2, 14235231829, 753824375040, 45)] (sk_cons h117 (sk_cons h118 (sk_cons h119 (sk_cons h120 (sk_cons h121 (sk_cons h122 (sk_cons h123 (sk_cons h124 (sk_nil))))))))) 3 331051903 17132372160 25 NB (by decide +kernel) rfl (by decide)
private def h126 : Good 3 175126456687 9063026278080 25 NB :=
  chkN_sound [] (sk_nil) 3 175126456687 9063026278080 25 NB (by decide +kernel) rfl (by decide)
private def h127 : Good 2 1063517 56217600 33 NB :=
  chkN_sound [] (sk_nil) 2 1063517 56217600 33 NB (by decide +kernel) rfl (by decide)
private def h128 : Good 3 34307 1756800 31 NB :=
  chkN_sound [(2, 1063517, 56217600, 33)] (sk_cons h127 (sk_nil)) 3 34307 1756800 31 NB (by decide +kernel) rfl (by decide)
private def h129 : Good 3 28852187 1479225600 31 NB :=
  chkN_sound [] (sk_nil) 3 28852187 1479225600 31 NB (by decide +kernel) rfl (by decide)
private def h130 : Good 3 836713423 42897600960 31 NB :=
  chkN_sound [] (sk_nil) 3 836713423 42897600960 31 NB (by decide +kernel) rfl (by decide)
private def h131 : Good 3 36673 1873920 33 NB :=
  chkN_sound [] (sk_nil) 3 36673 1873920 33 NB (by decide +kernel) rfl (by decide)
private def h132 : Good 3 1136863 58150080 33 NB :=
  chkN_sound [] (sk_nil) 3 1136863 58150080 33 NB (by decide +kernel) rfl (by decide)
private def h133 : Good 3 1092525343 55884100800 33 NB :=
  chkN_sound [] (sk_nil) 3 1092525343 55884100800 33 NB (by decide +kernel) rfl (by decide)
private def h134 : Good 3 43771 2225280 39 NB :=
  chkN_sound [] (sk_nil) 3 43771 2225280 39 NB (by decide +kernel) rfl (by decide)
private def g_4_1183_58560_17 : Good 4 1183 58560 17 NB :=
  chkN_sound [(3, 341887, 17977920, 19), (3, 98805343, 5196672960, 19), (3, 28554744127, 1501839539520, 19), (3, 8252321052703, 434031627975360, 19), (3, 22477, 1171200, 21), (3, 427063, 22311360, 21), (3, 8114197, 423974400, 21), (3, 154169743, 8055572160, 21), (3, 55655277223, 2908062720960, 21), (3, 1057450267237, 55253191756800, 21), (3, 27209, 1405440, 25), (3, 14393561, 744883200, 25), (3, 331051903, 17132372160, 25), (3, 175126456687, 9063026278080, 25), (3, 34307, 1756800, 31), (3, 28852187, 1479225600, 31), (3, 836713423, 42897600960, 31), (3, 36673, 1873920, 33), (3, 1136863, 58150080, 33), (3, 1092525343, 55884100800, 33), (3, 43771, 2225280, 39)] (sk_cons h20 (sk_cons h32 (sk_cons h37 (sk_cons h38 (sk_cons h61 (sk_cons h72 (sk_cons h87 (sk_cons h99 (sk_cons h102 (sk_cons h103 (sk_cons h112 (sk_cons h116 (sk_cons h125 (sk_cons h126 (sk_cons h128 (sk_cons h129 (sk_cons h130 (sk_cons h131 (sk_cons h132 (sk_cons h133 (sk_cons h134 (sk_nil)))))))))))))))))))))) 4 1183 58560 17 NB (by decide +kernel) rfl (by decide)
private def h135 : Good 2 125754083 6772366080 39 NB :=
  chkN_sound [] (sk_nil) 2 125754083 6772366080 39 NB (by decide +kernel) rfl (by decide)
private def h136 : Good 2 172157339627 9278141529600 39 NB :=
  chkN_sound [] (sk_nil) 2 172157339627 9278141529600 39 NB (by decide +kernel) rfl (by decide)
private def h137 : Good 2 6369821566199 343291414815360 39 NB :=
  chkN_sound [] (sk_nil) 2 6369821566199 343291414815360 39 NB (by decide +kernel) rfl (by decide)
private def h138 : Good 2 5713313879 307073335680 43 NB :=
  chkN_sound [] (sk_nil) 2 5713313879 307073335680 43 NB (by decide +kernel) rfl (by decide)
private def h139 : Good 2 9604080630599 516197762524800 43 NB :=
  chkN_sound [] (sk_nil) 2 9604080630599 516197762524800 43 NB (by decide +kernel) rfl (by decide)
private def h140 : Good 2 146146637 7841687040 45 NB :=
  chkN_sound [] (sk_nil) 2 146146637 7841687040 45 NB (by decide +kernel) rfl (by decide)
private def h141 : Good 2 270225131813 14507121024000 45 NB :=
  chkN_sound [] (sk_nil) 2 270225131813 14507121024000 45 NB (by decide +kernel) rfl (by decide)
private def h142 : Good 2 11619680667959 623806382252160 45 NB :=
  chkN_sound [] (sk_nil) 2 11619680667959 623806382252160 45 NB (by decide +kernel) rfl (by decide)
private def h143 : Good 2 7507858631 402242901120 49 NB :=
  chkN_sound [] (sk_nil) 2 7507858631 402242901120 49 NB (by decide +kernel) rfl (by decide)
private def h144 : Good 2 11831080079 631077586560 61 NB :=
  chkN_sound [] (sk_nil) 2 11831080079 631077586560 61 NB (by decide +kernel) rfl (by decide)
private def h145 : Good 2 207324299 11049649920 63 NB :=
  chkN_sound [] (sk_nil) 2 207324299 11049649920 63 NB (by decide +kernel) rfl (by decide)
private def h146 : Good 2 248109407 13188291840 75 NB :=
  chkN_sound [] (sk_nil) 2 248109407 13188291840 75 NB (by decide +kernel) rfl (by decide)
private def h147 : Good 3 3398759 178220160 19 NB :=
  chkN_sound [(2, 125754083, 6772366080, 39), (2, 172157339627, 9278141529600, 39), (2, 6369821566199, 343291414815360, 39), (2, 5713313879, 307073335680, 43), (2, 9604080630599, 516197762524800, 43), (2, 146146637, 7841687040, 45), (2, 270225131813, 14507121024000, 45), (2, 11619680667959, 623806382252160, 45), (2, 7507858631, 402242901120, 49), (2, 11831080079, 631077586560, 61), (2, 207324299, 11049649920, 63), (2, 248109407, 13188291840, 75)] (sk_cons h135 (sk_cons h136 (sk_cons h137 (sk_cons h138 (sk_cons h139 (sk_cons h140 (sk_cons h141 (sk_cons h142 (sk_cons h143 (sk_cons h144 (sk_cons h145 (sk_cons h146 (sk_nil))))))))))))) 3 3398759 178220160 19 NB (by decide +kernel) rfl (by decide)
private def h148 : Good 2 97126335943 5237306336320 43 NB :=
  chkN_sound [] (sk_nil) 2 97126335943 5237306336320 43 NB (by decide +kernel) rfl (by decide)
private def h149 : Good 2 163269370720183 8804039616395200 43 NB :=
  chkN_sound [] (sk_nil) 2 163269370720183 8804039616395200 43 NB (by decide +kernel) rfl (by decide)
private def h150 : Good 2 2484492829 133744328960 45 NB :=
  chkN_sound [] (sk_nil) 2 2484492829 133744328960 45 NB (by decide +kernel) rfl (by decide)
private def h151 : Good 2 106833191647 5754045789120 45 NB :=
  chkN_sound [] (sk_nil) 2 106833191647 5754045789120 45 NB (by decide +kernel) rfl (by decide)
private def h152 : Good 2 4593827240821 247427008576000 45 NB :=
  chkN_sound [] (sk_nil) 2 4593827240821 247427008576000 45 NB (by decide +kernel) rfl (by decide)
private def h153 : Good 2 197534571355303 10639364408411840 45 NB :=
  chkN_sound [] (sk_nil) 2 197534571355303 10639364408411840 45 NB (by decide +kernel) rfl (by decide)
private def h154 : Good 2 2715608441 145902904320 49 NB :=
  chkN_sound [] (sk_nil) 2 2715608441 145902904320 49 NB (by decide +kernel) rfl (by decide)
private def h155 : Good 2 127633596727 6860476146880 49 NB :=
  chkN_sound [] (sk_nil) 2 127633596727 6860476146880 49 NB (by decide +kernel) rfl (by decide)
private def h156 : Good 2 281942615169943 15154937711362240 49 NB :=
  chkN_sound [] (sk_nil) 2 281942615169943 15154937711362240 49 NB (by decide +kernel) rfl (by decide)
private def h157 : Good 2 455903336322343 24445487522568640 55 NB :=
  chkN_sound [] (sk_nil) 2 455903336322343 24445487522568640 55 NB (by decide +kernel) rfl (by decide)
private def h158 : Good 2 3408955277 182378630400 61 NB :=
  chkN_sound [] (sk_nil) 2 3408955277 182378630400 61 NB (by decide +kernel) rfl (by decide)
private def h159 : Good 2 201128361343 10763378837440 61 NB :=
  chkN_sound [] (sk_nil) 2 201128361343 10763378837440 61 NB (by decide +kernel) rfl (by decide)
private def h160 : Good 2 11866573319237 635042391052800 61 NB :=
  chkN_sound [] (sk_nil) 2 11866573319237 635042391052800 61 NB (by decide +kernel) rfl (by decide)
private def h161 : Good 2 3524513083 188457918080 63 NB :=
  chkN_sound [] (sk_nil) 2 3524513083 188457918080 63 NB (by decide +kernel) rfl (by decide)
private def h162 : Good 2 13114713181843 701440371093760 63 NB :=
  chkN_sound [] (sk_nil) 2 13114713181843 701440371093760 63 NB (by decide +kernel) rfl (by decide)
private def h163 : Good 2 4102302113 218854356480 73 NB :=
  chkN_sound [] (sk_nil) 2 4102302113 218854356480 73 NB (by decide +kernel) rfl (by decide)
private def h164 : Good 2 291263450023 15541698953920 73 NB :=
  chkN_sound [] (sk_nil) 2 291263450023 15541698953920 73 NB (by decide +kernel) rfl (by decide)
private def h165 : Good 2 4217859919 224933644160 75 NB :=
  chkN_sound [] (sk_nil) 2 4217859919 224933644160 75 NB (by decide +kernel) rfl (by decide)
private def h166 : Good 2 307903774087 16423195667520 75 NB :=
  chkN_sound [] (sk_nil) 2 307903774087 16423195667520 75 NB (by decide +kernel) rfl (by decide)
private def h167 : Good 2 4564533337 243171507200 81 NB :=
  chkN_sound [] (sk_nil) 2 4564533337 243171507200 81 NB (by decide +kernel) rfl (by decide)
private def h168 : Good 3 57778903 3039643840 19 NB :=
  chkN_sound [(2, 97126335943, 5237306336320, 43), (2, 163269370720183, 8804039616395200, 43), (2, 2484492829, 133744328960, 45), (2, 106833191647, 5754045789120, 45), (2, 4593827240821, 247427008576000, 45), (2, 197534571355303, 10639364408411840, 45), (2, 2715608441, 145902904320, 49), (2, 127633596727, 6860476146880, 49), (2, 281942615169943, 15154937711362240, 49), (2, 455903336322343, 24445487522568640, 55), (2, 3408955277, 182378630400, 61), (2, 201128361343, 10763378837440, 61), (2, 11866573319237, 635042391052800, 61), (2, 3524513083, 188457918080, 63), (2, 13114713181843, 701440371093760, 63), (2, 4102302113, 218854356480, 73), (2, 291263450023, 15541698953920, 73), (2, 4217859919, 224933644160, 75), (2, 307903774087, 16423195667520, 75), (2, 4564533337, 243171507200, 81)] (sk_cons h148 (sk_cons h149 (sk_cons h150 (sk_cons h151 (sk_cons h152 (sk_cons h153 (sk_cons h154 (sk_cons h155 (sk_cons h156 (sk_cons h157 (sk_cons h158 (sk_cons h159 (sk_cons h160 (sk_cons h161 (sk_cons h162 (sk_cons h163 (sk_cons h164 (sk_cons h165 (sk_cons h166 (sk_cons h167 (sk_nil))))))))))))))))))))) 3 57778903 3039643840 19 NB (by decide +kernel) rfl (by decide)
private def h169 : Good 2 1651147711031 89051267347200 43 NB :=
  chkN_sound [] (sk_nil) 2 1651147711031 89051267347200 43 NB (by decide +kernel) rfl (by decide)
private def h170 : Good 2 42236378093 2274089241600 45 NB :=
  chkN_sound [] (sk_nil) 2 42236378093 2274089241600 45 NB (by decide +kernel) rfl (by decide)
private def h171 : Good 2 78095063093957 4207065096960000 45 NB :=
  chkN_sound [] (sk_nil) 2 78095063093957 4207065096960000 45 NB (by decide +kernel) rfl (by decide)
private def h172 : Good 2 2169771144359 116650441324800 49 NB :=
  chkN_sound [] (sk_nil) 2 2169771144359 116650441324800 49 NB (by decide +kernel) rfl (by decide)
private def h173 : Good 3 982241351 51683846400 19 NB :=
  chkN_sound [(2, 1651147711031, 89051267347200, 43), (2, 42236378093, 2274089241600, 45), (2, 78095063093957, 4207065096960000, 45), (2, 2169771144359, 116650441324800, 49)] (sk_cons h169 (sk_cons h170 (sk_cons h171 (sk_cons h172 (sk_nil))))) 3 982241351 51683846400 19 NB (by decide +kernel) rfl (by decide)
private def h174 : Good 2 28069511087527 1513888604532160 43 NB :=
  chkN_sound [] (sk_nil) 2 28069511087527 1513888604532160 43 NB (by decide +kernel) rfl (by decide)
private def h175 : Good 2 718018427581 38659952756480 45 NB :=
  chkN_sound [] (sk_nil) 2 718018427581 38659952756480 45 NB (by decide +kernel) rfl (by decide)
private def h176 : Good 2 30874792385983 1663256603818560 45 NB :=
  chkN_sound [] (sk_nil) 2 30874792385983 1663256603818560 45 NB (by decide +kernel) rfl (by decide)
private def h177 : Good 2 784810839449 42174493916160 49 NB :=
  chkN_sound [] (sk_nil) 2 784810839449 42174493916160 49 NB (by decide +kernel) rfl (by decide)
private def h178 : Good 2 36886109454103 1983079849349440 49 NB :=
  chkN_sound [] (sk_nil) 2 36886109454103 1983079849349440 49 NB (by decide +kernel) rfl (by decide)
private def h179 : Good 2 985188075053 52718117395200 61 NB :=
  chkN_sound [] (sk_nil) 2 985188075053 52718117395200 61 NB (by decide +kernel) rfl (by decide)
private def h180 : Good 2 1018584280987 54475387975040 63 NB :=
  chkN_sound [] (sk_nil) 2 1018584280987 54475387975040 63 NB (by decide +kernel) rfl (by decide)
private def h181 : Good 3 16698102967 878635289920 19 NB :=
  chkN_sound [(2, 28069511087527, 1513888604532160, 43), (2, 718018427581, 38659952756480, 45), (2, 30874792385983, 1663256603818560, 45), (2, 784810839449, 42174493916160, 49), (2, 36886109454103, 1983079849349440, 49), (2, 985188075053, 52718117395200, 61), (2, 1018584280987, 54475387975040, 63)] (sk_cons h174 (sk_cons h175 (sk_cons h176 (sk_cons h177 (sk_cons h178 (sk_cons h179 (sk_cons h180 (sk_nil)))))))) 3 16698102967 878635289920 19 NB (by decide +kernel) rfl (by decide)
private def h182 : Good 3 4825751757463 253925777007040 19 NB :=
  chkN_sound [] (sk_nil) 3 4825751757463 253925777007040 19 NB (by decide +kernel) rfl (by decide)
private def h183 : Good 2 110159777 5940672000 31 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 110159777 5940672000 31 1163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 110159777 5940672000 1163 NB (by decide +kernel) rfl (by decide)))
private def h184 : Good 2 92644372457 5002045824000 31 NB :=
  (good_split (good_split (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 31 3439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 3439 6847 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 6847 8221 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 8221 9407 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 9407 10631 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 10631 11839 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 11839 13007 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 92644372457 5002045824000 13007 NB (by decide +kernel) rfl (by decide)))
private def h185 : Good 2 2686686801253 145059526918400 31 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 2686686801253 145059526918400 31 3659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2686686801253 145059526918400 3659 NB (by decide +kernel) rfl (by decide)))
private def h186 : Good 2 117757003 6336716800 33 NB :=
  chkN_sound [] (sk_nil) 2 117757003 6336716800 33 NB (by decide +kernel) rfl (by decide)
private def h187 : Good 2 3650467093 196636243200 33 NB :=
  chkN_sound [] (sk_nil) 2 3650467093 196636243200 33 NB (by decide +kernel) rfl (by decide)
private def h188 : Good 2 3508098876373 188973766432000 33 NB :=
  chkN_sound [] (sk_nil) 2 3508098876373 188973766432000 33 NB (by decide +kernel) rfl (by decide)
private def h189 : Good 2 7119212338693 381434905350400 39 NB :=
  chkN_sound [] (sk_nil) 2 7119212338693 381434905350400 39 NB (by decide +kernel) rfl (by decide)
private def h190 : Good 2 6385468453 341192595200 43 NB :=
  chkN_sound [] (sk_nil) 2 6385468453 341192595200 43 NB (by decide +kernel) rfl (by decide)
private def h191 : Good 2 10733972469493 573553069472000 43 NB :=
  chkN_sound [] (sk_nil) 2 10733972469493 573553069472000 43 NB (by decide +kernel) rfl (by decide)
private def h192 : Good 2 163340359 8712985600 45 NB :=
  chkN_sound [] (sk_nil) 2 163340359 8712985600 45 NB (by decide +kernel) rfl (by decide)
private def h193 : Good 2 7023635437 374856403200 45 NB :=
  chkN_sound [] (sk_nil) 2 7023635437 374856403200 45 NB (by decide +kernel) rfl (by decide)
private def h194 : Good 2 302016323791 16119023360000 45 NB :=
  chkN_sound [] (sk_nil) 2 302016323791 16119023360000 45 NB (by decide +kernel) rfl (by decide)
private def h195 : Good 2 12986701923013 693118202502400 45 NB :=
  chkN_sound [] (sk_nil) 2 12986701923013 693118202502400 45 NB (by decide +kernel) rfl (by decide)
private def h196 : Good 2 178534811 9505075200 49 NB :=
  chkN_sound [] (sk_nil) 2 178534811 9505075200 49 NB (by decide +kernel) rfl (by decide)
private def h197 : Good 2 8391136117 446936556800 49 NB :=
  chkN_sound [] (sk_nil) 2 8391136117 446936556800 49 NB (by decide +kernel) rfl (by decide)
private def h198 : Good 2 224118167 11881344000 61 NB :=
  chkN_sound [] (sk_nil) 2 224118167 11881344000 61 NB (by decide +kernel) rfl (by decide)
private def h199 : Good 2 13222971853 701197318400 61 NB :=
  chkN_sound [] (sk_nil) 2 13222971853 701197318400 61 NB (by decide +kernel) rfl (by decide)
private def h200 : Good 2 231715393 12277388800 63 NB :=
  chkN_sound [] (sk_nil) 2 231715393 12277388800 63 NB (by decide +kernel) rfl (by decide)
private def h201 : Good 2 254507071 13465523200 69 NB :=
  chkN_sound [] (sk_nil) 2 254507071 13465523200 69 NB (by decide +kernel) rfl (by decide)
private def h202 : Good 3 3798613 198022400 21 NB :=
  chkN_sound [(2, 110159777, 5940672000, 31), (2, 92644372457, 5002045824000, 31), (2, 2686686801253, 145059526918400, 31), (2, 117757003, 6336716800, 33), (2, 3650467093, 196636243200, 33), (2, 3508098876373, 188973766432000, 33), (2, 7119212338693, 381434905350400, 39), (2, 6385468453, 341192595200, 43), (2, 10733972469493, 573553069472000, 43), (2, 163340359, 8712985600, 45), (2, 7023635437, 374856403200, 45), (2, 302016323791, 16119023360000, 45), (2, 12986701923013, 693118202502400, 45), (2, 178534811, 9505075200, 49), (2, 8391136117, 446936556800, 49), (2, 224118167, 11881344000, 61), (2, 13222971853, 701197318400, 61), (2, 231715393, 12277388800, 63), (2, 254507071, 13465523200, 69)] (sk_cons h183 (sk_cons h184 (sk_cons h185 (sk_cons h186 (sk_cons h187 (sk_cons h188 (sk_cons h189 (sk_cons h190 (sk_cons h191 (sk_cons h192 (sk_cons h193 (sk_cons h194 (sk_cons h195 (sk_cons h196 (sk_cons h197 (sk_cons h198 (sk_cons h199 (sk_cons h200 (sk_cons h201 (sk_nil)))))))))))))))))))) 3 3798613 198022400 21 NB (by decide +kernel) rfl (by decide)
private def h203 : Good 2 2237383057 120714455040 33 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 2237383057 120714455040 33 1567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2237383057 120714455040 1567 2269 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2237383057 120714455040 2269 NB (by decide +kernel) rfl (by decide)))
private def h204 : Good 2 135265034435167 7266334946925120 39 NB :=
  chkN_sound [] (sk_nil) 2 135265034435167 7266334946925120 39 NB (by decide +kernel) rfl (by decide)
private def h205 : Good 2 121323900607 6499718938560 43 NB :=
  chkN_sound [] (sk_nil) 2 121323900607 6499718938560 43 NB (by decide +kernel) rfl (by decide)
private def h206 : Good 2 203945476920367 10926185973441600 43 NB :=
  chkN_sound [] (sk_nil) 2 203945476920367 10926185973441600 43 NB (by decide +kernel) rfl (by decide)
private def h207 : Good 2 3103466821 165982375680 45 NB :=
  chkN_sound [] (sk_nil) 2 3103466821 165982375680 45 NB (by decide +kernel) rfl (by decide)
private def h208 : Good 2 133449073303 7141014480960 45 NB :=
  chkN_sound [] (sk_nil) 2 133449073303 7141014480960 45 NB (by decide +kernel) rfl (by decide)
private def h209 : Good 2 5738310152029 307067395008000 45 NB :=
  chkN_sound [] (sk_nil) 2 5738310152029 307067395008000 45 NB (by decide +kernel) rfl (by decide)
private def h210 : Good 2 3392161409 181071682560 49 NB :=
  chkN_sound [] (sk_nil) 2 3392161409 181071682560 49 NB (by decide +kernel) rfl (by decide)
private def h211 : Good 2 159431586223 8514141407040 49 NB :=
  chkN_sound [] (sk_nil) 2 159431586223 8514141407040 49 NB (by decide +kernel) rfl (by decide)
private def h212 : Good 2 4258245173 226339603200 61 NB :=
  chkN_sound [] (sk_nil) 2 4258245173 226339603200 61 NB (by decide +kernel) rfl (by decide)
private def h213 : Good 2 4402592467 233884256640 63 NB :=
  chkN_sound [] (sk_nil) 2 4402592467 233884256640 63 NB (by decide +kernel) rfl (by decide)
private def h214 : Good 2 4835634349 256518216960 69 NB :=
  chkN_sound [] (sk_nil) 2 4835634349 256518216960 69 NB (by decide +kernel) rfl (by decide)
private def h215 : Good 3 72173647 3772326720 21 NB :=
  chkN_sound [(2, 2237383057, 120714455040, 33), (2, 135265034435167, 7266334946925120, 39), (2, 121323900607, 6499718938560, 43), (2, 203945476920367, 10926185973441600, 43), (2, 3103466821, 165982375680, 45), (2, 133449073303, 7141014480960, 45), (2, 5738310152029, 307067395008000, 45), (2, 3392161409, 181071682560, 49), (2, 159431586223, 8514141407040, 49), (2, 4258245173, 226339603200, 61), (2, 4402592467, 233884256640, 63), (2, 4835634349, 256518216960, 69)] (sk_cons h203 (sk_cons h204 (sk_cons h205 (sk_cons h206 (sk_cons h207 (sk_cons h208 (sk_cons h209 (sk_cons h210 (sk_cons h211 (sk_cons h212 (sk_cons h213 (sk_cons h214 (sk_nil))))))))))))) 3 72173647 3772326720 21 NB (by decide +kernel) rfl (by decide)
private def h216 : Good 2 42510278083 2293891481600 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 42510278083 2293891481600 33 1951 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 42510278083 2293891481600 1951 NB (by decide +kernel) rfl (by decide)))
private def h217 : Good 2 2305154111533 123511719462400 43 NB :=
  chkN_sound [] (sk_nil) 2 2305154111533 123511719462400 43 NB (by decide +kernel) rfl (by decide)
private def h218 : Good 2 58965869599 3154100787200 45 NB :=
  chkN_sound [] (sk_nil) 2 58965869599 3154100787200 45 NB (by decide +kernel) rfl (by decide)
private def h219 : Good 2 2535532392757 135698017958400 45 NB :=
  chkN_sound [] (sk_nil) 2 2535532392757 135698017958400 45 NB (by decide +kernel) rfl (by decide)
private def h220 : Good 2 64451066771 3440837222400 49 NB :=
  chkN_sound [] (sk_nil) 2 64451066771 3440837222400 49 NB (by decide +kernel) rfl (by decide)
private def h221 : Good 2 3029200138237 161791033561600 49 NB :=
  chkN_sound [] (sk_nil) 2 3029200138237 161791033561600 49 NB (by decide +kernel) rfl (by decide)
private def h222 : Good 2 80906658287 4301046528000 61 NB :=
  chkN_sound [] (sk_nil) 2 80906658287 4301046528000 61 NB (by decide +kernel) rfl (by decide)
private def h223 : Good 2 83649256873 4444414745600 63 NB :=
  chkN_sound [] (sk_nil) 2 83649256873 4444414745600 63 NB (by decide +kernel) rfl (by decide)
private def h224 : Good 3 1371299293 71684108800 21 NB :=
  chkN_sound [(2, 42510278083, 2293891481600, 33), (2, 2305154111533, 123511719462400, 43), (2, 58965869599, 3154100787200, 45), (2, 2535532392757, 135698017958400, 45), (2, 64451066771, 3440837222400, 49), (2, 3029200138237, 161791033561600, 49), (2, 80906658287, 4301046528000, 61), (2, 83649256873, 4444414745600, 63)] (sk_cons h216 (sk_cons h217 (sk_cons h218 (sk_cons h219 (sk_cons h220 (sk_cons h221 (sk_cons h222 (sk_cons h223 (sk_nil))))))))) 3 1371299293 71684108800 21 NB (by decide +kernel) rfl (by decide)
private def h225 : Good 2 807695283577 43584254986240 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 807695283577 43584254986240 33 2053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 807695283577 43584254986240 2053 NB (by decide +kernel) rfl (by decide)))
private def h226 : Good 2 1120351522381 59928350606080 45 NB :=
  chkN_sound [] (sk_nil) 2 1120351522381 59928350606080 45 NB (by decide +kernel) rfl (by decide)
private def h227 : Good 2 1224570268649 65376382479360 49 NB :=
  chkN_sound [] (sk_nil) 2 1224570268649 65376382479360 49 NB (by decide +kernel) rfl (by decide)
private def h228 : Good 3 26054686567 1362007968320 21 NB :=
  chkN_sound [(2, 807695283577, 43584254986240, 33), (2, 1120351522381, 59928350606080, 45), (2, 1224570268649, 65376382479360, 49)] (sk_cons h225 (sk_cons h226 (sk_cons h227 (sk_nil)))) 3 26054686567 1362007968320 21 NB (by decide +kernel) rfl (by decide)
private def h229 : Good 3 9405741850687 491685074585920 21 NB :=
  chkN_sound [] (sk_nil) 3 9405741850687 491685074585920 21 NB (by decide +kernel) rfl (by decide)
private def h230 : Good 2 133351309 7128806400 31 NB :=
  chkN_sound [] (sk_nil) 2 133351309 7128806400 31 NB (by decide +kernel) rfl (by decide)
private def h231 : Good 2 112148450869 6002454988800 31 NB :=
  chkN_sound [] (sk_nil) 2 112148450869 6002454988800 31 NB (by decide +kernel) rfl (by decide)
private def h232 : Good 2 3252305075201 174071432302080 31 NB :=
  chkN_sound [] (sk_nil) 2 3252305075201 174071432302080 31 NB (by decide +kernel) rfl (by decide)
private def h233 : Good 2 142547951 7604060160 33 NB :=
  chkN_sound [] (sk_nil) 2 142547951 7604060160 33 NB (by decide +kernel) rfl (by decide)
private def h234 : Good 2 4418986481 235963491840 33 NB :=
  chkN_sound [] (sk_nil) 2 4418986481 235963491840 33 NB (by decide +kernel) rfl (by decide)
private def h235 : Good 2 4246646008241 226768519718400 33 NB :=
  chkN_sound [] (sk_nil) 2 4246646008241 226768519718400 33 NB (by decide +kernel) rfl (by decide)
private def h236 : Good 2 170137877 9029821440 39 NB :=
  chkN_sound [] (sk_nil) 2 170137877 9029821440 39 NB (by decide +kernel) rfl (by decide)
private def h237 : Good 2 232918753613 12370855372800 39 NB :=
  chkN_sound [] (sk_nil) 2 232918753613 12370855372800 39 NB (by decide +kernel) rfl (by decide)
private def h238 : Good 2 7729777601 409431114240 43 NB :=
  chkN_sound [] (sk_nil) 2 7729777601 409431114240 43 NB (by decide +kernel) rfl (by decide)
private def h239 : Good 2 197727803 10455582720 45 NB :=
  chkN_sound [] (sk_nil) 2 197727803 10455582720 45 NB (by decide +kernel) rfl (by decide)
private def h240 : Good 2 8502295529 449827683840 45 NB :=
  chkN_sound [] (sk_nil) 2 8502295529 449827683840 45 NB (by decide +kernel) rfl (by decide)
private def h241 : Good 2 216121087 11406090240 49 NB :=
  chkN_sound [] (sk_nil) 2 216121087 11406090240 49 NB (by decide +kernel) rfl (by decide)
private def h242 : Good 2 10157691089 536323868160 49 NB :=
  chkN_sound [] (sk_nil) 2 10157691089 536323868160 49 NB (by decide +kernel) rfl (by decide)
private def h243 : Good 3 4598321 237626880 25 NB :=
  chkN_sound [(2, 133351309, 7128806400, 31), (2, 112148450869, 6002454988800, 31), (2, 3252305075201, 174071432302080, 31), (2, 142547951, 7604060160, 33), (2, 4418986481, 235963491840, 33), (2, 4246646008241, 226768519718400, 33), (2, 170137877, 9029821440, 39), (2, 232918753613, 12370855372800, 39), (2, 7729777601, 409431114240, 43), (2, 197727803, 10455582720, 45), (2, 8502295529, 449827683840, 45), (2, 216121087, 11406090240, 49), (2, 10157691089, 536323868160, 49)] (sk_cons h230 (sk_cons h231 (sk_cons h232 (sk_cons h233 (sk_cons h234 (sk_cons h235 (sk_cons h236 (sk_cons h237 (sk_cons h238 (sk_cons h239 (sk_cons h240 (sk_cons h241 (sk_cons h242 (sk_nil)))))))))))))) 3 4598321 237626880 25 NB (by decide +kernel) rfl (by decide)
private def h244 : Good 2 70542842461 3778267392000 31 NB :=
  chkN_sound [] (sk_nil) 2 70542842461 3778267392000 31 NB (by decide +kernel) rfl (by decide)
private def h245 : Good 2 75407866079 4030151884800 33 NB :=
  chkN_sound [] (sk_nil) 2 75407866079 4030151884800 33 NB (by decide +kernel) rfl (by decide)
private def h246 : Good 2 2337643848449 125060650675200 33 NB :=
  chkN_sound [] (sk_nil) 2 2337643848449 125060650675200 33 NB (by decide +kernel) rfl (by decide)
private def h247 : Good 2 90002936933 4785805363200 39 NB :=
  chkN_sound [] (sk_nil) 2 90002936933 4785805363200 39 NB (by decide +kernel) rfl (by decide)
private def h248 : Good 2 104598007787 5541458841600 45 NB :=
  chkN_sound [] (sk_nil) 2 104598007787 5541458841600 45 NB (by decide +kernel) rfl (by decide)
private def h249 : Good 3 2432511809 125942246400 25 NB :=
  chkN_sound [(2, 70542842461, 3778267392000, 31), (2, 75407866079, 4030151884800, 33), (2, 2337643848449, 125060650675200, 33), (2, 90002936933, 4785805363200, 39), (2, 104598007787, 5541458841600, 45)] (sk_cons h244 (sk_cons h245 (sk_cons h246 (sk_cons h247 (sk_cons h248 (sk_nil)))))) 3 2432511809 125942246400 25 NB (by decide +kernel) rfl (by decide)
private def h250 : Good 2 1622485376603 86900447049600 31 NB :=
  chkN_sound [] (sk_nil) 2 1622485376603 86900447049600 31 NB (by decide +kernel) rfl (by decide)
private def h251 : Good 2 1734380919817 92693810186240 33 NB :=
  chkN_sound [] (sk_nil) 2 1734380919817 92693810186240 33 NB (by decide +kernel) rfl (by decide)
private def h252 : Good 3 55947771607 2896681568320 25 NB :=
  chkN_sound [(2, 1622485376603, 86900447049600, 31), (2, 1734380919817, 92693810186240, 33)] (sk_cons h250 (sk_cons h251 (sk_nil))) 3 55947771607 2896681568320 25 NB (by decide +kernel) rfl (by decide)
private def h253 : Good 3 29596371180103 1532344787268160 25 NB :=
  chkN_sound [] (sk_nil) 3 29596371180103 1532344787268160 25 NB (by decide +kernel) rfl (by decide)
private def h254 : Good 2 179734373 9505075200 33 NB :=
  chkN_sound [] (sk_nil) 2 179734373 9505075200 33 NB (by decide +kernel) rfl (by decide)
private def h255 : Good 2 5571765563 294954364800 33 NB :=
  chkN_sound [] (sk_nil) 2 5571765563 294954364800 33 NB (by decide +kernel) rfl (by decide)
private def h256 : Good 2 214521671 11287276800 39 NB :=
  chkN_sound [] (sk_nil) 2 214521671 11287276800 39 NB (by decide +kernel) rfl (by decide)
private def h257 : Good 3 5797883 297033600 31 NB :=
  chkN_sound [(2, 179734373, 9505075200, 33), (2, 5571765563, 294954364800, 33), (2, 214521671, 11287276800, 39)] (sk_cons h254 (sk_cons h255 (sk_cons h256 (sk_nil)))) 3 5797883 297033600 31 NB (by decide +kernel) rfl (by decide)
private def h258 : Good 3 4876019603 250102291200 31 NB :=
  chkN_sound [] (sk_nil) 3 4876019603 250102291200 31 NB (by decide +kernel) rfl (by decide)
private def h259 : Good 3 141404568487 7252976345920 31 NB :=
  chkN_sound [] (sk_nil) 3 141404568487 7252976345920 31 NB (by decide +kernel) rfl (by decide)
private def h260 : Good 3 6197737 316835840 33 NB :=
  chkN_sound [] (sk_nil) 3 6197737 316835840 33 NB (by decide +kernel) rfl (by decide)
private def h261 : Good 3 192129847 9831812160 33 NB :=
  chkN_sound [] (sk_nil) 3 192129847 9831812160 33 NB (by decide +kernel) rfl (by decide)
private def g_4_199927_9901120_17 : Good 4 199927 9901120 17 NB :=
  chkN_sound [(3, 3398759, 178220160, 19), (3, 57778903, 3039643840, 19), (3, 982241351, 51683846400, 19), (3, 16698102967, 878635289920, 19), (3, 4825751757463, 253925777007040, 19), (3, 3798613, 198022400, 21), (3, 72173647, 3772326720, 21), (3, 1371299293, 71684108800, 21), (3, 26054686567, 1362007968320, 21), (3, 9405741850687, 491685074585920, 21), (3, 4598321, 237626880, 25), (3, 2432511809, 125942246400, 25), (3, 55947771607, 2896681568320, 25), (3, 29596371180103, 1532344787268160, 25), (3, 5797883, 297033600, 31), (3, 4876019603, 250102291200, 31), (3, 141404568487, 7252976345920, 31), (3, 6197737, 316835840, 33), (3, 192129847, 9831812160, 33)] (sk_cons h147 (sk_cons h168 (sk_cons h173 (sk_cons h181 (sk_cons h182 (sk_cons h202 (sk_cons h215 (sk_cons h224 (sk_cons h228 (sk_cons h229 (sk_cons h243 (sk_cons h249 (sk_cons h252 (sk_cons h253 (sk_cons h257 (sk_cons h258 (sk_cons h259 (sk_cons h260 (sk_cons h261 (sk_nil)))))))))))))))))))) 4 199927 9901120 17 NB (by decide +kernel) rfl (by decide)
private def h262 : Good 2 21252440027 1144532931840 39 NB :=
  chkN_sound [] (sk_nil) 2 21252440027 1144532931840 39 NB (by decide +kernel) rfl (by decide)
private def h263 : Good 2 29094590396963 1568010116620800 39 NB :=
  chkN_sound [] (sk_nil) 2 29094590396963 1568010116620800 39 NB (by decide +kernel) rfl (by decide)
private def h264 : Good 2 965550045551 51895532672640 43 NB :=
  chkN_sound [] (sk_nil) 2 965550045551 51895532672640 43 NB (by decide +kernel) rfl (by decide)
private def h265 : Good 2 24698781653 1325248657920 45 NB :=
  chkN_sound [] (sk_nil) 2 24698781653 1325248657920 45 NB (by decide +kernel) rfl (by decide)
private def h266 : Good 3 574390271 30119287680 19 NB :=
  chkN_sound [(2, 21252440027, 1144532931840, 39), (2, 29094590396963, 1568010116620800, 39), (2, 965550045551, 51895532672640, 43), (2, 24698781653, 1325248657920, 45)] (sk_cons h262 (sk_cons h263 (sk_cons h264 (sk_cons h265 (sk_nil))))) 3 574390271 30119287680 19 NB (by decide +kernel) rfl (by decide)
private def h267 : Good 2 16414350774367 885107140583360 43 NB :=
  chkN_sound [] (sk_nil) 2 16414350774367 885107140583360 43 NB (by decide +kernel) rfl (by decide)
private def h268 : Good 2 419879288101 22602852110080 45 NB :=
  chkN_sound [] (sk_nil) 2 419879288101 22602852110080 45 NB (by decide +kernel) rfl (by decide)
private def h269 : Good 2 18054809388343 972436341917760 45 NB :=
  chkN_sound [] (sk_nil) 2 18054809388343 972436341917760 45 NB (by decide +kernel) rfl (by decide)
private def h270 : Good 2 458937826529 24657656847360 49 NB :=
  chkN_sound [] (sk_nil) 2 458937826529 24657656847360 49 NB (by decide +kernel) rfl (by decide)
private def h271 : Good 2 21570077846863 1159423573010240 49 NB :=
  chkN_sound [] (sk_nil) 2 21570077846863 1159423573010240 49 NB (by decide +kernel) rfl (by decide)
private def h272 : Good 2 576113441813 30822071059200 61 NB :=
  chkN_sound [] (sk_nil) 2 576113441813 30822071059200 61 NB (by decide +kernel) rfl (by decide)
private def h273 : Good 2 595642711027 31849473427840 63 NB :=
  chkN_sound [] (sk_nil) 2 595642711027 31849473427840 63 NB (by decide +kernel) rfl (by decide)
private def h274 : Good 3 9764634607 513701184320 19 NB :=
  chkN_sound [(2, 16414350774367, 885107140583360, 43), (2, 419879288101, 22602852110080, 45), (2, 18054809388343, 972436341917760, 45), (2, 458937826529, 24657656847360, 49), (2, 21570077846863, 1159423573010240, 49), (2, 576113441813, 30822071059200, 61), (2, 595642711027, 31849473427840, 63)] (sk_cons h267 (sk_cons h268 (sk_cons h269 (sk_cons h270 (sk_cons h271 (sk_cons h272 (sk_cons h273 (sk_nil)))))))) 3 9764634607 513701184320 19 NB (by decide +kernel) rfl (by decide)
private def h275 : Good 3 165998788319 8734593427200 19 NB :=
  chkN_sound [] (sk_nil) 3 165998788319 8734593427200 19 NB (by decide +kernel) rfl (by decide)
private def h276 : Good 3 2821979401423 148489761556160 19 NB :=
  chkN_sound [] (sk_nil) 3 2821979401423 148489761556160 19 NB (by decide +kernel) rfl (by decide)
private def h277 : Good 2 18617002313 1003976256000 31 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 18617002313 1003976256000 31 1343 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 18617002313 1003976256000 1343 NB (by decide +kernel) rfl (by decide)))
private def h278 : Good 2 15656898945233 845348007552000 31 NB :=
  chkN_sound [] (sk_nil) 2 15656898945233 845348007552000 31 NB (by decide +kernel) rfl (by decide)
private def h279 : Good 2 19900933507 1070908006400 33 NB :=
  chkN_sound [] (sk_nil) 2 19900933507 1070908006400 33 NB (by decide +kernel) rfl (by decide)
private def h280 : Good 2 616928938717 33231614073600 33 NB :=
  chkN_sound [] (sk_nil) 2 616928938717 33231614073600 33 NB (by decide +kernel) rfl (by decide)
private def h281 : Good 2 1079144168557 57661702969600 43 NB :=
  chkN_sound [] (sk_nil) 2 1079144168557 57661702969600 43 NB (by decide +kernel) rfl (by decide)
private def h282 : Good 2 27604520671 1472498508800 45 NB :=
  chkN_sound [] (sk_nil) 2 27604520671 1472498508800 45 NB (by decide +kernel) rfl (by decide)
private def h283 : Good 2 1186994388853 63350901753600 45 NB :=
  chkN_sound [] (sk_nil) 2 1186994388853 63350901753600 45 NB (by decide +kernel) rfl (by decide)
private def h284 : Good 2 30172383059 1606362009600 49 NB :=
  chkN_sound [] (sk_nil) 2 30172383059 1606362009600 49 NB (by decide +kernel) rfl (by decide)
private def h285 : Good 2 1418102003773 75532480326400 49 NB :=
  chkN_sound [] (sk_nil) 2 1418102003773 75532480326400 49 NB (by decide +kernel) rfl (by decide)
private def h286 : Good 2 37875970223 2007952512000 61 NB :=
  chkN_sound [] (sk_nil) 2 37875970223 2007952512000 61 NB (by decide +kernel) rfl (by decide)
private def h287 : Good 2 39159901417 2074884262400 63 NB :=
  chkN_sound [] (sk_nil) 2 39159901417 2074884262400 63 NB (by decide +kernel) rfl (by decide)
private def h288 : Good 3 641965597 33465875200 21 NB :=
  chkN_sound [(2, 18617002313, 1003976256000, 31), (2, 15656898945233, 845348007552000, 31), (2, 19900933507, 1070908006400, 33), (2, 616928938717, 33231614073600, 33), (2, 1079144168557, 57661702969600, 43), (2, 27604520671, 1472498508800, 45), (2, 1186994388853, 63350901753600, 45), (2, 30172383059, 1606362009600, 49), (2, 1418102003773, 75532480326400, 49), (2, 37875970223, 2007952512000, 61), (2, 39159901417, 2074884262400, 63)] (sk_cons h277 (sk_cons h278 (sk_cons h279 (sk_cons h280 (sk_cons h281 (sk_cons h282 (sk_cons h283 (sk_cons h284 (sk_cons h285 (sk_cons h286 (sk_cons h287 (sk_nil)))))))))))) 3 641965597 33465875200 21 NB (by decide +kernel) rfl (by decide)
private def h289 : Good 2 378117736633 20400797521920 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 378117736633 20400797521920 33 1919 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 378117736633 20400797521920 1919 NB (by decide +kernel) rfl (by decide)))
private def h290 : Good 2 20503739202583 1098455441570880 43 NB :=
  chkN_sound [] (sk_nil) 2 20503739202583 1098455441570880 43 NB (by decide +kernel) rfl (by decide)
private def h291 : Good 2 524485892749 28051096592640 45 NB :=
  chkN_sound [] (sk_nil) 2 524485892749 28051096592640 45 NB (by decide +kernel) rfl (by decide)
private def h292 : Good 3 12197346343 637524922560 21 NB :=
  chkN_sound [(2, 378117736633, 20400797521920, 33), (2, 20503739202583, 1098455441570880, 43), (2, 524485892749, 28051096592640, 45)] (sk_cons h289 (sk_cons h290 (sk_cons h291 (sk_nil)))) 3 12197346343 637524922560 21 NB (by decide +kernel) rfl (by decide)
private def h293 : Good 2 7184236996027 387668698316800 33 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 7184236996027 387668698316800 33 2217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 7184236996027 387668698316800 2217 NB (by decide +kernel) rfl (by decide)))
private def h294 : Good 2 9965231962231 533044460185600 45 NB :=
  chkN_sound [] (sk_nil) 2 9965231962231 533044460185600 45 NB (by decide +kernel) rfl (by decide)
private def h295 : Good 3 231749580517 12114646822400 21 NB :=
  chkN_sound [(2, 7184236996027, 387668698316800, 33), (2, 9965231962231, 533044460185600, 45)] (sk_cons h293 (sk_cons h294 (sk_nil))) 3 231749580517 12114646822400 21 NB (by decide +kernel) rfl (by decide)
private def h296 : Good 3 4403242029823 230179962919360 21 NB :=
  chkN_sound [] (sk_nil) 3 4403242029823 230179962919360 21 NB (by decide +kernel) rfl (by decide)
private def h297 : Good 2 22536371221 1204771507200 31 NB :=
  chkN_sound [] (sk_nil) 2 22536371221 1204771507200 31 NB (by decide +kernel) rfl (by decide)
private def h298 : Good 2 549639557708969 29418150821859840 31 NB :=
  chkN_sound [] (sk_nil) 2 549639557708969 29418150821859840 31 NB (by decide +kernel) rfl (by decide)
private def h299 : Good 2 24090603719 1285089607680 33 NB :=
  chkN_sound [] (sk_nil) 2 24090603719 1285089607680 33 NB (by decide +kernel) rfl (by decide)
private def h300 : Good 2 746808715289 39877936888320 33 NB :=
  chkN_sound [] (sk_nil) 2 746808715289 39877936888320 33 NB (by decide +kernel) rfl (by decide)
private def h301 : Good 2 28753301213 1526043909120 39 NB :=
  chkN_sound [] (sk_nil) 2 28753301213 1526043909120 39 NB (by decide +kernel) rfl (by decide)
private def h302 : Good 2 1306332414569 69194043563520 43 NB :=
  chkN_sound [] (sk_nil) 2 1306332414569 69194043563520 43 NB (by decide +kernel) rfl (by decide)
private def h303 : Good 2 33415998707 1766998210560 45 NB :=
  chkN_sound [] (sk_nil) 2 33415998707 1766998210560 45 NB (by decide +kernel) rfl (by decide)
private def h304 : Good 3 777116249 40159050240 25 NB :=
  chkN_sound [(2, 22536371221, 1204771507200, 31), (2, 549639557708969, 29418150821859840, 31), (2, 24090603719, 1285089607680, 33), (2, 746808715289, 39877936888320, 33), (2, 28753301213, 1526043909120, 39), (2, 1306332414569, 69194043563520, 43), (2, 33415998707, 1766998210560, 45)] (sk_cons h297 (sk_cons h298 (sk_cons h299 (sk_cons h300 (sk_cons h301 (sk_cons h302 (sk_cons h303 (sk_nil)))))))) 3 777116249 40159050240 25 NB (by decide +kernel) rfl (by decide)
private def h305 : Good 3 411094495721 21284296627200 25 NB :=
  chkN_sound [] (sk_nil) 3 411094495721 21284296627200 25 NB (by decide +kernel) rfl (by decide)
private def h306 : Good 3 9455173401583 489540495719360 25 NB :=
  chkN_sound [] (sk_nil) 3 9455173401583 489540495719360 25 NB (by decide +kernel) rfl (by decide)
private def h307 : Good 3 979842227 50198812800 31 NB :=
  chkN_sound [] (sk_nil) 3 979842227 50198812800 31 NB (by decide +kernel) rfl (by decide)
private def h308 : Good 3 824047312907 42267400377600 31 NB :=
  chkN_sound [] (sk_nil) 3 824047312907 42267400377600 31 NB (by decide +kernel) rfl (by decide)
private def h309 : Good 3 1047417553 53545400320 33 NB :=
  chkN_sound [] (sk_nil) 3 1047417553 53545400320 33 NB (by decide +kernel) rfl (by decide)
private def g_4_33787663_1673293760_17 : Good 4 33787663 1673293760 17 NB :=
  chkN_sound [(3, 574390271, 30119287680, 19), (3, 9764634607, 513701184320, 19), (3, 165998788319, 8734593427200, 19), (3, 2821979401423, 148489761556160, 19), (3, 641965597, 33465875200, 21), (3, 12197346343, 637524922560, 21), (3, 231749580517, 12114646822400, 21), (3, 4403242029823, 230179962919360, 21), (3, 777116249, 40159050240, 25), (3, 411094495721, 21284296627200, 25), (3, 9455173401583, 489540495719360, 25), (3, 979842227, 50198812800, 31), (3, 824047312907, 42267400377600, 31), (3, 1047417553, 53545400320, 33)] (sk_cons h266 (sk_cons h274 (sk_cons h275 (sk_cons h276 (sk_cons h288 (sk_cons h292 (sk_cons h295 (sk_cons h296 (sk_cons h304 (sk_cons h305 (sk_cons h306 (sk_cons h307 (sk_cons h308 (sk_cons h309 (sk_nil))))))))))))))) 4 33787663 1673293760 17 NB (by decide +kernel) rfl (by decide)
private def h310 : Good 3 108492185893 5655732998400 21 NB :=
  chkN_sound [] (sk_nil) 3 108492185893 5655732998400 21 NB (by decide +kernel) rfl (by decide)
private def g_4_5710115047_282786649920_17 : Good 4 5710115047 282786649920 17 NB :=
  chkN_sound [(3, 108492185893, 5655732998400, 21)] (sk_cons h310 (sk_nil)) 4 5710115047 282786649920 17 NB (by decide +kernel) rfl (by decide)
private def g_4_965009442943_47790943840960_17 : Good 4 965009442943 47790943840960 17 NB :=
  chkN_sound [] (sk_nil) 4 965009442943 47790943840960 17 NB (by decide +kernel) rfl (by decide)
private def g_4_163086595857367_8076669509126720_17 : Good 4 163086595857367 8076669509126720 17 NB :=
  chkN_sound [] (sk_nil) 4 163086595857367 8076669509126720 17 NB (by decide +kernel) rfl (by decide)

/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 38 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 19 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 19 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 19 ≤ x := by
        have h0 : p * 19 = 19 * p := Nat.mul_comm p 19
        have : p * 19 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 19 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 38) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 38 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 22 * q + 19 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (3 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 2) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith


/- ### The base block 3^3 * 7 * 13 -/

private def baseL : List ℕ := [819, 351, 273, 189, 117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2457 % d) 0 && Nat.blt d 2457) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 19 && Nat.ble 2004 iv.2)

private def baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2457 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2457 % d = 0 ∧ d < 2457) {N : ℕ}
    (hN : 2457 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2457 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2457 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 19)
    (hD : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 13}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig27 : ∑ d ∈ Nat.divisors 27, d = 40 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 27 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig27]
  rfl

private lemma base_sum : ∑ d ∈ (2457 : ℕ).properDivisors, d = 2023 := by
  have h1 := propsum (N := 189 * 13 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig189] at h1
  have h2 : sigmaPE 13 1 = 14 := rfl
  rw [h2] at h1
  have e : 189 * 13 ^ 1 = 2457 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (2457 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma base_low {N : ℕ} (h : 2457 ∣ N) (hN : N ≠ 0) :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 320 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub189 (by decide), by decide⟩

private lemma cov_base : Cov 2457 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma cov13 : ∀ k, Cov (189 * 13 ^ (k + 1))
  | 0 => by
    rw [show 189 * 13 ^ (0 + 1) = 2457 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 189 * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 320 (cov13 k) res13 ?_ ?_
    · intro t h1 h2
      exact base_low ⟨13 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have := propsum_mono (d := 2457) (N := 189 * 13 ^ (k + 1)) ⟨13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig189]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 13 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 27 * (7 * 13 ^ (k + 1)) = 189 * 13 ^ (k + 1) by ring]
  exact cov13 k

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (27 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 27 * x * x ≤ 27 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (27 * (u * q ^ e)) < s * sigmaPE q e ∧ 27 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (27 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 27 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (27 * (u * T)) < s * W ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (27 * (u * (q ^ e * T))) = 2 * (27 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma inv49 {u s q e : ℕ} (h : 49 * u ≤ s) : 49 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 49 * (u * q ^ e) = (49 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 49 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 27 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : u ≤ q := by omega
      have h1 : 27 * u * u ≤ 27 * (u * T) := by
        calc 27 * u * u ≤ 27 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 27 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (inv49 hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (27 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (27 * u) * (t - 1) ^ ys.length * T
          = 2 * (27 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 27 * u * t ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ htT
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 19) / 22 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (27 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 49 * u ≤ s)
    (hnext : ∀ u' s', 49 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 49 * (u * q ^ e) ≤ s * sigmaPE q e := inv49 hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  49 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 49 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 49 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (inv49 hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩

private lemma lg_split {k u s lo h hi : ℕ} (h1 : LGh k u s lo h) (h2 : LGh k u s h hi) (hh : h ≠ 0) :
    LGh k u s lo hi := by
  intro hinv ys hlen hhd hc
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact False.elim hc
  · by_cases hq : q < h
    · refine h1 hinv _ hlen ?_ hc
      intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact Or.inr hq
    · exact h2 hinv _ hlen hhd (csol_with hc (by omega))

private lemma lg_eq {u s u' s' : ℕ} (hu : u = u') (hs : s = s') (h : LGh 4 u' s' 17 0) :
    LGh 4 u s 17 0 := hu ▸ hs ▸ h

private lemma inv_root (b : ℕ) (hb : 1 ≤ b) : 49 * (7 * 13 ^ b) ≤ 320 * sigmaPE 13 b := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  have h1 := sigmaPE_ge_pow 13 j
  have h2 : sigmaPE 13 (j + 1) = sigmaPE 13 j + 13 ^ (j + 1) := rfl
  rw [h2, pow_succ]
  generalize 13 ^ j = X at *
  generalize sigmaPE 13 j = Y at *
  omega

private def lc1 : LGh 2 1301027 70237440 31 0 :=
  lchk_sound [] (lsk_nil) 2 1301027 70237440 31 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc2 : LGh 3 1547 80640 19 0 :=
  lchk_sound [(2, 1301027, 70237440, 31)] (lsk_cons lc1 (lsk_nil)) 3 1547 80640 19 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc3 : LGh 2 815269 44011520 33 6195 :=
  lchk_sound [] (lsk_nil) 2 815269 44011520 33 6195 (by decide +kernel) (by norm_num) (by norm_num)
private def lc4 : LGh 2 815269 44011520 6195 0 :=
  lchk_sound [] (lsk_nil) 2 815269 44011520 6195 0 (by decide +kernel) (by norm_num) (by norm_num)
private def ln5 : LGh 2 815269 44011520 33 0 := (lg_split lc3 lc4 (by norm_num))
private def lc6 : LGh 3 1729 89600 21 0 :=
  lchk_sound [] (lsk_nil) 3 1729 89600 21 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc7 : LGh 3 32851 1706880 21 0 :=
  lchk_sound [] (lsk_nil) 3 32851 1706880 21 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc8 : LGh 4 91 4480 17 23 :=
  lchk_sound [(3, 1547, 80640, 19), (2, 815269, 44011520, 33), (3, 1729, 89600, 21), (3, 32851, 1706880, 21)] (lsk_cons lc2 (lsk_cons ln5 (lsk_cons lc6 (lsk_cons lc7 (lsk_nil))))) 4 91 4480 17 23 (by decide +kernel) (by norm_num) (by norm_num)
private def lc9 : LGh 4 91 4480 23 0 :=
  lchk_sound [] (lsk_nil) 4 91 4480 23 0 (by decide +kernel) (by norm_num) (by norm_num)
private def ln10 : LGh 4 91 4480 17 0 := (lg_split lc8 lc9 (by norm_num))
private def lc11 : LGh 3 20111 1054080 19 0 :=
  lchk_sound [] (lsk_nil) 3 20111 1054080 19 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc12 : LGh 3 341887 17977920 19 0 :=
  lchk_sound [] (lsk_nil) 3 341887 17977920 19 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc13 : LGh 3 22477 1171200 21 0 :=
  lchk_sound [] (lsk_nil) 3 22477 1171200 21 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc14 : LGh 4 1183 58560 17 0 :=
  lchk_sound [(3, 20111, 1054080, 19), (3, 341887, 17977920, 19), (3, 22477, 1171200, 21)] (lsk_cons lc11 (lsk_cons lc12 (lsk_cons lc13 (lsk_nil)))) 4 1183 58560 17 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc15 : LGh 3 261443 13708800 19 0 :=
  lchk_sound [] (lsk_nil) 3 261443 13708800 19 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc16 : LGh 3 292201 15232000 21 0 :=
  lchk_sound [] (lsk_nil) 3 292201 15232000 21 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc17 : LGh 4 15379 761600 17 0 :=
  lchk_sound [(3, 261443, 13708800, 19), (3, 292201, 15232000, 21)] (lsk_cons lc15 (lsk_cons lc16 (lsk_nil))) 4 15379 761600 17 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc18 : LGh 4 199927 9901120 17 0 :=
  lchk_sound [] (lsk_nil) 4 199927 9901120 17 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc19 : LGh 4 2599051 128714880 17 0 :=
  lchk_sound [] (lsk_nil) 4 2599051 128714880 17 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc20 : LGh 4 33787663 1673293760 17 0 :=
  lchk_sound [] (lsk_nil) 4 33787663 1673293760 17 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc21 : LGh 4 439239619 21752819200 17 0 :=
  lchk_sound [] (lsk_nil) 4 439239619 21752819200 17 0 (by decide +kernel) (by norm_num) (by norm_num)
private def lc22 : LGh 4 5710115047 282786649920 17 0 :=
  lchk_sound [] (lsk_nil) 4 5710115047 282786649920 17 0 (by decide +kernel) (by norm_num) (by norm_num)

private lemma lift_root {b : ℕ} (hb : 1 ≤ b) : LG 4 (7 * 13 ^ b) (320 * sigmaPE 13 b) 17 := by
  have hinv := inv_root b hb
  by_cases hb8 : b ≤ 8
  · have key : LGh 4 (7 * 13 ^ b) (320 * sigmaPE 13 b) 17 0 := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
      · exact lg_eq (by norm_num) (by decide +kernel) ln10
      · exact lg_eq (by norm_num) (by decide +kernel) lc14
      · exact lg_eq (by norm_num) (by decide +kernel) lc17
      · exact lg_eq (by norm_num) (by decide +kernel) lc18
      · exact lg_eq (by norm_num) (by decide +kernel) lc19
      · exact lg_eq (by norm_num) (by decide +kernel) lc20
      · exact lg_eq (by norm_num) (by decide +kernel) lc21
      · exact lg_eq (by norm_num) (by decide +kernel) lc22
    intro ys hlen hc
    exact key hinv ys hlen (fun _ _ => Or.inl rfl) hc
  · intro ys hlen hc
    apply deep ys _ _ _ hinv _ hc
    cases hc' : okL (7 * 13 ^ b)
    · rfl
    · have := okL_mono (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega : 9 ≤ b))) hc'
      revert this
      decide

/- ### Assembly of the cases -/

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 27 * u)
    (hs : ∑ d ∈ (27 * u).divisors, d = s) :
    ∑ d ∈ (27 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 27 * (u * q ^ e) = 27 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 27 * u) : ¬ q ∣ 27 * (u * p ^ k) := by
  rw [show 27 * (u * p ^ k) = 27 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma nd_zero {q b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 27 * (7 * 13 ^ b) := by
  rw [show 27 * (7 * 13 ^ b) = 3 ^ 3 * 7 ^ 1 * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sig_zero (b : ℕ) :
    ∑ d ∈ (27 * (7 * 13 ^ b)).divisors, d = 320 * sigmaPE 13 b := by
  rw [show 27 * (7 * 13 ^ b) = 189 * 13 ^ b by ring, sig_mul_pow (by norm_num) (by norm_num), sig189]

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h2457 : 2457 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 27 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 27 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 27 * u0 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 27 * u0 ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 27 * (u0 * q1 ^ e1) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 27 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 27 * u0) (by omega)
  have hP1 := propsum (N := 27 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 27 * u := fun u => ⟨9 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs

private lemma core {b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (hb : 1 ≤ b)
    (hroot : Good 4 (7 * 13 ^ b) (320 * sigmaPE 13 b) 17 NB)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (7 * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (7 * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (7 * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 * 13 ^ b :=
    Nat.mul_le_mul_left 7 (le_trans (by norm_num : 13 ≤ 13 ^ 1) (Nat.pow_le_pow_right (by norm_num) hb))
  have h2457 : 2457 ∣ 27 * (7 * 13 ^ b) := by
    have := Nat.mul_dvd_mul_left 189 (Nat.pow_dvd_pow 13 hb)
    rw [show 27 * (7 * 13 ^ b) = 189 * 13 ^ b by ring]
    simpa using this
  have hcop : Nat.Coprime (7 * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left b (by norm_num))
  exact core_gen hu0 (sig_zero b) (covM0 hb) h2457 (fun q hq h => nd_zero hq h) hcop hroot
    (lift_root hb) hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma good_eq {u s u' s' : ℕ} (hu : u = u') (hs : s = s') (h : Good 4 u' s' 17 NB) :
    Good 4 u s 17 NB := hu ▸ hs ▸ h

private lemma root_good {b : ℕ} (hb : 1 ≤ b) :
    Good 4 (7 * 13 ^ b) (320 * sigmaPE 13 b) 17 NB := by
  by_cases hbig : NB ≤ 27 * (7 * 13 ^ b) * 17 ^ 4
  · exact good_of_big hbig
  have hb' : b ≤ 12 := by
    by_contra h
    apply hbig
    have h1 : 13 ^ 13 ≤ 13 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : NB ≤ 27 * (7 * 13 ^ 13) * 17 ^ 4 := by decide +kernel
    exact le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)))
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
  · exact good_of_okB (by decide +kernel)
  · exact good_eq (by norm_num) (by decide +kernel) g_4_1183_58560_17
  · exact good_of_okB (by decide +kernel)
  · exact good_eq (by norm_num) (by decide +kernel) g_4_199927_9901120_17
  · exact good_of_okB (by decide +kernel)
  · exact good_eq (by norm_num) (by decide +kernel) g_4_33787663_1673293760_17
  · exact good_of_okB (by decide +kernel)
  · exact good_eq (by norm_num) (by decide +kernel) g_4_5710115047_282786649920_17
  · exact good_of_okB (by decide +kernel)
  · exact good_eq (by norm_num) (by decide +kernel) g_4_965009442943_47790943840960_17
  · exact good_of_okB (by decide +kernel)
  · exact good_eq (by norm_num) (by decide +kernel) g_4_163086595857367_8076669509126720_17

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

private lemma box : Closes [(3,3,true),(7,1,true),(13,2,true)] 19 4 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, ha_eq⟩
  rcases h13 with ⟨_, rfl, hb_lo, hb_eq⟩
  have he3 : e3 = 3 := (he3_eq rfl).symm
  have ha : a = 1 := (ha_eq rfl).symm
  subst he3 ha
  have hb : b = 2 := (hb_eq rfl).symm
  have hb1 : 1 ≤ b := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (7 * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core hb1 (root_good hb1) hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end S105

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun _ => S105.box
