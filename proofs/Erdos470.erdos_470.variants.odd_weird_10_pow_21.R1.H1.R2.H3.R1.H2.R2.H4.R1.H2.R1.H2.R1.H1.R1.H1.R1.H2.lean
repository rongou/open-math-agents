import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace S99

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
  | u, s, _, [] => s = 2 * (729 * u) + D ∧ 729 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (729 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (729 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (729 * (u * T)) + D ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (729 * (u * q ^ e * T)) + D := hW
        _ = 2 * (729 * (u * (q ^ e * T))) + D := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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
    2 * (729 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 729 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (729 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (729 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (729 * u) * (q - 1) ^ ys.length)
          = 2 * (729 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 729 * u * q ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 729 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (729 * (u * T)) := ⟨54 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (729 * (u * T)) :=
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
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (729 * u))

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
  let m := 729 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (729 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (729 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (729 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (729 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (729 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 729 * u * q ^ e < NB := by
      calc 729 * u * q ^ e = 729 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s)) = true then
        (s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (729 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 729 * (u * q ^ j * T) := by
          have hp : 0 < 729 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 729 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 729 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 729 * u * q ^ j * q ^ k' ≤ 729 * (u * q ^ e * T) := by
        calc 729 * u * q ^ j * q ^ k' ≤ 729 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 729 * (u * q ^ e * T) := by ring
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

private lemma good_of_big {k u s lo hi : ℕ} (h : NB ≤ 729 * u * lo ^ k) : Good k u s lo hi := by
  intro _ _ D _ ys hlen _ hsol
  obtain ⟨W, T, -, hsz, hpow, -, -, -⟩ := sol_total D ys _ _ _ hsol
  rw [hlen] at hpow
  have : 729 * u * lo ^ k ≤ 729 * (u * T) := by
    calc 729 * u * lo ^ k ≤ 729 * u * T := Nat.mul_le_mul_left _ hpow
      _ = 729 * (u * T) := by ring
  omega

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro hu hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hu hsol
  rw [okB_of h1 h2 hdef] at h
  cases h

private def h0 : Good 2 183071702359 266840979485040 81 NB :=
  chkN_sound [] (sk_nil) 2 183071702359 266840979485040 81 NB (by decide +kernel) rfl (by decide)
private def h1 : Good 3 2317363321 3335512243563 25 NB :=
  chkN_sound [(2, 183071702359, 266840979485040, 81)] (sk_cons h0 (sk_nil)) 3 2317363321 3335512243563 25 NB (by decide +kernel) rfl (by decide)
private def h2 : Good 3 5856993961 8351760741903 31 NB :=
  chkN_sound [] (sk_nil) 3 5856993961 8351760741903 31 NB (by decide +kernel) rfl (by decide)
private def h3 : Good 2 431531191 628610112288 43 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 431531191 628610112288 43 1927 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 431531191 628610112288 1927 NB (by decide +kernel) rfl (by decide)))
private def h4 : Good 2 725403932071 1056708921811680 43 NB :=
  chkN_sound [] (sk_nil) 2 725403932071 1056708921811680 43 NB (by decide +kernel) rfl (by decide)
private def h5 : Good 2 11038573 16052724864 45 NB :=
  chkN_sound [] (sk_nil) 2 11038573 16052724864 45 NB (by decide +kernel) rfl (by decide)
private def h6 : Good 2 20410321477 29697540998400 45 NB :=
  chkN_sound [] (sk_nil) 2 20410321477 29697540998400 45 NB (by decide +kernel) rfl (by decide)
private def h7 : Good 2 877643823511 1276994627765856 45 NB :=
  chkN_sound [] (sk_nil) 2 877643823511 1276994627765856 45 NB (by decide +kernel) rfl (by decide)
private def h8 : Good 2 567074599 823431818592 49 NB :=
  chkN_sound [] (sk_nil) 2 567074599 823431818592 49 NB (by decide +kernel) rfl (by decide)
private def h9 : Good 2 893610991 1291879516896 61 NB :=
  chkN_sound [] (sk_nil) 2 893610991 1291879516896 61 NB (by decide +kernel) rfl (by decide)
private def h10 : Good 2 17199637 24808756608 69 NB :=
  chkN_sound [] (sk_nil) 2 17199637 24808756608 69 NB (by decide +kernel) rfl (by decide)
private def h11 : Good 2 18739903 26997764544 75 NB :=
  chkN_sound [] (sk_nil) 2 18739903 26997764544 75 NB (by decide +kernel) rfl (by decide)
private def h12 : Good 2 20280169 29186772480 81 NB :=
  chkN_sound [] (sk_nil) 2 20280169 29186772480 81 NB (by decide +kernel) rfl (by decide)
private def h13 : Good 3 256711 364834656 33 NB :=
  chkN_sound [(2, 431531191, 628610112288, 43), (2, 725403932071, 1056708921811680, 43), (2, 11038573, 16052724864, 45), (2, 20410321477, 29697540998400, 45), (2, 877643823511, 1276994627765856, 45), (2, 567074599, 823431818592, 49), (2, 893610991, 1291879516896, 61), (2, 17199637, 24808756608, 69), (2, 18739903, 26997764544, 75), (2, 20280169, 29186772480, 81)] (sk_cons h3 (sk_cons h4 (sk_cons h5 (sk_cons h6 (sk_cons h7 (sk_cons h8 (sk_cons h9 (sk_cons h10 (sk_cons h11 (sk_cons h12 (sk_nil))))))))))) 3 256711 364834656 33 NB (by decide +kernel) rfl (by decide)
private def h14 : Good 2 328850128243 478724862541860 45 NB :=
  chkN_sound [] (sk_nil) 2 328850128243 478724862541860 45 NB (by decide +kernel) rfl (by decide)
private def h15 : Good 3 7647677401 10880110512315 33 NB :=
  chkN_sound [(2, 328850128243, 478724862541860, 45)] (sk_cons h14 (sk_nil)) 3 7647677401 10880110512315 33 NB (by decide +kernel) rfl (by decide)
private def h16 : Good 2 515053357 746474508342 43 NB :=
  chkN_sound [] (sk_nil) 2 515053357 746474508342 43 NB (by decide +kernel) rfl (by decide)
private def h17 : Good 2 865804693117 1254841844651370 43 NB :=
  chkN_sound [] (sk_nil) 2 865804693117 1254841844651370 43 NB (by decide +kernel) rfl (by decide)
private def h18 : Good 2 13175071 19062610776 45 NB :=
  chkN_sound [] (sk_nil) 2 13175071 19062610776 45 NB (by decide +kernel) rfl (by decide)
private def h19 : Good 3 306397 433241154 39 NB :=
  chkN_sound [(2, 515053357, 746474508342, 43), (2, 865804693117, 1254841844651370, 43), (2, 13175071, 19062610776, 45)] (sk_cons h16 (sk_cons h17 (sk_cons h18 (sk_nil)))) 3 306397 433241154 39 NB (by decide +kernel) rfl (by decide)
private def h20 : Good 3 419457493 593540380980 39 NB :=
  chkN_sound [] (sk_nil) 3 419457493 593540380980 39 NB (by decide +kernel) rfl (by decide)
private def h21 : Good 3 15519927241 21961005497343 39 NB :=
  chkN_sound [] (sk_nil) 3 15519927241 21961005497343 39 NB (by decide +kernel) rfl (by decide)
private def h22 : Good 3 13920361 19644066009 43 NB :=
  chkN_sound [] (sk_nil) 3 13920361 19644066009 43 NB (by decide +kernel) rfl (by decide)
private def h23 : Good 3 23400126841 33022153806615 43 NB :=
  chkN_sound [] (sk_nil) 3 23400126841 33022153806615 43 NB (by decide +kernel) rfl (by decide)
private def h24 : Good 3 356083 501647652 45 NB :=
  chkN_sound [] (sk_nil) 3 356083 501647652 45 NB (by decide +kernel) rfl (by decide)
private def g_4_8281_11401083_17 : Good 4 8281 11401083 17 NB :=
  chkN_sound [(3, 2317363321, 3335512243563, 25), (3, 5856993961, 8351760741903, 31), (3, 256711, 364834656, 33), (3, 7647677401, 10880110512315, 33), (3, 306397, 433241154, 39), (3, 419457493, 593540380980, 39), (3, 15519927241, 21961005497343, 39), (3, 13920361, 19644066009, 43), (3, 23400126841, 33022153806615, 43), (3, 356083, 501647652, 45)] (sk_cons h1 (sk_cons h2 (sk_cons h13 (sk_cons h15 (sk_cons h19 (sk_cons h20 (sk_cons h21 (sk_cons h22 (sk_cons h23 (sk_cons h24 (sk_nil))))))))))) 4 8281 11401083 17 NB (by decide +kernel) rfl (by decide)
private def h25 : Good 2 162260953127 236546429933592 73 NB :=
  chkN_sound [] (sk_nil) 2 162260953127 236546429933592 73 NB (by decide +kernel) rfl (by decide)
private def h26 : Good 2 2349742031 3423515708016 75 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 2349742031 3423515708016 75 2371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2349742031 3423515708016 2371 NB (by decide +kernel) rfl (by decide)))
private def h27 : Good 2 2542871513 3701098062720 81 NB :=
  chkN_sound [] (sk_nil) 2 2542871513 3701098062720 81 NB (by decide +kernel) rfl (by decide)
private def h28 : Good 2 221744833583 322596959891832 85 NB :=
  chkN_sound [] (sk_nil) 2 221744833583 322596959891832 85 NB (by decide +kernel) rfl (by decide)
private def h29 : Good 2 254963104487 370618707255624 91 NB :=
  chkN_sound [] (sk_nil) 2 254963104487 370618707255624 91 NB (by decide +kernel) rfl (by decide)
private def h30 : Good 2 3508518923 5089009836240 111 NB :=
  chkN_sound [] (sk_nil) 2 3508518923 5089009836240 111 NB (by decide +kernel) rfl (by decide)
private def h31 : Good 3 32188247 46263725784 25 NB :=
  chkN_sound [(2, 162260953127, 236546429933592, 73), (2, 2349742031, 3423515708016, 75), (2, 2542871513, 3701098062720, 81), (2, 221744833583, 322596959891832, 85), (2, 254963104487, 370618707255624, 91), (2, 3508518923, 5089009836240, 111)] (sk_cons h25 (sk_cons h26 (sk_cons h27 (sk_cons h28 (sk_cons h29 (sk_cons h30 (sk_nil))))))) 3 32188247 46263725784 25 NB (by decide +kernel) rfl (by decide)
private def h32 : Good 3 17027582663 24519774665520 25 NB :=
  chkN_sound [] (sk_nil) 3 17027582663 24519774665520 25 NB (by decide +kernel) rfl (by decide)
private def h33 : Good 2 89652664829 130521536368110 49 NB :=
  chkN_sound [] (sk_nil) 2 89652664829 130521536368110 49 NB (by decide +kernel) rfl (by decide)
private def h34 : Good 2 141277015061 204774816251430 61 NB :=
  chkN_sound [] (sk_nil) 2 141277015061 204774816251430 61 NB (by decide +kernel) rfl (by decide)
private def h35 : Good 2 2475696041 3585438748260 63 NB :=
  chkN_sound [] (sk_nil) 2 2475696041 3585438748260 63 NB (by decide +kernel) rfl (by decide)
private def h36 : Good 2 2719207127 3932416691640 69 NB :=
  chkN_sound [] (sk_nil) 2 2719207127 3932416691640 69 NB (by decide +kernel) rfl (by decide)
private def h37 : Good 3 40585181 57829657230 31 NB :=
  chkN_sound [(2, 89652664829, 130521536368110, 49), (2, 141277015061, 204774816251430, 61), (2, 2475696041, 3585438748260, 63), (2, 2719207127, 3932416691640, 69)] (sk_cons h33 (sk_cons h34 (sk_cons h35 (sk_cons h36 (sk_nil))))) 3 40585181 57829657230 31 NB (by decide +kernel) rfl (by decide)
private def h38 : Good 3 34132137221 48692571387660 31 NB :=
  chkN_sound [] (sk_nil) 3 34132137221 48692571387660 31 NB (by decide +kernel) rfl (by decide)
private def h39 : Good 3 989831979409 1412086497897381 31 NB :=
  chkN_sound [] (sk_nil) 3 989831979409 1412086497897381 31 NB (by decide +kernel) rfl (by decide)
private def h40 : Good 2 72928771279 106283199367776 43 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 72928771279 106283199367776 43 2809 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 72928771279 106283199367776 2809 4281 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 72928771279 106283199367776 4281 NB (by decide +kernel) rfl (by decide)))
private def h41 : Good 2 1865518837 2714138579328 45 NB :=
  chkN_sound [] (sk_nil) 2 1865518837 2714138579328 45 NB (by decide +kernel) rfl (by decide)
private def h42 : Good 2 80217309991 116769643878816 45 NB :=
  chkN_sound [] (sk_nil) 2 80217309991 116769643878816 45 NB (by decide +kernel) rfl (by decide)
private def h43 : Good 2 3449344329613 5021156371756800 45 NB :=
  chkN_sound [] (sk_nil) 2 3449344329613 5021156371756800 45 NB (by decide +kernel) rfl (by decide)
private def h44 : Good 2 2039055473 2960878450176 49 NB :=
  chkN_sound [] (sk_nil) 2 2039055473 2960878450176 49 NB (by decide +kernel) rfl (by decide)
private def h45 : Good 2 95835607231 139222972125984 49 NB :=
  chkN_sound [] (sk_nil) 2 95835607231 139222972125984 49 NB (by decide +kernel) rfl (by decide)
private def h46 : Good 2 2559665381 3701098062720 61 NB :=
  chkN_sound [] (sk_nil) 2 2559665381 3701098062720 61 NB (by decide +kernel) rfl (by decide)
private def h47 : Good 2 151020257479 218426470668192 61 NB :=
  chkN_sound [] (sk_nil) 2 151020257479 218426470668192 61 NB (by decide +kernel) rfl (by decide)
private def h48 : Good 2 2906738653 4194577804416 69 NB :=
  chkN_sound [] (sk_nil) 2 2906738653 4194577804416 69 NB (by decide +kernel) rfl (by decide)
private def h49 : Good 2 3167043607 4564687610688 75 NB :=
  chkN_sound [] (sk_nil) 2 3167043607 4564687610688 75 NB (by decide +kernel) rfl (by decide)
private def h50 : Good 2 3427348561 4934797416960 81 NB :=
  chkN_sound [] (sk_nil) 2 3427348561 4934797416960 81 NB (by decide +kernel) rfl (by decide)
private def h51 : Good 3 43384159 61684967712 33 NB :=
  chkN_sound [(2, 72928771279, 106283199367776, 43), (2, 1865518837, 2714138579328, 45), (2, 80217309991, 116769643878816, 45), (2, 3449344329613, 5021156371756800, 45), (2, 2039055473, 2960878450176, 49), (2, 95835607231, 139222972125984, 49), (2, 2559665381, 3701098062720, 61), (2, 151020257479, 218426470668192, 61), (2, 2906738653, 4194577804416, 69), (2, 3167043607, 4564687610688, 75), (2, 3427348561, 4934797416960, 81)] (sk_cons h40 (sk_cons h41 (sk_cons h42 (sk_cons h43 (sk_cons h44 (sk_cons h45 (sk_cons h46 (sk_cons h47 (sk_cons h48 (sk_cons h49 (sk_cons h50 (sk_nil)))))))))))) 3 43384159 61684967712 33 NB (by decide +kernel) rfl (by decide)
private def h52 : Good 2 57831083947 84223112789772 45 NB :=
  chkN_sound [] (sk_nil) 2 57831083947 84223112789772 45 NB (by decide +kernel) rfl (by decide)
private def h53 : Good 3 1344908929 1914161654313 33 NB :=
  chkN_sound [(2, 57831083947, 84223112789772, 45)] (sk_cons h52 (sk_nil)) 3 1344908929 1914161654313 33 NB (by decide +kernel) rfl (by decide)
private def h54 : Good 2 87044017333 126211299249234 43 NB :=
  chkN_sound [] (sk_nil) 2 87044017333 126211299249234 43 NB (by decide +kernel) rfl (by decide)
private def h55 : Good 2 2226586999 3223039562952 45 NB :=
  chkN_sound [] (sk_nil) 2 2226586999 3223039562952 45 NB (by decide +kernel) rfl (by decide)
private def h56 : Good 2 95743240957 138663952106094 45 NB :=
  chkN_sound [] (sk_nil) 2 95743240957 138663952106094 45 NB (by decide +kernel) rfl (by decide)
private def h57 : Good 2 3158646673 4541555747796 63 NB :=
  chkN_sound [] (sk_nil) 2 3158646673 4541555747796 63 NB (by decide +kernel) rfl (by decide)
private def h58 : Good 3 51781093 73250899158 39 NB :=
  chkN_sound [(2, 87044017333, 126211299249234, 43), (2, 2226586999, 3223039562952, 45), (2, 95743240957, 138663952106094, 45), (2, 3158646673, 4541555747796, 63)] (sk_cons h54 (sk_cons h55 (sk_cons h56 (sk_cons h57 (sk_nil))))) 3 51781093 73250899158 39 NB (by decide +kernel) rfl (by decide)
private def h59 : Good 3 70888316317 100353731846460 39 NB :=
  chkN_sound [] (sk_nil) 3 70888316317 100353731846460 39 NB (by decide +kernel) rfl (by decide)
private def h60 : Good 3 2352541009 3321349980243 43 NB :=
  chkN_sound [] (sk_nil) 3 2352541009 3321349980243 43 NB (by decide +kernel) rfl (by decide)
private def h61 : Good 3 60178027 84816830604 45 NB :=
  chkN_sound [] (sk_nil) 3 60178027 84816830604 45 NB (by decide +kernel) rfl (by decide)
private def h62 : Good 3 2587655161 3649051371213 45 NB :=
  chkN_sound [] (sk_nil) 3 2587655161 3649051371213 45 NB (by decide +kernel) rfl (by decide)
private def h63 : Good 3 111269171923 156911136617400 45 NB :=
  chkN_sound [] (sk_nil) 3 111269171923 156911136617400 45 NB (by decide +kernel) rfl (by decide)
private def h64 : Good 3 65775983 92527451568 49 NB :=
  chkN_sound [] (sk_nil) 3 65775983 92527451568 49 NB (by decide +kernel) rfl (by decide)
private def h65 : Good 3 3091471201 4350717878937 49 NB :=
  chkN_sound [] (sk_nil) 3 3091471201 4350717878937 49 NB (by decide +kernel) rfl (by decide)
private def g_4_1399489_1927655241_17 : Good 4 1399489 1927655241 17 NB :=
  chkN_sound [(3, 32188247, 46263725784, 25), (3, 17027582663, 24519774665520, 25), (3, 40585181, 57829657230, 31), (3, 34132137221, 48692571387660, 31), (3, 989831979409, 1412086497897381, 31), (3, 43384159, 61684967712, 33), (3, 1344908929, 1914161654313, 33), (3, 51781093, 73250899158, 39), (3, 70888316317, 100353731846460, 39), (3, 2352541009, 3321349980243, 43), (3, 60178027, 84816830604, 45), (3, 2587655161, 3649051371213, 45), (3, 111269171923, 156911136617400, 45), (3, 65775983, 92527451568, 49), (3, 3091471201, 4350717878937, 49)] (sk_cons h31 (sk_cons h32 (sk_cons h37 (sk_cons h38 (sk_cons h39 (sk_cons h51 (sk_cons h53 (sk_cons h58 (sk_cons h59 (sk_cons h60 (sk_cons h61 (sk_cons h62 (sk_cons h63 (sk_cons h64 (sk_cons h65 (sk_nil)))))))))))))))) 4 1399489 1927655241 17 NB (by decide +kernel) rfl (by decide)
private def h66 : Good 2 397106403239 578575703706768 75 NB :=
  chkN_sound [] (sk_nil) 2 397106403239 578575703706768 75 NB (by decide +kernel) rfl (by decide)
private def h67 : Good 2 429745285697 625487247250560 81 NB :=
  chkN_sound [] (sk_nil) 2 429745285697 625487247250560 81 NB (by decide +kernel) rfl (by decide)
private def h68 : Good 3 5439813743 7818590590632 25 NB :=
  chkN_sound [(2, 397106403239, 578575703706768, 75), (2, 429745285697, 625487247250560, 81)] (sk_cons h66 (sk_cons h67 (sk_nil))) 3 5439813743 7818590590632 25 NB (by decide +kernel) rfl (by decide)
private def h69 : Good 3 6858895589 9773238238290 31 NB :=
  chkN_sound [] (sk_nil) 3 6858895589 9773238238290 31 NB (by decide +kernel) rfl (by decide)
private def h70 : Good 2 315272683453 458690647983744 45 NB :=
  chkN_sound [] (sk_nil) 2 315272683453 458690647983744 45 NB (by decide +kernel) rfl (by decide)
private def h71 : Good 2 344600374937 500389797800448 49 NB :=
  chkN_sound [] (sk_nil) 2 344600374937 500389797800448 49 NB (by decide +kernel) rfl (by decide)
private def h72 : Good 2 491238832357 708885546883968 69 NB :=
  chkN_sound [] (sk_nil) 2 491238832357 708885546883968 69 NB (by decide +kernel) rfl (by decide)
private def h73 : Good 3 7331922871 10424787454176 33 NB :=
  chkN_sound [(2, 315272683453, 458690647983744, 45), (2, 344600374937, 500389797800448, 49), (2, 491238832357, 708885546883968, 69)] (sk_cons h70 (sk_cons h71 (sk_cons h72 (sk_nil)))) 3 7331922871 10424787454176 33 NB (by decide +kernel) rfl (by decide)
private def h74 : Good 3 8751004717 12379435101834 39 NB :=
  chkN_sound [] (sk_nil) 3 8751004717 12379435101834 39 NB (by decide +kernel) rfl (by decide)
private def h75 : Good 3 397579430521 561309649485789 43 NB :=
  chkN_sound [] (sk_nil) 3 397579430521 561309649485789 43 NB (by decide +kernel) rfl (by decide)
private def h76 : Good 3 10170086563 14334082749492 45 NB :=
  chkN_sound [] (sk_nil) 3 10170086563 14334082749492 45 NB (by decide +kernel) rfl (by decide)
private def g_4_236513641_325774607943_17 : Good 4 236513641 325774607943 17 NB :=
  chkN_sound [(3, 5439813743, 7818590590632, 25), (3, 6858895589, 9773238238290, 31), (3, 7331922871, 10424787454176, 33), (3, 8751004717, 12379435101834, 39), (3, 397579430521, 561309649485789, 43), (3, 10170086563, 14334082749492, 45)] (sk_cons h68 (sk_cons h69 (sk_cons h73 (sk_cons h74 (sk_cons h75 (sk_cons h76 (sk_nil))))))) 4 236513641 325774607943 17 NB (by decide +kernel) rfl (by decide)
private def g_4_6755066100601_9304448725736403_17 : Good 4 6755066100601 9304448725736403 17 NB :=
  chkN_sound [] (sk_nil) 4 6755066100601 9304448725736403 17 NB (by decide +kernel) rfl (by decide)
private def h77 : Good 2 318296797 464044080000 291 NB :=
  (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 318296797 464044080000 291 3541 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 3541 7253 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 7253 10973 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 10973 14419 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 14419 15773 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 15773 17057 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 17057 18319 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 18319 19589 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 19589 20849 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 20849 22133 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 22133 23395 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 23395 24691 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 24691 25957 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 25957 27227 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 318296797 464044080000 27227 NB (by decide +kernel) rfl (by decide)))
private def h78 : Good 2 94551770677 137841893736000 295 NB :=
  chkN_sound [] (sk_nil) 2 94551770677 137841893736000 295 NB (by decide +kernel) rfl (by decide)
private def h79 : Good 2 103803303877 151305572664000 309 NB :=
  chkN_sound [] (sk_nil) 2 103803303877 151305572664000 309 NB (by decide +kernel) rfl (by decide)
private def h80 : Good 2 344729749 502447728000 315 NB :=
  (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 344729749 502447728000 315 3173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 344729749 502447728000 3173 4351 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 344729749 502447728000 4351 5569 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 344729749 502447728000 5569 NB (by decide +kernel) rfl (by decide)))
private def h81 : Good 2 107900411437 157267739016000 315 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 107900411437 157267739016000 315 3563 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 107900411437 157267739016000 3563 NB (by decide +kernel) rfl (by decide)))
private def h82 : Good 2 349135241 508848336000 319 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 349135241 508848336000 319 3079 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 349135241 508848336000 3079 4747 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 349135241 508848336000 4747 NB (by decide +kernel) rfl (by decide)))
private def h83 : Good 2 114905143717 167460707256000 325 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 114905143717 167460707256000 325 3019 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 114905143717 167460707256000 3019 NB (by decide +kernel) rfl (by decide)))
private def h84 : Good 2 364554463 531250464000 333 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 364554463 531250464000 333 2501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 364554463 531250464000 2501 3713 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 364554463 531250464000 3713 NB (by decide +kernel) rfl (by decide)))
private def h85 : Good 2 125081830237 182268513864000 339 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 125081830237 182268513864000 339 3007 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 125081830237 182268513864000 3007 NB (by decide +kernel) rfl (by decide)))
private def h86 : Good 2 382176431 556852896000 349 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 382176431 556852896000 349 2489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 382176431 556852896000 2489 NB (by decide +kernel) rfl (by decide)))
private def h87 : Good 2 388784669 566453808000 355 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 388784669 566453808000 355 2389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 388784669 566453808000 2389 NB (by decide +kernel) rfl (by decide)))
private def h88 : Good 2 397595653 579255024000 363 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 397595653 579255024000 363 1991 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 397595653 579255024000 1991 NB (by decide +kernel) rfl (by decide)))
private def h89 : Good 2 404203891 588855936000 369 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 404203891 588855936000 369 1901 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 404203891 588855936000 1901 NB (by decide +kernel) rfl (by decide)))
private def h90 : Good 2 410812129 598456848000 375 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 410812129 598456848000 375 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 410812129 598456848000 1873 NB (by decide +kernel) rfl (by decide)))
private def h91 : Good 2 158202319093 230455491192000 381 NB :=
  chkN_sound [] (sk_nil) 2 158202319093 230455491192000 381 NB (by decide +kernel) rfl (by decide)
private def h92 : Good 2 421825859 614458368000 385 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 421825859 614458368000 385 2145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 421825859 614458368000 2145 NB (by decide +kernel) rfl (by decide)))
private def h93 : Good 2 161559303997 235339155096000 385 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 161559303997 235339155096000 385 2105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 161559303997 235339155096000 2105 NB (by decide +kernel) rfl (by decide)))
private def h94 : Good 2 437245081 636860496000 399 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 437245081 636860496000 399 1669 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 437245081 636860496000 1669 NB (by decide +kernel) rfl (by decide)))
private def h95 : Good 2 173586297157 252835217064000 399 NB :=
  chkN_sound [] (sk_nil) 2 173586297157 252835217064000 399 NB (by decide +kernel) rfl (by decide)
private def h96 : Good 2 441650573 643261104000 403 NB :=
  chkN_sound [] (sk_nil) 2 441650573 643261104000 403 NB (by decide +kernel) rfl (by decide)
private def h97 : Good 2 450461557 656062320000 411 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 450461557 656062320000 411 1633 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 450461557 656062320000 1633 NB (by decide +kernel) rfl (by decide)))
private def h98 : Good 2 184238776813 268331089032000 411 NB :=
  chkN_sound [] (sk_nil) 2 184238776813 268331089032000 411 NB (by decide +kernel) rfl (by decide)
private def h99 : Good 2 463678033 675264144000 423 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 463678033 675264144000 423 1577 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 463678033 675264144000 1577 NB (by decide +kernel) rfl (by decide)))
private def h100 : Good 2 195208451893 284287804776000 423 NB :=
  chkN_sound [] (sk_nil) 2 195208451893 284287804776000 423 NB (by decide +kernel) rfl (by decide)
private def h101 : Good 2 206495322397 300705364296000 435 NB :=
  chkN_sound [] (sk_nil) 2 206495322397 300705364296000 435 NB (by decide +kernel) rfl (by decide)
private def h102 : Good 2 481300001 700866576000 439 NB :=
  chkN_sound [] (sk_nil) 2 481300001 700866576000 439 NB (by decide +kernel) rfl (by decide)
private def h103 : Good 2 210328100437 306280293864000 439 NB :=
  chkN_sound [] (sk_nil) 2 210328100437 306280293864000 439 NB (by decide +kernel) rfl (by decide)
private def h104 : Good 2 483502747 704066880000 441 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 483502747 704066880000 441 1531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 483502747 704066880000 1531 NB (by decide +kernel) rfl (by decide)))
private def h105 : Good 2 212257705933 309086960472000 441 NB :=
  chkN_sound [] (sk_nil) 2 212257705933 309086960472000 441 NB (by decide +kernel) rfl (by decide)
private def h106 : Good 2 487908239 710467488000 445 NB :=
  chkN_sound [] (sk_nil) 2 487908239 710467488000 445 NB (by decide +kernel) rfl (by decide)
private def h107 : Good 2 222037898173 323312311752000 451 NB :=
  chkN_sound [] (sk_nil) 2 222037898173 323312311752000 451 NB (by decide +kernel) rfl (by decide)
private def h108 : Good 2 503327461 732869616000 459 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 503327461 732869616000 459 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 503327461 732869616000 1489 NB (by decide +kernel) rfl (by decide)))
private def h109 : Good 2 234064891333 340805173416000 463 NB :=
  chkN_sound [] (sk_nil) 2 234064891333 340805173416000 463 NB (by decide +kernel) rfl (by decide)
private def h110 : Good 2 509935699 742470528000 465 NB :=
  chkN_sound [] (sk_nil) 2 509935699 742470528000 465 NB (by decide +kernel) rfl (by decide)
private def h111 : Good 2 527557667 768072960000 481 NB :=
  chkN_sound [] (sk_nil) 2 527557667 768072960000 481 NB (by decide +kernel) rfl (by decide)
private def h112 : Good 2 252700122493 367908547992000 481 NB :=
  chkN_sound [] (sk_nil) 2 252700122493 367908547992000 481 NB (by decide +kernel) rfl (by decide)
private def h113 : Good 2 536368651 780874176000 489 NB :=
  chkN_sound [] (sk_nil) 2 536368651 780874176000 489 NB (by decide +kernel) rfl (by decide)
private def h114 : Good 2 540774143 787274784000 493 NB :=
  chkN_sound [] (sk_nil) 2 540774143 787274784000 493 NB (by decide +kernel) rfl (by decide)
private def h115 : Good 2 265520104213 386553519096000 493 NB :=
  chkN_sound [] (sk_nil) 2 265520104213 386553519096000 493 NB (by decide +kernel) rfl (by decide)
private def h116 : Good 2 267687606277 389705818536000 495 NB :=
  chkN_sound [] (sk_nil) 2 267687606277 389705818536000 495 NB (by decide +kernel) rfl (by decide)
private def h117 : Good 2 549585127 800076000000 501 NB :=
  chkN_sound [] (sk_nil) 2 549585127 800076000000 501 NB (by decide +kernel) rfl (by decide)
private def h118 : Good 2 560598857 816077520000 511 NB :=
  chkN_sound [] (sk_nil) 2 560598857 816077520000 511 NB (by decide +kernel) rfl (by decide)
private def h119 : Good 2 285344818213 415385057832000 511 NB :=
  chkN_sound [] (sk_nil) 2 285344818213 415385057832000 511 NB (by decide +kernel) rfl (by decide)
private def h120 : Good 2 298957788493 435182138376000 523 NB :=
  chkN_sound [] (sk_nil) 2 298957788493 435182138376000 523 NB (by decide +kernel) rfl (by decide)
private def h121 : Good 2 576018079 838479648000 525 NB :=
  chkN_sound [] (sk_nil) 2 576018079 838479648000 525 NB (by decide +kernel) rfl (by decide)
private def h122 : Good 2 580423571 844880256000 529 NB :=
  chkN_sound [] (sk_nil) 2 580423571 844880256000 529 NB (by decide +kernel) rfl (by decide)
private def h123 : Good 2 582626317 848080560000 531 NB :=
  chkN_sound [] (sk_nil) 2 582626317 848080560000 531 NB (by decide +kernel) rfl (by decide)
private def h124 : Good 2 595842793 867282384000 543 NB :=
  chkN_sound [] (sk_nil) 2 595842793 867282384000 543 NB (by decide +kernel) rfl (by decide)
private def h125 : Good 2 602451031 876883296000 549 NB :=
  chkN_sound [] (sk_nil) 2 602451031 876883296000 549 NB (by decide +kernel) rfl (by decide)
private def h126 : Good 2 329540713957 479656763064000 549 NB :=
  chkN_sound [] (sk_nil) 2 329540713957 479656763064000 549 NB (by decide +kernel) rfl (by decide)
private def h127 : Good 2 606856523 883283904000 553 NB :=
  chkN_sound [] (sk_nil) 2 606856523 883283904000 553 NB (by decide +kernel) rfl (by decide)
private def h128 : Good 2 334377944173 486691031256000 553 NB :=
  chkN_sound [] (sk_nil) 2 334377944173 486691031256000 553 NB (by decide +kernel) rfl (by decide)
private def h129 : Good 2 620072999 902485728000 565 NB :=
  chkN_sound [] (sk_nil) 2 620072999 902485728000 565 NB (by decide +kernel) rfl (by decide)
private def h130 : Good 2 349101098437 508101065016000 565 NB :=
  chkN_sound [] (sk_nil) 2 349101098437 508101065016000 565 NB (by decide +kernel) rfl (by decide)
private def h131 : Good 2 635492221 924887856000 579 NB :=
  chkN_sound [] (sk_nil) 2 635492221 924887856000 579 NB (by decide +kernel) rfl (by decide)
private def h132 : Good 2 379498993237 552303663864000 589 NB :=
  chkN_sound [] (sk_nil) 2 379498993237 552303663864000 589 NB (by decide +kernel) rfl (by decide)
private def h133 : Good 2 648708697 944089680000 591 NB :=
  chkN_sound [] (sk_nil) 2 648708697 944089680000 591 NB (by decide +kernel) rfl (by decide)
private def h134 : Good 2 382089422533 556070421672000 591 NB :=
  chkN_sound [] (sk_nil) 2 382089422533 556070421672000 591 NB (by decide +kernel) rfl (by decide)
private def h135 : Good 2 387296714077 563642340936000 595 NB :=
  chkN_sound [] (sk_nil) 2 387296714077 563642340936000 595 NB (by decide +kernel) rfl (by decide)
private def h136 : Good 2 659722427 960091200000 601 NB :=
  chkN_sound [] (sk_nil) 2 659722427 960091200000 601 NB (by decide +kernel) rfl (by decide)
private def h137 : Good 2 675141649 982493328000 615 NB :=
  chkN_sound [] (sk_nil) 2 675141649 982493328000 615 NB (by decide +kernel) rfl (by decide)
private def h138 : Good 2 679547141 988893936000 619 NB :=
  chkN_sound [] (sk_nil) 2 679547141 988893936000 619 NB (by decide +kernel) rfl (by decide)
private def h139 : Good 2 419280585997 610149158664000 619 NB :=
  chkN_sound [] (sk_nil) 2 419280585997 610149158664000 619 NB (by decide +kernel) rfl (by decide)
private def h140 : Good 2 681749887 992094240000 621 NB :=
  chkN_sound [] (sk_nil) 2 681749887 992094240000 621 NB (by decide +kernel) rfl (by decide)
private def h141 : Good 2 435748315093 634093833192000 631 NB :=
  chkN_sound [] (sk_nil) 2 435748315093 634093833192000 631 NB (by decide +kernel) rfl (by decide)
private def h142 : Good 2 694966363 1011296064000 633 NB :=
  chkN_sound [] (sk_nil) 2 694966363 1011296064000 633 NB (by decide +kernel) rfl (by decide)
private def h143 : Good 2 438523775053 638129416536000 633 NB :=
  chkN_sound [] (sk_nil) 2 438523775053 638129416536000 633 NB (by decide +kernel) rfl (by decide)
private def h144 : Good 2 705980093 1027297584000 643 NB :=
  chkN_sound [] (sk_nil) 2 705980093 1027297584000 643 NB (by decide +kernel) rfl (by decide)
private def h145 : Good 2 455361565477 662611742136000 645 NB :=
  chkN_sound [] (sk_nil) 2 455361565477 662611742136000 645 NB (by decide +kernel) rfl (by decide)
private def h146 : Good 2 461044650157 670874927064000 649 NB :=
  chkN_sound [] (sk_nil) 2 461044650157 670874927064000 649 NB (by decide +kernel) rfl (by decide)
private def h147 : Good 2 719196569 1046499408000 655 NB :=
  chkN_sound [] (sk_nil) 2 719196569 1046499408000 655 NB (by decide +kernel) rfl (by decide)
private def h148 : Good 2 725804807 1056100320000 661 NB :=
  chkN_sound [] (sk_nil) 2 725804807 1056100320000 661 NB (by decide +kernel) rfl (by decide)
private def h149 : Good 2 728007553 1059300624000 663 NB :=
  chkN_sound [] (sk_nil) 2 728007553 1059300624000 663 NB (by decide +kernel) rfl (by decide)
private def h150 : Good 2 481212992533 700199312616000 663 NB :=
  chkN_sound [] (sk_nil) 2 481212992533 700199312616000 663 NB (by decide +kernel) rfl (by decide)
private def h151 : Good 2 734615791 1068901536000 669 NB :=
  chkN_sound [] (sk_nil) 2 734615791 1068901536000 669 NB (by decide +kernel) rfl (by decide)
private def h152 : Good 2 741224029 1078502448000 675 NB :=
  chkN_sound [] (sk_nil) 2 741224029 1078502448000 675 NB (by decide +kernel) rfl (by decide)
private def h153 : Good 2 498843771517 725833747656000 675 NB :=
  chkN_sound [] (sk_nil) 2 498843771517 725833747656000 675 NB (by decide +kernel) rfl (by decide)
private def h154 : Good 2 745629521 1084903056000 679 NB :=
  chkN_sound [] (sk_nil) 2 745629521 1084903056000 679 NB (by decide +kernel) rfl (by decide)
private def h155 : Good 2 504791185717 734480969064000 679 NB :=
  chkN_sound [] (sk_nil) 2 504791185717 734480969064000 679 NB (by decide +kernel) rfl (by decide)
private def h156 : Good 2 761048743 1107305184000 693 NB :=
  chkN_sound [] (sk_nil) 2 761048743 1107305184000 693 NB (by decide +kernel) rfl (by decide)
private def h157 : Good 2 767656981 1116906096000 699 NB :=
  chkN_sound [] (sk_nil) 2 767656981 1116906096000 699 NB (by decide +kernel) rfl (by decide)
private def h158 : Good 2 541215793573 787439599656000 703 NB :=
  chkN_sound [] (sk_nil) 2 541215793573 787439599656000 703 NB (by decide +kernel) rfl (by decide)
private def h159 : Good 2 774265219 1126507008000 705 NB :=
  chkN_sound [] (sk_nil) 2 774265219 1126507008000 705 NB (by decide +kernel) rfl (by decide)
private def h160 : Good 2 544308448957 791936026776000 705 NB :=
  chkN_sound [] (sk_nil) 2 544308448957 791936026776000 705 NB (by decide +kernel) rfl (by decide)
private def h161 : Good 2 780873457 1136107920000 711 NB :=
  chkN_sound [] (sk_nil) 2 780873457 1136107920000 711 NB (by decide +kernel) rfl (by decide)
private def h162 : Good 2 559903890637 814610180616000 715 NB :=
  chkN_sound [] (sk_nil) 2 559903890637 814610180616000 715 NB (by decide +kernel) rfl (by decide)
private def h163 : Good 2 569366887453 828368287512000 721 NB :=
  chkN_sound [] (sk_nil) 2 569366887453 828368287512000 721 NB (by decide +kernel) rfl (by decide)
private def h164 : Good 2 582107570317 846891647064000 729 NB :=
  chkN_sound [] (sk_nil) 2 582107570317 846891647064000 729 NB (by decide +kernel) rfl (by decide)
private def h165 : Good 2 805103663 1171311264000 733 NB :=
  chkN_sound [] (sk_nil) 2 805103663 1171311264000 733 NB (by decide +kernel) rfl (by decide)
private def h166 : Good 2 807306409 1174511568000 735 NB :=
  chkN_sound [] (sk_nil) 2 807306409 1174511568000 735 NB (by decide +kernel) rfl (by decide)
private def h167 : Good 2 813914647 1184112480000 741 NB :=
  chkN_sound [] (sk_nil) 2 813914647 1184112480000 741 NB (by decide +kernel) rfl (by decide)
private def h168 : Good 2 818320139 1190513088000 745 NB :=
  chkN_sound [] (sk_nil) 2 818320139 1190513088000 745 NB (by decide +kernel) rfl (by decide)
private def h169 : Good 2 608011863277 884552824536000 745 NB :=
  chkN_sound [] (sk_nil) 2 608011863277 884552824536000 745 NB (by decide +kernel) rfl (by decide)
private def h170 : Good 2 827131123 1203314304000 753 NB :=
  chkN_sound [] (sk_nil) 2 827131123 1203314304000 753 NB (by decide +kernel) rfl (by decide)
private def h171 : Good 2 833739361 1212915216000 759 NB :=
  chkN_sound [] (sk_nil) 2 833739361 1212915216000 759 NB (by decide +kernel) rfl (by decide)
private def h172 : Good 2 838144853 1219315824000 763 NB :=
  chkN_sound [] (sk_nil) 2 838144853 1219315824000 763 NB (by decide +kernel) rfl (by decide)
private def h173 : Good 2 637828233133 927900942216000 763 NB :=
  chkN_sound [] (sk_nil) 2 637828233133 927900942216000 763 NB (by decide +kernel) rfl (by decide)
private def h174 : Good 2 658102307317 957375742056000 775 NB :=
  chkN_sound [] (sk_nil) 2 658102307317 957375742056000 775 NB (by decide +kernel) rfl (by decide)
private def h175 : Good 2 866780551 1260919776000 789 NB :=
  chkN_sound [] (sk_nil) 2 866780551 1260919776000 789 NB (by decide +kernel) rfl (by decide)
private def h176 : Good 2 879997027 1280121600000 801 NB :=
  chkN_sound [] (sk_nil) 2 879997027 1280121600000 801 NB (by decide +kernel) rfl (by decide)
private def h177 : Good 2 899821741 1308924336000 819 NB :=
  chkN_sound [] (sk_nil) 2 899821741 1308924336000 819 NB (by decide +kernel) rfl (by decide)
private def h178 : Good 3 1101373 1600152000 21 NB :=
  chkN_sound [(2, 318296797, 464044080000, 291), (2, 94551770677, 137841893736000, 295), (2, 103803303877, 151305572664000, 309), (2, 344729749, 502447728000, 315), (2, 107900411437, 157267739016000, 315), (2, 349135241, 508848336000, 319), (2, 114905143717, 167460707256000, 325), (2, 364554463, 531250464000, 333), (2, 125081830237, 182268513864000, 339), (2, 382176431, 556852896000, 349), (2, 388784669, 566453808000, 355), (2, 397595653, 579255024000, 363), (2, 404203891, 588855936000, 369), (2, 410812129, 598456848000, 375), (2, 158202319093, 230455491192000, 381), (2, 421825859, 614458368000, 385), (2, 161559303997, 235339155096000, 385), (2, 437245081, 636860496000, 399), (2, 173586297157, 252835217064000, 399), (2, 441650573, 643261104000, 403), (2, 450461557, 656062320000, 411), (2, 184238776813, 268331089032000, 411), (2, 463678033, 675264144000, 423), (2, 195208451893, 284287804776000, 423), (2, 206495322397, 300705364296000, 435), (2, 481300001, 700866576000, 439), (2, 210328100437, 306280293864000, 439), (2, 483502747, 704066880000, 441), (2, 212257705933, 309086960472000, 441), (2, 487908239, 710467488000, 445), (2, 222037898173, 323312311752000, 451), (2, 503327461, 732869616000, 459), (2, 234064891333, 340805173416000, 463), (2, 509935699, 742470528000, 465), (2, 527557667, 768072960000, 481), (2, 252700122493, 367908547992000, 481), (2, 536368651, 780874176000, 489), (2, 540774143, 787274784000, 493), (2, 265520104213, 386553519096000, 493), (2, 267687606277, 389705818536000, 495), (2, 549585127, 800076000000, 501), (2, 560598857, 816077520000, 511), (2, 285344818213, 415385057832000, 511), (2, 298957788493, 435182138376000, 523), (2, 576018079, 838479648000, 525), (2, 580423571, 844880256000, 529), (2, 582626317, 848080560000, 531), (2, 595842793, 867282384000, 543), (2, 602451031, 876883296000, 549), (2, 329540713957, 479656763064000, 549), (2, 606856523, 883283904000, 553), (2, 334377944173, 486691031256000, 553), (2, 620072999, 902485728000, 565), (2, 349101098437, 508101065016000, 565), (2, 635492221, 924887856000, 579), (2, 379498993237, 552303663864000, 589), (2, 648708697, 944089680000, 591), (2, 382089422533, 556070421672000, 591), (2, 387296714077, 563642340936000, 595), (2, 659722427, 960091200000, 601), (2, 675141649, 982493328000, 615), (2, 679547141, 988893936000, 619), (2, 419280585997, 610149158664000, 619), (2, 681749887, 992094240000, 621), (2, 435748315093, 634093833192000, 631), (2, 694966363, 1011296064000, 633), (2, 438523775053, 638129416536000, 633), (2, 705980093, 1027297584000, 643), (2, 455361565477, 662611742136000, 645), (2, 461044650157, 670874927064000, 649), (2, 719196569, 1046499408000, 655), (2, 725804807, 1056100320000, 661), (2, 728007553, 1059300624000, 663), (2, 481212992533, 700199312616000, 663), (2, 734615791, 1068901536000, 669), (2, 741224029, 1078502448000, 675), (2, 498843771517, 725833747656000, 675), (2, 745629521, 1084903056000, 679), (2, 504791185717, 734480969064000, 679), (2, 761048743, 1107305184000, 693), (2, 767656981, 1116906096000, 699), (2, 541215793573, 787439599656000, 703), (2, 774265219, 1126507008000, 705), (2, 544308448957, 791936026776000, 705), (2, 780873457, 1136107920000, 711), (2, 559903890637, 814610180616000, 715), (2, 569366887453, 828368287512000, 721), (2, 582107570317, 846891647064000, 729), (2, 805103663, 1171311264000, 733), (2, 807306409, 1174511568000, 735), (2, 813914647, 1184112480000, 741), (2, 818320139, 1190513088000, 745), (2, 608011863277, 884552824536000, 745), (2, 827131123, 1203314304000, 753), (2, 833739361, 1212915216000, 759), (2, 838144853, 1219315824000, 763), (2, 637828233133, 927900942216000, 763), (2, 658102307317, 957375742056000, 775), (2, 866780551, 1260919776000, 789), (2, 879997027, 1280121600000, 801), (2, 899821741, 1308924336000, 819)] (sk_cons h77 (sk_cons h78 (sk_cons h79 (sk_cons h80 (sk_cons h81 (sk_cons h82 (sk_cons h83 (sk_cons h84 (sk_cons h85 (sk_cons h86 (sk_cons h87 (sk_cons h88 (sk_cons h89 (sk_cons h90 (sk_cons h91 (sk_cons h92 (sk_cons h93 (sk_cons h94 (sk_cons h95 (sk_cons h96 (sk_cons h97 (sk_cons h98 (sk_cons h99 (sk_cons h100 (sk_cons h101 (sk_cons h102 (sk_cons h103 (sk_cons h104 (sk_cons h105 (sk_cons h106 (sk_cons h107 (sk_cons h108 (sk_cons h109 (sk_cons h110 (sk_cons h111 (sk_cons h112 (sk_cons h113 (sk_cons h114 (sk_cons h115 (sk_cons h116 (sk_cons h117 (sk_cons h118 (sk_cons h119 (sk_cons h120 (sk_cons h121 (sk_cons h122 (sk_cons h123 (sk_cons h124 (sk_cons h125 (sk_cons h126 (sk_cons h127 (sk_cons h128 (sk_cons h129 (sk_cons h130 (sk_cons h131 (sk_cons h132 (sk_cons h133 (sk_cons h134 (sk_cons h135 (sk_cons h136 (sk_cons h137 (sk_cons h138 (sk_cons h139 (sk_cons h140 (sk_cons h141 (sk_cons h142 (sk_cons h143 (sk_cons h144 (sk_cons h145 (sk_cons h146 (sk_cons h147 (sk_cons h148 (sk_cons h149 (sk_cons h150 (sk_cons h151 (sk_cons h152 (sk_cons h153 (sk_cons h154 (sk_cons h155 (sk_cons h156 (sk_cons h157 (sk_cons h158 (sk_cons h159 (sk_cons h160 (sk_cons h161 (sk_cons h162 (sk_cons h163 (sk_cons h164 (sk_cons h165 (sk_cons h166 (sk_cons h167 (sk_cons h168 (sk_cons h169 (sk_cons h170 (sk_cons h171 (sk_cons h172 (sk_cons h173 (sk_cons h174 (sk_cons h175 (sk_cons h176 (sk_cons h177 (sk_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 3 1101373 1600152000 21 NB (by decide +kernel) rfl (by decide)
private def h179 : Good 2 23499995701 34262774654400 1125 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 23499995701 34262774654400 1125 4843 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 23499995701 34262774654400 4843 NB (by decide +kernel) rfl (by decide)))
private def h180 : Good 2 23625552223 34445672028000 1131 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 23625552223 34445672028000 1131 4847 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 23625552223 34445672028000 4847 NB (by decide +kernel) rfl (by decide)))
private def h181 : Good 2 24127778311 35177261522400 1155 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 24127778311 35177261522400 1155 4871 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 24127778311 35177261522400 4871 NB (by decide +kernel) rfl (by decide)))
private def h182 : Good 2 24504447877 35725953643200 1173 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 24504447877 35725953643200 1173 4889 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 24504447877 35725953643200 4889 NB (by decide +kernel) rfl (by decide)))
private def h183 : Good 2 25132230487 36640440511200 1203 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 25132230487 36640440511200 1203 4913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 25132230487 36640440511200 4913 NB (by decide +kernel) rfl (by decide)))
private def h184 : Good 2 25257787009 36823337884800 1209 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 25257787009 36823337884800 1209 4919 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 25257787009 36823337884800 4919 NB (by decide +kernel) rfl (by decide)))
private def h185 : Good 2 25383343531 37006235258400 1215 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 25383343531 37006235258400 1215 4931 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 25383343531 37006235258400 4931 NB (by decide +kernel) rfl (by decide)))
private def h186 : Good 2 25508900053 37189132632000 1221 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 25508900053 37189132632000 1221 4937 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 25508900053 37189132632000 4937 NB (by decide +kernel) rfl (by decide)))
private def h187 : Good 2 25885569619 37737824752800 1239 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 25885569619 37737824752800 1239 4957 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 25885569619 37737824752800 4957 NB (by decide +kernel) rfl (by decide)))
private def h188 : Good 2 26136682663 38103619500000 1251 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 26136682663 38103619500000 1251 4973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 26136682663 38103619500000 4973 NB (by decide +kernel) rfl (by decide)))
private def h189 : Good 2 26764465273 39018106368000 1281 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 26764465273 39018106368000 1281 4999 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 26764465273 39018106368000 4999 NB (by decide +kernel) rfl (by decide)))
private def h190 : Good 2 27141134839 39566798488800 1299 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 27141134839 39566798488800 1299 5017 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 27141134839 39566798488800 5017 NB (by decide +kernel) rfl (by decide)))
private def h191 : Good 2 27266691361 39749695862400 1305 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 27266691361 39749695862400 1305 5023 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 27266691361 39749695862400 5023 NB (by decide +kernel) rfl (by decide)))
private def h192 : Good 2 27643360927 40298387983200 1323 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 27643360927 40298387983200 1323 5041 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 27643360927 40298387983200 5041 NB (by decide +kernel) rfl (by decide)))
private def h193 : Good 2 27768917449 40481285356800 1329 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 27768917449 40481285356800 1329 5051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 27768917449 40481285356800 5051 NB (by decide +kernel) rfl (by decide)))
private def h194 : Good 2 27894473971 40664182730400 1335 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 27894473971 40664182730400 1335 5053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 27894473971 40664182730400 5053 NB (by decide +kernel) rfl (by decide)))
private def h195 : Good 2 28522256581 41578669598400 1365 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 28522256581 41578669598400 1365 5081 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 28522256581 41578669598400 5081 NB (by decide +kernel) rfl (by decide)))
private def h196 : Good 2 28647813103 41761566972000 1371 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 28647813103 41761566972000 1371 5093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 28647813103 41761566972000 5093 NB (by decide +kernel) rfl (by decide)))
private def h197 : Good 2 28898926147 42127361719200 1383 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 28898926147 42127361719200 1383 5105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 28898926147 42127361719200 5105 NB (by decide +kernel) rfl (by decide)))
private def h198 : Good 2 29024482669 42310259092800 1389 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 29024482669 42310259092800 1389 5111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 29024482669 42310259092800 5111 NB (by decide +kernel) rfl (by decide)))
private def h199 : Good 2 29526708757 43041848587200 1413 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 29526708757 43041848587200 1413 5129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 29526708757 43041848587200 5129 NB (by decide +kernel) rfl (by decide)))
private def h200 : Good 2 29777821801 43407643334400 1425 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 29777821801 43407643334400 1425 5141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 29777821801 43407643334400 5141 NB (by decide +kernel) rfl (by decide)))
private def h201 : Good 2 30280047889 44139232828800 1449 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 30280047889 44139232828800 1449 4999 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 30280047889 44139232828800 4999 NB (by decide +kernel) rfl (by decide)))
private def h202 : Good 2 30405604411 44322130202400 1455 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 30405604411 44322130202400 1455 4993 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 30405604411 44322130202400 4993 NB (by decide +kernel) rfl (by decide)))
private def h203 : Good 2 30531160933 44505027576000 1461 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 30531160933 44505027576000 1461 4987 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 30531160933 44505027576000 4987 NB (by decide +kernel) rfl (by decide)))
private def h204 : Good 2 30782273977 44870822323200 1473 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 30782273977 44870822323200 1473 4919 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 30782273977 44870822323200 4919 NB (by decide +kernel) rfl (by decide)))
private def h205 : Good 2 31158943543 45419514444000 1491 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 31158943543 45419514444000 1491 4867 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 31158943543 45419514444000 4867 NB (by decide +kernel) rfl (by decide)))
private def h206 : Good 2 31410056587 45785309191200 1503 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 31410056587 45785309191200 1503 4813 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 31410056587 45785309191200 4813 NB (by decide +kernel) rfl (by decide)))
private def h207 : Good 2 31661169631 46151103938400 1515 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 31661169631 46151103938400 1515 4777 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 31661169631 46151103938400 4777 NB (by decide +kernel) rfl (by decide)))
private def h208 : Good 2 32037839197 46699796059200 1533 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 32037839197 46699796059200 1533 4687 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 32037839197 46699796059200 4687 NB (by decide +kernel) rfl (by decide)))
private def h209 : Good 2 32163395719 46882693432800 1539 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 32163395719 46882693432800 1539 4709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 32163395719 46882693432800 4709 NB (by decide +kernel) rfl (by decide)))
private def h210 : Good 2 32288952241 47065590806400 1545 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 32288952241 47065590806400 1545 4661 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 32288952241 47065590806400 4661 NB (by decide +kernel) rfl (by decide)))
private def h211 : Good 2 32414508763 47248488180000 1551 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 32414508763 47248488180000 1551 4657 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 32414508763 47248488180000 4657 NB (by decide +kernel) rfl (by decide)))
private def h212 : Good 2 33042291373 48162975048000 1581 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 33042291373 48162975048000 1581 4573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 33042291373 48162975048000 4573 NB (by decide +kernel) rfl (by decide)))
private def h213 : Good 2 33293404417 48528769795200 1593 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 33293404417 48528769795200 1593 4571 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 33293404417 48528769795200 4571 NB (by decide +kernel) rfl (by decide)))
private def h214 : Good 2 33418960939 48711667168800 1599 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 33418960939 48711667168800 1599 4579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 33418960939 48711667168800 4579 NB (by decide +kernel) rfl (by decide)))
private def h215 : Good 2 33921187027 49443256663200 1623 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 33921187027 49443256663200 1623 4513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 33921187027 49443256663200 4513 NB (by decide +kernel) rfl (by decide)))
private def h216 : Good 2 34046743549 49626154036800 1629 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 34046743549 49626154036800 1629 4519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 34046743549 49626154036800 4519 NB (by decide +kernel) rfl (by decide)))
private def h217 : Good 2 34674526159 50540640904800 1659 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 34674526159 50540640904800 1659 4441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 34674526159 50540640904800 4441 NB (by decide +kernel) rfl (by decide)))
private def h218 : Good 2 34925639203 50906435652000 1671 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 34925639203 50906435652000 1671 4427 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 34925639203 50906435652000 4427 NB (by decide +kernel) rfl (by decide)))
private def h219 : Good 2 35176752247 51272230399200 1683 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 35176752247 51272230399200 1683 4441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 35176752247 51272230399200 4441 NB (by decide +kernel) rfl (by decide)))
private def h220 : Good 2 35553421813 51820922520000 1701 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 35553421813 51820922520000 1701 4399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 35553421813 51820922520000 4399 NB (by decide +kernel) rfl (by decide)))
private def h221 : Good 2 35804534857 52186717267200 1713 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 35804534857 52186717267200 1713 4373 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 35804534857 52186717267200 4373 NB (by decide +kernel) rfl (by decide)))
private def h222 : Good 2 35930091379 52369614640800 1719 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 35930091379 52369614640800 1719 4391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 35930091379 52369614640800 4391 NB (by decide +kernel) rfl (by decide)))
private def h223 : Good 2 36055647901 52552512014400 1725 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 36055647901 52552512014400 1725 4343 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 36055647901 52552512014400 4343 NB (by decide +kernel) rfl (by decide)))
private def h224 : Good 2 36683430511 53466998882400 1755 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 36683430511 53466998882400 1755 4321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 36683430511 53466998882400 4321 NB (by decide +kernel) rfl (by decide)))
private def h225 : Good 2 36808987033 53649896256000 1761 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 36808987033 53649896256000 1761 4313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 36808987033 53649896256000 4313 NB (by decide +kernel) rfl (by decide)))
private def h226 : Good 2 37311213121 54381485750400 1785 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 37311213121 54381485750400 1785 4273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 37311213121 54381485750400 4273 NB (by decide +kernel) rfl (by decide)))
private def h227 : Good 2 37436769643 54564383124000 1791 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 37436769643 54564383124000 1791 4283 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 37436769643 54564383124000 4283 NB (by decide +kernel) rfl (by decide)))
private def h228 : Good 2 37687882687 54930177871200 1803 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 37687882687 54930177871200 1803 4325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 37687882687 54930177871200 4325 NB (by decide +kernel) rfl (by decide)))
private def h229 : Good 2 38315665297 55844664739200 1833 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 38315665297 55844664739200 1833 4253 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 38315665297 55844664739200 4253 NB (by decide +kernel) rfl (by decide)))
private def h230 : Good 2 38566778341 56210459486400 1845 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 38566778341 56210459486400 1845 4247 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 38566778341 56210459486400 4247 NB (by decide +kernel) rfl (by decide)))
private def h231 : Good 2 38692334863 56393356860000 1851 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 38692334863 56393356860000 1851 4273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 38692334863 56393356860000 4273 NB (by decide +kernel) rfl (by decide)))
private def h232 : Good 2 39069004429 56942048980800 1869 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 39069004429 56942048980800 1869 4219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 39069004429 56942048980800 4219 NB (by decide +kernel) rfl (by decide)))
private def h233 : Good 2 39194560951 57124946354400 1875 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 39194560951 57124946354400 1875 4201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 39194560951 57124946354400 4201 NB (by decide +kernel) rfl (by decide)))
private def h234 : Good 2 39320117473 57307843728000 1881 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 39320117473 57307843728000 1881 4217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 39320117473 57307843728000 4217 NB (by decide +kernel) rfl (by decide)))
private def h235 : Good 2 39947900083 58222330596000 1911 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 39947900083 58222330596000 1911 4185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 39947900083 58222330596000 4185 NB (by decide +kernel) rfl (by decide)))
private def h236 : Good 2 40199013127 58588125343200 1923 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 40199013127 58588125343200 1923 4201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 40199013127 58588125343200 4201 NB (by decide +kernel) rfl (by decide)))
private def h237 : Good 2 40324569649 58771022716800 1929 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 40324569649 58771022716800 1929 4177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 40324569649 58771022716800 4177 NB (by decide +kernel) rfl (by decide)))
private def h238 : Good 2 40450126171 58953920090400 1935 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 40450126171 58953920090400 1935 4117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 40450126171 58953920090400 4117 NB (by decide +kernel) rfl (by decide)))
private def h239 : Good 2 40826795737 59502612211200 1953 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 40826795737 59502612211200 1953 4117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 40826795737 59502612211200 4117 NB (by decide +kernel) rfl (by decide)))
private def h240 : Good 2 40952352259 59685509584800 1959 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 40952352259 59685509584800 1959 4117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 40952352259 59685509584800 4117 NB (by decide +kernel) rfl (by decide)))
private def h241 : Good 2 41705691391 60782893826400 1995 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 41705691391 60782893826400 1995 4091 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 41705691391 60782893826400 4091 NB (by decide +kernel) rfl (by decide)))
private def h242 : Good 2 41831247913 60965791200000 2001 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 41831247913 60965791200000 2001 4087 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 41831247913 60965791200000 4087 NB (by decide +kernel) rfl (by decide)))
private def h243 : Good 2 42082360957 61331585947200 2013 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 42082360957 61331585947200 2013 4093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 42082360957 61331585947200 4093 NB (by decide +kernel) rfl (by decide)))
private def h244 : Good 2 42207917479 61514483320800 2019 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 42207917479 61514483320800 2019 4091 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 42207917479 61514483320800 4091 NB (by decide +kernel) rfl (by decide)))
private def h245 : Good 2 42835700089 62428970188800 2049 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 42835700089 62428970188800 2049 4091 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 42835700089 62428970188800 4091 NB (by decide +kernel) rfl (by decide)))
private def h246 : Good 2 43086813133 62794764936000 2061 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 43086813133 62794764936000 2061 4079 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 43086813133 62794764936000 4079 NB (by decide +kernel) rfl (by decide)))
private def h247 : Good 2 43463482699 63343457056800 2079 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 43463482699 63343457056800 2079 4067 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 43463482699 63343457056800 4067 NB (by decide +kernel) rfl (by decide)))
private def h248 : Good 2 43589039221 63526354430400 2085 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 43589039221 63526354430400 2085 4045 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 43589039221 63526354430400 4045 NB (by decide +kernel) rfl (by decide)))
private def h249 : Good 2 44719047919 65172430792800 2139 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 44719047919 65172430792800 2139 4009 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 44719047919 65172430792800 4009 NB (by decide +kernel) rfl (by decide)))
private def h250 : Good 2 44844604441 65355328166400 2145 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 44844604441 65355328166400 2145 4021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 44844604441 65355328166400 4021 NB (by decide +kernel) rfl (by decide)))
private def h251 : Good 2 45221274007 65904020287200 2163 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 45221274007 65904020287200 2163 4057 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 45221274007 65904020287200 4057 NB (by decide +kernel) rfl (by decide)))
private def h252 : Good 2 45472387051 66269815034400 2175 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 45472387051 66269815034400 2175 4041 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 45472387051 66269815034400 4041 NB (by decide +kernel) rfl (by decide)))
private def h253 : Good 2 45597943573 66452712408000 2181 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 45597943573 66452712408000 2181 4003 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 45597943573 66452712408000 4003 NB (by decide +kernel) rfl (by decide)))
private def h254 : Good 2 46476839227 67732994023200 2223 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 46476839227 67732994023200 2223 3997 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 46476839227 67732994023200 3997 NB (by decide +kernel) rfl (by decide)))
private def h255 : Good 2 46602395749 67915891396800 2229 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 46602395749 67915891396800 2229 4061 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 46602395749 67915891396800 4061 NB (by decide +kernel) rfl (by decide)))
private def h256 : Good 2 47104621837 68647480891200 2253 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 47104621837 68647480891200 2253 4007 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 47104621837 68647480891200 4007 NB (by decide +kernel) rfl (by decide)))
private def h257 : Good 2 47355734881 69013275638400 2265 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 47355734881 69013275638400 2265 4051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 47355734881 69013275638400 4051 NB (by decide +kernel) rfl (by decide)))
private def h258 : Good 2 47481291403 69196173012000 2271 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 47481291403 69196173012000 2271 4021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 47481291403 69196173012000 4021 NB (by decide +kernel) rfl (by decide)))
private def h259 : Good 2 47983517491 69927762506400 2295 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 47983517491 69927762506400 2295 4083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 47983517491 69927762506400 4083 NB (by decide +kernel) rfl (by decide)))
private def h260 : Good 2 48360187057 70476454627200 2313 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 48360187057 70476454627200 2313 4093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 48360187057 70476454627200 4093 NB (by decide +kernel) rfl (by decide)))
private def h261 : Good 2 48736856623 71025146748000 2331 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 48736856623 71025146748000 2331 4111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 48736856623 71025146748000 4111 NB (by decide +kernel) rfl (by decide)))
private def h262 : Good 2 48987969667 71390941495200 2343 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 48987969667 71390941495200 2343 4051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 48987969667 71390941495200 4051 NB (by decide +kernel) rfl (by decide)))
private def h263 : Good 2 49113526189 71573838868800 2349 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 49113526189 71573838868800 2349 4057 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 49113526189 71573838868800 4057 NB (by decide +kernel) rfl (by decide)))
private def h264 : Good 2 49615752277 72305428363200 2373 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 49615752277 72305428363200 2373 4063 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 49615752277 72305428363200 4063 NB (by decide +kernel) rfl (by decide)))
private def h265 : Good 2 49741308799 72488325736800 2379 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 49741308799 72488325736800 2379 4145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 49741308799 72488325736800 4145 NB (by decide +kernel) rfl (by decide)))
private def h266 : Good 2 49866865321 72671223110400 2385 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 49866865321 72671223110400 2385 4099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 49866865321 72671223110400 4099 NB (by decide +kernel) rfl (by decide)))
private def h267 : Good 2 49992421843 72854120484000 2391 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 49992421843 72854120484000 2391 4099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 49992421843 72854120484000 4099 NB (by decide +kernel) rfl (by decide)))
private def h268 : Good 2 50620204453 73768607352000 2421 NB :=
  chkN_sound [] (sk_nil) 2 50620204453 73768607352000 2421 NB (by decide +kernel) rfl (by decide)
private def h269 : Good 2 50996874019 74317299472800 2439 NB :=
  chkN_sound [] (sk_nil) 2 50996874019 74317299472800 2439 NB (by decide +kernel) rfl (by decide)
private def h270 : Good 2 51499100107 75048888967200 2463 NB :=
  chkN_sound [] (sk_nil) 2 51499100107 75048888967200 2463 NB (by decide +kernel) rfl (by decide)
private def h271 : Good 2 51624656629 75231786340800 2469 NB :=
  chkN_sound [] (sk_nil) 2 51624656629 75231786340800 2469 NB (by decide +kernel) rfl (by decide)
private def h272 : Good 2 51750213151 75414683714400 2475 NB :=
  chkN_sound [] (sk_nil) 2 51750213151 75414683714400 2475 NB (by decide +kernel) rfl (by decide)
private def h273 : Good 2 51875769673 75597581088000 2481 NB :=
  chkN_sound [] (sk_nil) 2 51875769673 75597581088000 2481 NB (by decide +kernel) rfl (by decide)
private def h274 : Good 2 52377995761 76329170582400 2505 NB :=
  chkN_sound [] (sk_nil) 2 52377995761 76329170582400 2505 NB (by decide +kernel) rfl (by decide)
private def h275 : Good 2 53131334893 77426554824000 2541 NB :=
  chkN_sound [] (sk_nil) 2 53131334893 77426554824000 2541 NB (by decide +kernel) rfl (by decide)
private def h276 : Good 2 53382447937 77792349571200 2553 NB :=
  chkN_sound [] (sk_nil) 2 53382447937 77792349571200 2553 NB (by decide +kernel) rfl (by decide)
private def h277 : Good 2 53508004459 77975246944800 2559 NB :=
  chkN_sound [] (sk_nil) 2 53508004459 77975246944800 2559 NB (by decide +kernel) rfl (by decide)
private def h278 : Good 2 54010230547 78706836439200 2583 NB :=
  chkN_sound [] (sk_nil) 2 54010230547 78706836439200 2583 NB (by decide +kernel) rfl (by decide)
private def h279 : Good 2 54261343591 79072631186400 2595 NB :=
  chkN_sound [] (sk_nil) 2 54261343591 79072631186400 2595 NB (by decide +kernel) rfl (by decide)
private def h280 : Good 2 55265795767 80535810175200 2643 NB :=
  chkN_sound [] (sk_nil) 2 55265795767 80535810175200 2643 NB (by decide +kernel) rfl (by decide)
private def h281 : Good 2 55391352289 80718707548800 2649 NB :=
  chkN_sound [] (sk_nil) 2 55391352289 80718707548800 2649 NB (by decide +kernel) rfl (by decide)
private def h282 : Good 2 55893578377 81450297043200 2673 NB :=
  chkN_sound [] (sk_nil) 2 55893578377 81450297043200 2673 NB (by decide +kernel) rfl (by decide)
private def h283 : Good 2 56144691421 81816091790400 2685 NB :=
  chkN_sound [] (sk_nil) 2 56144691421 81816091790400 2685 NB (by decide +kernel) rfl (by decide)
private def h284 : Good 2 56270247943 81998989164000 2691 NB :=
  chkN_sound [] (sk_nil) 2 56270247943 81998989164000 2691 NB (by decide +kernel) rfl (by decide)
private def h285 : Good 2 56646917509 82547681284800 2709 NB :=
  chkN_sound [] (sk_nil) 2 56646917509 82547681284800 2709 NB (by decide +kernel) rfl (by decide)
private def h286 : Good 2 56772474031 82730578658400 2715 NB :=
  chkN_sound [] (sk_nil) 2 56772474031 82730578658400 2715 NB (by decide +kernel) rfl (by decide)
private def h287 : Good 2 56898030553 82913476032000 2721 NB :=
  chkN_sound [] (sk_nil) 2 56898030553 82913476032000 2721 NB (by decide +kernel) rfl (by decide)
private def h288 : Good 2 57149143597 83279270779200 2733 NB :=
  chkN_sound [] (sk_nil) 2 57149143597 83279270779200 2733 NB (by decide +kernel) rfl (by decide)
private def h289 : Good 2 57525813163 83827962900000 2751 NB :=
  chkN_sound [] (sk_nil) 2 57525813163 83827962900000 2751 NB (by decide +kernel) rfl (by decide)
private def h290 : Good 2 57902482729 84376655020800 2769 NB :=
  chkN_sound [] (sk_nil) 2 57902482729 84376655020800 2769 NB (by decide +kernel) rfl (by decide)
private def h291 : Good 2 58404708817 85108244515200 2793 NB :=
  chkN_sound [] (sk_nil) 2 58404708817 85108244515200 2793 NB (by decide +kernel) rfl (by decide)
private def h292 : Good 2 58530265339 85291141888800 2799 NB :=
  chkN_sound [] (sk_nil) 2 58530265339 85291141888800 2799 NB (by decide +kernel) rfl (by decide)
private def h293 : Good 2 58655821861 85474039262400 2805 NB :=
  chkN_sound [] (sk_nil) 2 58655821861 85474039262400 2805 NB (by decide +kernel) rfl (by decide)
private def h294 : Good 2 58781378383 85656936636000 2811 NB :=
  chkN_sound [] (sk_nil) 2 58781378383 85656936636000 2811 NB (by decide +kernel) rfl (by decide)
private def h295 : Good 2 59409160993 86571423504000 2841 NB :=
  chkN_sound [] (sk_nil) 2 59409160993 86571423504000 2841 NB (by decide +kernel) rfl (by decide)
private def h296 : Good 2 59660274037 86937218251200 2853 NB :=
  chkN_sound [] (sk_nil) 2 59660274037 86937218251200 2853 NB (by decide +kernel) rfl (by decide)
private def h297 : Good 2 59785830559 87120115624800 2859 NB :=
  chkN_sound [] (sk_nil) 2 59785830559 87120115624800 2859 NB (by decide +kernel) rfl (by decide)
private def h298 : Good 2 60288056647 87851705119200 2883 NB :=
  chkN_sound [] (sk_nil) 2 60288056647 87851705119200 2883 NB (by decide +kernel) rfl (by decide)
private def h299 : Good 2 61041395779 88949089360800 2919 NB :=
  chkN_sound [] (sk_nil) 2 61041395779 88949089360800 2919 NB (by decide +kernel) rfl (by decide)
private def h300 : Good 2 61166952301 89131986734400 2925 NB :=
  chkN_sound [] (sk_nil) 2 61166952301 89131986734400 2925 NB (by decide +kernel) rfl (by decide)
private def h301 : Good 2 61292508823 89314884108000 2931 NB :=
  chkN_sound [] (sk_nil) 2 61292508823 89314884108000 2931 NB (by decide +kernel) rfl (by decide)
private def h302 : Good 2 61543621867 89680678855200 2943 NB :=
  chkN_sound [] (sk_nil) 2 61543621867 89680678855200 2943 NB (by decide +kernel) rfl (by decide)
private def h303 : Good 2 62171404477 90595165723200 2973 NB :=
  chkN_sound [] (sk_nil) 2 62171404477 90595165723200 2973 NB (by decide +kernel) rfl (by decide)
private def h304 : Good 2 62422517521 90960960470400 2985 NB :=
  chkN_sound [] (sk_nil) 2 62422517521 90960960470400 2985 NB (by decide +kernel) rfl (by decide)
private def h305 : Good 2 62924743609 91692549964800 3009 NB :=
  chkN_sound [] (sk_nil) 2 62924743609 91692549964800 3009 NB (by decide +kernel) rfl (by decide)
private def h306 : Good 2 63050300131 91875447338400 3015 NB :=
  chkN_sound [] (sk_nil) 2 63050300131 91875447338400 3015 NB (by decide +kernel) rfl (by decide)
private def h307 : Good 2 63175856653 92058344712000 3021 NB :=
  chkN_sound [] (sk_nil) 2 63175856653 92058344712000 3021 NB (by decide +kernel) rfl (by decide)
private def h308 : Good 2 63678082741 92789934206400 3045 NB :=
  chkN_sound [] (sk_nil) 2 63678082741 92789934206400 3045 NB (by decide +kernel) rfl (by decide)
private def h309 : Good 2 63803639263 92972831580000 3051 NB :=
  chkN_sound [] (sk_nil) 2 63803639263 92972831580000 3051 NB (by decide +kernel) rfl (by decide)
private def h310 : Good 2 64054752307 93338626327200 3063 NB :=
  chkN_sound [] (sk_nil) 2 64054752307 93338626327200 3063 NB (by decide +kernel) rfl (by decide)
private def h311 : Good 2 64808091439 94436010568800 3099 NB :=
  chkN_sound [] (sk_nil) 2 64808091439 94436010568800 3099 NB (by decide +kernel) rfl (by decide)
private def h312 : Good 2 64933647961 94618907942400 3105 NB :=
  chkN_sound [] (sk_nil) 2 64933647961 94618907942400 3105 NB (by decide +kernel) rfl (by decide)
private def h313 : Good 2 65059204483 94801805316000 3111 NB :=
  chkN_sound [] (sk_nil) 2 65059204483 94801805316000 3111 NB (by decide +kernel) rfl (by decide)
private def h314 : Good 2 65435874049 95350497436800 3129 NB :=
  chkN_sound [] (sk_nil) 2 65435874049 95350497436800 3129 NB (by decide +kernel) rfl (by decide)
private def h315 : Good 2 65686987093 95716292184000 3141 NB :=
  chkN_sound [] (sk_nil) 2 65686987093 95716292184000 3141 NB (by decide +kernel) rfl (by decide)
private def h316 : Good 2 65938100137 96082086931200 3153 NB :=
  chkN_sound [] (sk_nil) 2 65938100137 96082086931200 3153 NB (by decide +kernel) rfl (by decide)
private def h317 : Good 2 66314769703 96630779052000 3171 NB :=
  chkN_sound [] (sk_nil) 2 66314769703 96630779052000 3171 NB (by decide +kernel) rfl (by decide)
private def h318 : Good 2 66565882747 96996573799200 3183 NB :=
  chkN_sound [] (sk_nil) 2 66565882747 96996573799200 3183 NB (by decide +kernel) rfl (by decide)
private def h319 : Good 2 66691439269 97179471172800 3189 NB :=
  chkN_sound [] (sk_nil) 2 66691439269 97179471172800 3189 NB (by decide +kernel) rfl (by decide)
private def h320 : Good 2 66816995791 97362368546400 3195 NB :=
  chkN_sound [] (sk_nil) 2 66816995791 97362368546400 3195 NB (by decide +kernel) rfl (by decide)
private def h321 : Good 2 67319221879 98093958040800 3219 NB :=
  chkN_sound [] (sk_nil) 2 67319221879 98093958040800 3219 NB (by decide +kernel) rfl (by decide)
private def h322 : Good 2 68072561011 99191342282400 3255 NB :=
  chkN_sound [] (sk_nil) 2 68072561011 99191342282400 3255 NB (by decide +kernel) rfl (by decide)
private def h323 : Good 2 68198117533 99374239656000 3261 NB :=
  chkN_sound [] (sk_nil) 2 68198117533 99374239656000 3261 NB (by decide +kernel) rfl (by decide)
private def h324 : Good 2 68449230577 99740034403200 3273 NB :=
  chkN_sound [] (sk_nil) 2 68449230577 99740034403200 3273 NB (by decide +kernel) rfl (by decide)
private def h325 : Good 2 68574787099 99922931776800 3279 NB :=
  chkN_sound [] (sk_nil) 2 68574787099 99922931776800 3279 NB (by decide +kernel) rfl (by decide)
private def h326 : Good 3 20926087 30482895600 21 NB :=
  (good_split (chkN_sound [(2, 23499995701, 34262774654400, 1125), (2, 23625552223, 34445672028000, 1131), (2, 24127778311, 35177261522400, 1155), (2, 24504447877, 35725953643200, 1173), (2, 25132230487, 36640440511200, 1203), (2, 25257787009, 36823337884800, 1209), (2, 25383343531, 37006235258400, 1215), (2, 25508900053, 37189132632000, 1221), (2, 25885569619, 37737824752800, 1239), (2, 26136682663, 38103619500000, 1251), (2, 26764465273, 39018106368000, 1281), (2, 27141134839, 39566798488800, 1299), (2, 27266691361, 39749695862400, 1305), (2, 27643360927, 40298387983200, 1323), (2, 27768917449, 40481285356800, 1329), (2, 27894473971, 40664182730400, 1335), (2, 28522256581, 41578669598400, 1365), (2, 28647813103, 41761566972000, 1371), (2, 28898926147, 42127361719200, 1383), (2, 29024482669, 42310259092800, 1389), (2, 29526708757, 43041848587200, 1413), (2, 29777821801, 43407643334400, 1425), (2, 30280047889, 44139232828800, 1449), (2, 30405604411, 44322130202400, 1455), (2, 30531160933, 44505027576000, 1461), (2, 30782273977, 44870822323200, 1473), (2, 31158943543, 45419514444000, 1491), (2, 31410056587, 45785309191200, 1503), (2, 31661169631, 46151103938400, 1515), (2, 32037839197, 46699796059200, 1533), (2, 32163395719, 46882693432800, 1539), (2, 32288952241, 47065590806400, 1545), (2, 32414508763, 47248488180000, 1551), (2, 33042291373, 48162975048000, 1581), (2, 33293404417, 48528769795200, 1593), (2, 33418960939, 48711667168800, 1599), (2, 33921187027, 49443256663200, 1623), (2, 34046743549, 49626154036800, 1629), (2, 34674526159, 50540640904800, 1659), (2, 34925639203, 50906435652000, 1671), (2, 35176752247, 51272230399200, 1683), (2, 35553421813, 51820922520000, 1701), (2, 35804534857, 52186717267200, 1713), (2, 35930091379, 52369614640800, 1719), (2, 36055647901, 52552512014400, 1725), (2, 36683430511, 53466998882400, 1755), (2, 36808987033, 53649896256000, 1761), (2, 37311213121, 54381485750400, 1785), (2, 37436769643, 54564383124000, 1791), (2, 37687882687, 54930177871200, 1803), (2, 38315665297, 55844664739200, 1833), (2, 38566778341, 56210459486400, 1845), (2, 38692334863, 56393356860000, 1851), (2, 39069004429, 56942048980800, 1869), (2, 39194560951, 57124946354400, 1875), (2, 39320117473, 57307843728000, 1881), (2, 39947900083, 58222330596000, 1911), (2, 40199013127, 58588125343200, 1923), (2, 40324569649, 58771022716800, 1929), (2, 40450126171, 58953920090400, 1935), (2, 40826795737, 59502612211200, 1953), (2, 40952352259, 59685509584800, 1959), (2, 41705691391, 60782893826400, 1995), (2, 41831247913, 60965791200000, 2001), (2, 42082360957, 61331585947200, 2013), (2, 42207917479, 61514483320800, 2019), (2, 42835700089, 62428970188800, 2049), (2, 43086813133, 62794764936000, 2061), (2, 43463482699, 63343457056800, 2079), (2, 43589039221, 63526354430400, 2085), (2, 44719047919, 65172430792800, 2139), (2, 44844604441, 65355328166400, 2145), (2, 45221274007, 65904020287200, 2163), (2, 45472387051, 66269815034400, 2175), (2, 45597943573, 66452712408000, 2181), (2, 46476839227, 67732994023200, 2223), (2, 46602395749, 67915891396800, 2229), (2, 47104621837, 68647480891200, 2253), (2, 47355734881, 69013275638400, 2265), (2, 47481291403, 69196173012000, 2271), (2, 47983517491, 69927762506400, 2295), (2, 48360187057, 70476454627200, 2313), (2, 48736856623, 71025146748000, 2331), (2, 48987969667, 71390941495200, 2343), (2, 49113526189, 71573838868800, 2349), (2, 49615752277, 72305428363200, 2373), (2, 49741308799, 72488325736800, 2379), (2, 49866865321, 72671223110400, 2385), (2, 49992421843, 72854120484000, 2391), (2, 50620204453, 73768607352000, 2421), (2, 50996874019, 74317299472800, 2439), (2, 51499100107, 75048888967200, 2463), (2, 51624656629, 75231786340800, 2469), (2, 51750213151, 75414683714400, 2475), (2, 51875769673, 75597581088000, 2481), (2, 52377995761, 76329170582400, 2505), (2, 53131334893, 77426554824000, 2541), (2, 53382447937, 77792349571200, 2553), (2, 53508004459, 77975246944800, 2559), (2, 54010230547, 78706836439200, 2583), (2, 54261343591, 79072631186400, 2595), (2, 55265795767, 80535810175200, 2643), (2, 55391352289, 80718707548800, 2649), (2, 55893578377, 81450297043200, 2673), (2, 56144691421, 81816091790400, 2685), (2, 56270247943, 81998989164000, 2691), (2, 56646917509, 82547681284800, 2709), (2, 56772474031, 82730578658400, 2715), (2, 56898030553, 82913476032000, 2721), (2, 57149143597, 83279270779200, 2733), (2, 57525813163, 83827962900000, 2751), (2, 57902482729, 84376655020800, 2769), (2, 58404708817, 85108244515200, 2793), (2, 58530265339, 85291141888800, 2799), (2, 58655821861, 85474039262400, 2805), (2, 58781378383, 85656936636000, 2811), (2, 59409160993, 86571423504000, 2841), (2, 59660274037, 86937218251200, 2853), (2, 59785830559, 87120115624800, 2859), (2, 60288056647, 87851705119200, 2883), (2, 61041395779, 88949089360800, 2919), (2, 61166952301, 89131986734400, 2925), (2, 61292508823, 89314884108000, 2931), (2, 61543621867, 89680678855200, 2943), (2, 62171404477, 90595165723200, 2973), (2, 62422517521, 90960960470400, 2985), (2, 62924743609, 91692549964800, 3009), (2, 63050300131, 91875447338400, 3015), (2, 63175856653, 92058344712000, 3021), (2, 63678082741, 92789934206400, 3045), (2, 63803639263, 92972831580000, 3051), (2, 64054752307, 93338626327200, 3063), (2, 64808091439, 94436010568800, 3099), (2, 64933647961, 94618907942400, 3105), (2, 65059204483, 94801805316000, 3111), (2, 65435874049, 95350497436800, 3129), (2, 65686987093, 95716292184000, 3141), (2, 65938100137, 96082086931200, 3153), (2, 66314769703, 96630779052000, 3171), (2, 66565882747, 96996573799200, 3183), (2, 66691439269, 97179471172800, 3189), (2, 66816995791, 97362368546400, 3195), (2, 67319221879, 98093958040800, 3219), (2, 68072561011, 99191342282400, 3255), (2, 68198117533, 99374239656000, 3261), (2, 68449230577, 99740034403200, 3273), (2, 68574787099, 99922931776800, 3279)] (sk_cons h179 (sk_cons h180 (sk_cons h181 (sk_cons h182 (sk_cons h183 (sk_cons h184 (sk_cons h185 (sk_cons h186 (sk_cons h187 (sk_cons h188 (sk_cons h189 (sk_cons h190 (sk_cons h191 (sk_cons h192 (sk_cons h193 (sk_cons h194 (sk_cons h195 (sk_cons h196 (sk_cons h197 (sk_cons h198 (sk_cons h199 (sk_cons h200 (sk_cons h201 (sk_cons h202 (sk_cons h203 (sk_cons h204 (sk_cons h205 (sk_cons h206 (sk_cons h207 (sk_cons h208 (sk_cons h209 (sk_cons h210 (sk_cons h211 (sk_cons h212 (sk_cons h213 (sk_cons h214 (sk_cons h215 (sk_cons h216 (sk_cons h217 (sk_cons h218 (sk_cons h219 (sk_cons h220 (sk_cons h221 (sk_cons h222 (sk_cons h223 (sk_cons h224 (sk_cons h225 (sk_cons h226 (sk_cons h227 (sk_cons h228 (sk_cons h229 (sk_cons h230 (sk_cons h231 (sk_cons h232 (sk_cons h233 (sk_cons h234 (sk_cons h235 (sk_cons h236 (sk_cons h237 (sk_cons h238 (sk_cons h239 (sk_cons h240 (sk_cons h241 (sk_cons h242 (sk_cons h243 (sk_cons h244 (sk_cons h245 (sk_cons h246 (sk_cons h247 (sk_cons h248 (sk_cons h249 (sk_cons h250 (sk_cons h251 (sk_cons h252 (sk_cons h253 (sk_cons h254 (sk_cons h255 (sk_cons h256 (sk_cons h257 (sk_cons h258 (sk_cons h259 (sk_cons h260 (sk_cons h261 (sk_cons h262 (sk_cons h263 (sk_cons h264 (sk_cons h265 (sk_cons h266 (sk_cons h267 (sk_cons h268 (sk_cons h269 (sk_cons h270 (sk_cons h271 (sk_cons h272 (sk_cons h273 (sk_cons h274 (sk_cons h275 (sk_cons h276 (sk_cons h277 (sk_cons h278 (sk_cons h279 (sk_cons h280 (sk_cons h281 (sk_cons h282 (sk_cons h283 (sk_cons h284 (sk_cons h285 (sk_cons h286 (sk_cons h287 (sk_cons h288 (sk_cons h289 (sk_cons h290 (sk_cons h291 (sk_cons h292 (sk_cons h293 (sk_cons h294 (sk_cons h295 (sk_cons h296 (sk_cons h297 (sk_cons h298 (sk_cons h299 (sk_cons h300 (sk_cons h301 (sk_cons h302 (sk_cons h303 (sk_cons h304 (sk_cons h305 (sk_cons h306 (sk_cons h307 (sk_cons h308 (sk_cons h309 (sk_cons h310 (sk_cons h311 (sk_cons h312 (sk_cons h313 (sk_cons h314 (sk_cons h315 (sk_cons h316 (sk_cons h317 (sk_cons h318 (sk_cons h319 (sk_cons h320 (sk_cons h321 (sk_cons h322 (sk_cons h323 (sk_cons h324 (sk_cons h325 (sk_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 3 20926087 30482895600 21 3313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 3 20926087 30482895600 3313 NB (by decide +kernel) rfl (by decide)))
private def h327 : Good 2 524428666307 764616631680000 1321 NB :=
  chkN_sound [] (sk_nil) 2 524428666307 764616631680000 1321 NB (by decide +kernel) rfl (by decide)
private def h328 : Good 2 525223857613 765775141728000 1323 NB :=
  chkN_sound [] (sk_nil) 2 525223857613 765775141728000 1323 NB (by decide +kernel) rfl (by decide)
private def h329 : Good 2 527609431531 769250671872000 1329 NB :=
  chkN_sound [] (sk_nil) 2 527609431531 769250671872000 1329 NB (by decide +kernel) rfl (by decide)
private def h330 : Good 2 529995005449 772726202016000 1335 NB :=
  chkN_sound [] (sk_nil) 2 529995005449 772726202016000 1335 NB (by decide +kernel) rfl (by decide)
private def h331 : Good 2 541127683733 788945342688000 1363 NB :=
  chkN_sound [] (sk_nil) 2 541127683733 788945342688000 1363 NB (by decide +kernel) rfl (by decide)
private def h332 : Good 2 541922875039 790103852736000 1365 NB :=
  chkN_sound [] (sk_nil) 2 541922875039 790103852736000 1365 NB (by decide +kernel) rfl (by decide)
private def h333 : Good 3 397595653 579255024000 21 NB :=
  chkN_sound [(2, 524428666307, 764616631680000, 1321), (2, 525223857613, 765775141728000, 1323), (2, 527609431531, 769250671872000, 1329), (2, 529995005449, 772726202016000, 1335), (2, 541127683733, 788945342688000, 1363), (2, 541922875039, 790103852736000, 1365)] (sk_cons h327 (sk_cons h328 (sk_cons h329 (sk_cons h330 (sk_cons h331 (sk_cons h332 (sk_nil))))))) 3 397595653 579255024000 21 NB (by decide +kernel) rfl (by decide)
private def h334 : Good 2 9184697249 13389431875200 85 NB :=
  (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 9184697249 13389431875200 85 3639 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 9184697249 13389431875200 3639 7291 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 9184697249 13389431875200 7291 9239 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 9184697249 13389431875200 9239 11183 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 9184697249 13389431875200 11183 NB (by decide +kernel) rfl (by decide)))
private def h335 : Good 2 10560601961 15382581206400 91 NB :=
  chkN_sound [] (sk_nil) 2 10560601961 15382581206400 91 NB (by decide +kernel) rfl (by decide)
private def h336 : Good 2 13600391441 19783639267200 103 NB :=
  chkN_sound [] (sk_nil) 2 13600391441 19783639267200 103 NB (by decide +kernel) rfl (by decide)
private def h337 : Good 2 145323269 211220064000 111 NB :=
  chkN_sound [] (sk_nil) 2 145323269 211220064000 111 NB (by decide +kernel) rfl (by decide)
private def h338 : Good 2 169321607 245783347200 129 NB :=
  chkN_sound [] (sk_nil) 2 169321607 245783347200 129 NB (by decide +kernel) rfl (by decide)
private def h339 : Good 2 2730988199303 3964485390336000 129 NB :=
  chkN_sound [] (sk_nil) 2 2730988199303 3964485390336000 129 NB (by decide +kernel) rfl (by decide)
private def h340 : Good 2 22879748801 33205714243200 133 NB :=
  chkN_sound [] (sk_nil) 2 22879748801 33205714243200 133 NB (by decide +kernel) rfl (by decide)
private def h341 : Good 2 201319391 291867724800 153 NB :=
  chkN_sound [] (sk_nil) 2 201319391 291867724800 153 NB (by decide +kernel) rfl (by decide)
private def h342 : Good 2 209318837 303388819200 159 NB :=
  chkN_sound [] (sk_nil) 2 209318837 303388819200 159 NB (by decide +kernel) rfl (by decide)
private def h343 : Good 2 217318283 314909913600 165 NB :=
  chkN_sound [] (sk_nil) 2 217318283 314909913600 165 NB (by decide +kernel) rfl (by decide)
private def h344 : Good 2 37182758249 53874557596800 169 NB :=
  chkN_sound [] (sk_nil) 2 37182758249 53874557596800 169 NB (by decide +kernel) rfl (by decide)
private def h345 : Good 3 1333241 1920182400 25 NB :=
  chkN_sound [(2, 9184697249, 13389431875200, 85), (2, 10560601961, 15382581206400, 91), (2, 13600391441, 19783639267200, 103), (2, 145323269, 211220064000, 111), (2, 169321607, 245783347200, 129), (2, 2730988199303, 3964485390336000, 129), (2, 22879748801, 33205714243200, 133), (2, 201319391, 291867724800, 153), (2, 209318837, 303388819200, 159), (2, 217318283, 314909913600, 165), (2, 37182758249, 53874557596800, 169)] (sk_cons h334 (sk_cons h335 (sk_cons h336 (sk_cons h337 (sk_cons h338 (sk_cons h339 (sk_cons h340 (sk_cons h341 (sk_cons h342 (sk_cons h343 (sk_cons h344 (sk_nil)))))))))))) 3 1333241 1920182400 25 NB (by decide +kernel) rfl (by decide)
private def h346 : Good 2 76876009301 111946633920000 111 NB :=
  chkN_sound [] (sk_nil) 2 76876009301 111946633920000 111 NB (by decide +kernel) rfl (by decide)
private def h347 : Good 2 89571130103 130265174016000 129 NB :=
  chkN_sound [] (sk_nil) 2 89571130103 130265174016000 129 NB (by decide +kernel) rfl (by decide)
private def h348 : Good 2 106497957839 154689894144000 153 NB :=
  chkN_sound [] (sk_nil) 2 106497957839 154689894144000 153 NB (by decide +kernel) rfl (by decide)
private def h349 : Good 2 110729664773 160796074176000 159 NB :=
  chkN_sound [] (sk_nil) 2 110729664773 160796074176000 159 NB (by decide +kernel) rfl (by decide)
private def h350 : Good 3 705284489 1017696672000 25 NB :=
  chkN_sound [(2, 76876009301, 111946633920000, 111), (2, 89571130103, 130265174016000, 129), (2, 106497957839, 154689894144000, 153), (2, 110729664773, 160796074176000, 159)] (sk_cons h346 (sk_cons h347 (sk_cons h348 (sk_cons h349 (sk_nil))))) 3 705284489 1017696672000 25 NB (by decide +kernel) rfl (by decide)
private def h351 : Good 2 1638375867947 2387524553287200 103 NB :=
  chkN_sound [] (sk_nil) 2 1638375867947 2387524553287200 103 NB (by decide +kernel) rfl (by decide)
private def h352 : Good 2 1768148213923 2574781380996000 111 NB :=
  chkN_sound [] (sk_nil) 2 1768148213923 2574781380996000 111 NB (by decide +kernel) rfl (by decide)
private def h353 : Good 2 1833034386911 2668409794850400 115 NB :=
  chkN_sound [] (sk_nil) 2 1833034386911 2668409794850400 115 NB (by decide +kernel) rfl (by decide)
private def h354 : Good 2 2060135992369 2996109243340800 129 NB :=
  chkN_sound [] (sk_nil) 2 2060135992369 2996109243340800 129 NB (by decide +kernel) rfl (by decide)
private def h355 : Good 2 2125022165357 3089737657195200 133 NB :=
  chkN_sound [] (sk_nil) 2 2125022165357 3089737657195200 133 NB (by decide +kernel) rfl (by decide)
private def h356 : Good 2 2417009943803 3511065519540000 151 NB :=
  chkN_sound [] (sk_nil) 2 2417009943803 3511065519540000 151 NB (by decide +kernel) rfl (by decide)
private def h357 : Good 2 2449453030297 3557879726467200 153 NB :=
  chkN_sound [] (sk_nil) 2 2449453030297 3557879726467200 153 NB (by decide +kernel) rfl (by decide)
private def h358 : Good 2 2546782289779 3698322347248800 159 NB :=
  chkN_sound [] (sk_nil) 2 2546782289779 3698322347248800 159 NB (by decide +kernel) rfl (by decide)
private def h359 : Good 2 2644111549261 3838764968030400 165 NB :=
  chkN_sound [] (sk_nil) 2 2644111549261 3838764968030400 165 NB (by decide +kernel) rfl (by decide)
private def h360 : Good 2 3130757846671 4540978071938400 195 NB :=
  chkN_sound [] (sk_nil) 2 3130757846671 4540978071938400 195 NB (by decide +kernel) rfl (by decide)
private def h361 : Good 3 16221543247 23407103463600 25 NB :=
  chkN_sound [(2, 1638375867947, 2387524553287200, 103), (2, 1768148213923, 2574781380996000, 111), (2, 1833034386911, 2668409794850400, 115), (2, 2060135992369, 2996109243340800, 129), (2, 2125022165357, 3089737657195200, 133), (2, 2417009943803, 3511065519540000, 151), (2, 2449453030297, 3557879726467200, 153), (2, 2546782289779, 3698322347248800, 159), (2, 2644111549261, 3838764968030400, 165), (2, 3130757846671, 4540978071938400, 195)] (sk_cons h351 (sk_cons h352 (sk_cons h353 (sk_cons h354 (sk_cons h355 (sk_cons h356 (sk_cons h357 (sk_cons h358 (sk_cons h359 (sk_cons h360 (sk_nil))))))))))) 3 16221543247 23407103463600 25 NB (by decide +kernel) rfl (by decide)
private def h362 : Good 2 5851710683 8499207348000 61 NB :=
  chkN_sound [] (sk_nil) 2 5851710683 8499207348000 61 NB (by decide +kernel) rfl (by decide)
private def h363 : Good 2 112629881 163215504000 69 NB :=
  chkN_sound [] (sk_nil) 2 112629881 163215504000 69 NB (by decide +kernel) rfl (by decide)
private def h364 : Good 2 505595535809 732837612960000 69 NB :=
  chkN_sound [] (sk_nil) 2 505595535809 732837612960000 69 NB (by decide +kernel) rfl (by decide)
private def h365 : Good 2 8474137763 12272365764000 73 NB :=
  chkN_sound [] (sk_nil) 2 8474137763 12272365764000 73 NB (by decide +kernel) rfl (by decide)
private def h366 : Good 2 122716139 177616872000 75 NB :=
  chkN_sound [] (sk_nil) 2 122716139 177616872000 75 NB (by decide +kernel) rfl (by decide)
private def h367 : Good 2 132802397 192018240000 81 NB :=
  chkN_sound [] (sk_nil) 2 132802397 192018240000 81 NB (by decide +kernel) rfl (by decide)
private def h368 : Good 3 1681043 2400228000 31 NB :=
  chkN_sound [(2, 5851710683, 8499207348000, 61), (2, 112629881, 163215504000, 69), (2, 505595535809, 732837612960000, 69), (2, 8474137763, 12272365764000, 73), (2, 122716139, 177616872000, 75), (2, 132802397, 192018240000, 81)] (sk_cons h362 (sk_cons h363 (sk_cons h364 (sk_cons h365 (sk_cons h366 (sk_cons h367 (sk_nil))))))) 3 1681043 2400228000 31 NB (by decide +kernel) rfl (by decide)
private def h369 : Good 2 94721729921 137427454368000 69 NB :=
  chkN_sound [] (sk_nil) 2 94721729921 137427454368000 69 NB (by decide +kernel) rfl (by decide)
private def h370 : Good 3 1413757163 2020991976000 31 NB :=
  chkN_sound [(2, 94721729921, 137427454368000, 69)] (sk_cons h369 (sk_nil)) 3 1413757163 2020991976000 31 NB (by decide +kernel) rfl (by decide)
private def h371 : Good 2 2418938505893 3516530838696000 61 NB :=
  chkN_sound [] (sk_nil) 2 2418938505893 3516530838696000 61 NB (by decide +kernel) rfl (by decide)
private def h372 : Good 3 40998957727 58608847311600 31 NB :=
  chkN_sound [(2, 2418938505893, 3516530838696000, 61)] (sk_cons h371 (sk_nil)) 3 40998957727 58608847311600 31 NB (by decide +kernel) rfl (by decide)
private def h373 : Good 2 77270011 112650700800 45 NB :=
  (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 77270011 112650700800 45 2711 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 2711 6431 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 6431 10147 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 10147 12997 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 12997 14227 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 14227 15401 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 15401 16609 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 16609 17803 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 17803 19003 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 19003 20179 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 20179 21379 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 21379 22577 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 22577 23791 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 23791 24977 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 77270011 112650700800 24977 NB (by decide +kernel) rfl (by decide)))
private def h374 : Good 2 84457919 122891673600 49 NB :=
  chkN_sound [] (sk_nil) 2 84457919 122891673600 49 NB (by decide +kernel) rfl (by decide)
private def h375 : Good 2 3969522193 5778468902400 49 NB :=
  chkN_sound [] (sk_nil) 2 3969522193 5778468902400 49 NB (by decide +kernel) rfl (by decide)
private def h376 : Good 2 106021643 153614592000 61 NB :=
  chkN_sound [] (sk_nil) 2 106021643 153614592000 61 NB (by decide +kernel) rfl (by decide)
private def h377 : Good 2 6255276937 9065821171200 61 NB :=
  chkN_sound [] (sk_nil) 2 6255276937 9065821171200 61 NB (by decide +kernel) rfl (by decide)
private def h378 : Good 2 369061339283 534886009344000 61 NB :=
  chkN_sound [] (sk_nil) 2 369061339283 534886009344000 61 NB (by decide +kernel) rfl (by decide)
private def h379 : Good 2 120397459 174096537600 69 NB :=
  chkN_sound [] (sk_nil) 2 120397459 174096537600 69 NB (by decide +kernel) rfl (by decide)
private def h380 : Good 2 540464193451 781693453824000 69 NB :=
  chkN_sound [] (sk_nil) 2 540464193451 781693453824000 69 NB (by decide +kernel) rfl (by decide)
private def h381 : Good 2 9058561057 13090523481600 73 NB :=
  chkN_sound [] (sk_nil) 2 9058561057 13090523481600 73 NB (by decide +kernel) rfl (by decide)
private def h382 : Good 2 131179321 189457996800 75 NB :=
  chkN_sound [] (sk_nil) 2 131179321 189457996800 75 NB (by decide +kernel) rfl (by decide)
private def h383 : Good 2 9576090433 13832994009600 75 NB :=
  chkN_sound [] (sk_nil) 2 9576090433 13832994009600 75 NB (by decide +kernel) rfl (by decide)
private def h384 : Good 2 141961183 204819456000 81 NB :=
  chkN_sound [] (sk_nil) 2 141961183 204819456000 81 NB (by decide +kernel) rfl (by decide)
private def h385 : Good 2 12379374553 17852575833600 85 NB :=
  chkN_sound [] (sk_nil) 2 12379374553 17852575833600 85 NB (by decide +kernel) rfl (by decide)
private def h386 : Good 2 14233854817 20510108275200 91 NB :=
  chkN_sound [] (sk_nil) 2 14233854817 20510108275200 91 NB (by decide +kernel) rfl (by decide)
private def h387 : Good 3 1796977 2560243200 33 NB :=
  chkN_sound [(2, 77270011, 112650700800, 45), (2, 84457919, 122891673600, 49), (2, 3969522193, 5778468902400, 49), (2, 106021643, 153614592000, 61), (2, 6255276937, 9065821171200, 61), (2, 369061339283, 534886009344000, 61), (2, 120397459, 174096537600, 69), (2, 540464193451, 781693453824000, 69), (2, 9058561057, 13090523481600, 73), (2, 131179321, 189457996800, 75), (2, 9576090433, 13832994009600, 75), (2, 141961183, 204819456000, 81), (2, 12379374553, 17852575833600, 85), (2, 14233854817, 20510108275200, 91)] (sk_cons h373 (sk_cons h374 (sk_cons h375 (sk_cons h376 (sk_cons h377 (sk_cons h378 (sk_cons h379 (sk_cons h380 (sk_cons h381 (sk_cons h382 (sk_cons h383 (sk_cons h384 (sk_cons h385 (sk_cons h386 (sk_nil))))))))))))))) 3 1796977 2560243200 33 NB (by decide +kernel) rfl (by decide)
private def h388 : Good 2 123055187983 179313113127600 49 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 123055187983 179313113127600 49 2797 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 123055187983 179313113127600 2797 NB (by decide +kernel) rfl (by decide)))
private def h389 : Good 2 3732321229 5402433182400 69 NB :=
  chkN_sound [] (sk_nil) 2 3732321229 5402433182400 69 NB (by decide +kernel) rfl (by decide)
private def h390 : Good 3 55706287 79447546800 33 NB :=
  chkN_sound [(2, 123055187983, 179313113127600, 49), (2, 3732321229, 5402433182400, 69)] (sk_cons h388 (sk_cons h389 (sk_nil))) 3 55706287 79447546800 33 NB (by decide +kernel) rfl (by decide)
private def h391 : Good 3 53533741807 76351652718000 33 NB :=
  chkN_sound [] (sk_nil) 3 53533741807 76351652718000 33 NB (by decide +kernel) rfl (by decide)
private def h392 : Good 2 3605373499 5238417602400 43 NB :=
  chkN_sound [] (sk_nil) 2 3605373499 5238417602400 43 NB (by decide +kernel) rfl (by decide)
private def h393 : Good 2 6060632851819 8805907681764000 43 NB :=
  chkN_sound [] (sk_nil) 2 6060632851819 8805907681764000 43 NB (by decide +kernel) rfl (by decide)
private def h394 : Good 2 92225497 133772707200 45 NB :=
  chkN_sound [] (sk_nil) 2 92225497 133772707200 45 NB (by decide +kernel) rfl (by decide)
private def h395 : Good 2 3965696371 5755266698400 45 NB :=
  chkN_sound [] (sk_nil) 2 3965696371 5755266698400 45 NB (by decide +kernel) rfl (by decide)
private def h396 : Good 2 7332572589979 10641621898048800 45 NB :=
  chkN_sound [] (sk_nil) 2 7332572589979 10641621898048800 45 NB (by decide +kernel) rfl (by decide)
private def h397 : Good 2 100804613 145933862400 49 NB :=
  chkN_sound [] (sk_nil) 2 100804613 145933862400 49 NB (by decide +kernel) rfl (by decide)
private def h398 : Good 2 10465837335499 15158153327776800 49 NB :=
  chkN_sound [] (sk_nil) 2 10465837335499 15158153327776800 49 NB (by decide +kernel) rfl (by decide)
private def h399 : Good 2 126541961 182417328000 61 NB :=
  chkN_sound [] (sk_nil) 2 126541961 182417328000 61 NB (by decide +kernel) rfl (by decide)
private def h400 : Good 2 7465975699 10765662640800 61 NB :=
  chkN_sound [] (sk_nil) 2 7465975699 10765662640800 61 NB (by decide +kernel) rfl (by decide)
private def h401 : Good 2 143700193 206739638400 69 NB :=
  chkN_sound [] (sk_nil) 2 143700193 206739638400 69 NB (by decide +kernel) rfl (by decide)
private def h402 : Good 2 10811830939 15544996634400 73 NB :=
  chkN_sound [] (sk_nil) 2 10811830939 15544996634400 73 NB (by decide +kernel) rfl (by decide)
private def h403 : Good 2 169437541 243223104000 81 NB :=
  chkN_sound [] (sk_nil) 2 169437541 243223104000 81 NB (by decide +kernel) rfl (by decide)
private def h404 : Good 3 2144779 3040288800 39 NB :=
  chkN_sound [(2, 3605373499, 5238417602400, 43), (2, 6060632851819, 8805907681764000, 43), (2, 92225497, 133772707200, 45), (2, 3965696371, 5755266698400, 45), (2, 7332572589979, 10641621898048800, 45), (2, 100804613, 145933862400, 49), (2, 10465837335499, 15158153327776800, 49), (2, 126541961, 182417328000, 61), (2, 7465975699, 10765662640800, 61), (2, 143700193, 206739638400, 69), (2, 10811830939, 15544996634400, 73), (2, 169437541, 243223104000, 81)] (sk_cons h392 (sk_cons h393 (sk_cons h394 (sk_cons h395 (sk_cons h396 (sk_cons h397 (sk_cons h398 (sk_cons h399 (sk_cons h400 (sk_cons h401 (sk_cons h402 (sk_cons h403 (sk_nil))))))))))))) 3 2144779 3040288800 39 NB (by decide +kernel) rfl (by decide)
private def h405 : Good 2 4935756320131 7176632115288000 43 NB :=
  chkN_sound [] (sk_nil) 2 4935756320131 7176632115288000 43 NB (by decide +kernel) rfl (by decide)
private def h406 : Good 2 126256705393 183268608864000 45 NB :=
  chkN_sound [] (sk_nil) 2 126256705393 183268608864000 45 NB (by decide +kernel) rfl (by decide)
private def h407 : Good 3 2936202451 4165195656000 39 NB :=
  chkN_sound [(2, 4935756320131, 7176632115288000, 43), (2, 126256705393, 183268608864000, 45)] (sk_cons h405 (sk_cons h406 (sk_nil))) 3 2936202451 4165195656000 39 NB (by decide +kernel) rfl (by decide)
private def h408 : Good 3 108639490687 154112319279600 39 NB :=
  chkN_sound [] (sk_nil) 3 108639490687 154112319279600 39 NB (by decide +kernel) rfl (by decide)
private def h409 : Good 2 4190028661 6065536171200 45 NB :=
  chkN_sound [] (sk_nil) 2 4190028661 6065536171200 45 NB (by decide +kernel) rfl (by decide)
private def h410 : Good 2 180171232423 260955908456400 45 NB :=
  chkN_sound [] (sk_nil) 2 180171232423 260955908456400 45 NB (by decide +kernel) rfl (by decide)
private def h411 : Good 2 7747362994189 11221241916720000 45 NB :=
  chkN_sound [] (sk_nil) 2 7747362994189 11221241916720000 45 NB (by decide +kernel) rfl (by decide)
private def h412 : Good 2 215250542143 311134434963600 49 NB :=
  chkN_sound [] (sk_nil) 2 215250542143 311134434963600 49 NB (by decide +kernel) rfl (by decide)
private def h413 : Good 3 97442527 137853094800 43 NB :=
  chkN_sound [(2, 4190028661, 6065536171200, 45), (2, 180171232423, 260955908456400, 45), (2, 7747362994189, 11221241916720000, 45), (2, 215250542143, 311134434963600, 49)] (sk_cons h409 (sk_cons h410 (sk_cons h411 (sk_cons h412 (sk_nil))))) 3 97442527 137853094800 43 NB (by decide +kernel) rfl (by decide)
private def h414 : Good 3 163800887887 231734412678000 43 NB :=
  chkN_sound [] (sk_nil) 3 163800887887 231734412678000 43 NB (by decide +kernel) rfl (by decide)
private def h415 : Good 2 117151307 168976051200 49 NB :=
  chkN_sound [] (sk_nil) 2 117151307 168976051200 49 NB (by decide +kernel) rfl (by decide)
private def h416 : Good 2 5506111429 7945394740800 49 NB :=
  chkN_sound [] (sk_nil) 2 5506111429 7945394740800 49 NB (by decide +kernel) rfl (by decide)
private def h417 : Good 2 147062279 211220064000 61 NB :=
  chkN_sound [] (sk_nil) 2 147062279 211220064000 61 NB (by decide +kernel) rfl (by decide)
private def h418 : Good 2 8676674461 12465504110400 61 NB :=
  chkN_sound [] (sk_nil) 2 8676674461 12465504110400 61 NB (by decide +kernel) rfl (by decide)
private def h419 : Good 2 167002927 239382739200 69 NB :=
  chkN_sound [] (sk_nil) 2 167002927 239382739200 69 NB (by decide +kernel) rfl (by decide)
private def h420 : Good 3 2492581 3520334400 45 NB :=
  chkN_sound [(2, 117151307, 168976051200, 49), (2, 5506111429, 7945394740800, 49), (2, 147062279, 211220064000, 61), (2, 8676674461, 12465504110400, 61), (2, 167002927, 239382739200, 69)] (sk_cons h415 (sk_cons h416 (sk_cons h417 (sk_cons h418 (sk_cons h419 (sk_nil)))))) 3 2492581 3520334400 45 NB (by decide +kernel) rfl (by decide)
private def h421 : Good 3 107180983 151454386800 45 NB :=
  chkN_sound [] (sk_nil) 3 107180983 151454386800 45 NB (by decide +kernel) rfl (by decide)
private def h422 : Good 3 4608782269 6512618640000 45 NB :=
  chkN_sound [] (sk_nil) 3 4608782269 6512618640000 45 NB (by decide +kernel) rfl (by decide)
private def h423 : Good 3 198177637567 280042681527600 45 NB :=
  chkN_sound [] (sk_nil) 3 198177637567 280042681527600 45 NB (by decide +kernel) rfl (by decide)
private def h424 : Good 3 2724449 3840364800 49 NB :=
  chkN_sound [] (sk_nil) 3 2724449 3840364800 49 NB (by decide +kernel) rfl (by decide)
private def h425 : Good 3 128049103 180577153200 49 NB :=
  chkN_sound [] (sk_nil) 3 128049103 180577153200 49 NB (by decide +kernel) rfl (by decide)
private def g_4_57967_80007600_17 : Good 4 57967 80007600 17 NB :=
  chkN_sound [(3, 1101373, 1600152000, 21), (3, 20926087, 30482895600, 21), (3, 397595653, 579255024000, 21), (3, 1333241, 1920182400, 25), (3, 705284489, 1017696672000, 25), (3, 16221543247, 23407103463600, 25), (3, 1681043, 2400228000, 31), (3, 1413757163, 2020991976000, 31), (3, 40998957727, 58608847311600, 31), (3, 1796977, 2560243200, 33), (3, 55706287, 79447546800, 33), (3, 53533741807, 76351652718000, 33), (3, 2144779, 3040288800, 39), (3, 2936202451, 4165195656000, 39), (3, 108639490687, 154112319279600, 39), (3, 97442527, 137853094800, 43), (3, 163800887887, 231734412678000, 43), (3, 2492581, 3520334400, 45), (3, 107180983, 151454386800, 45), (3, 4608782269, 6512618640000, 45), (3, 198177637567, 280042681527600, 45), (3, 2724449, 3840364800, 49), (3, 128049103, 180577153200, 49)] (sk_cons h178 (sk_cons h326 (sk_cons h333 (sk_cons h345 (sk_cons h350 (sk_cons h361 (sk_cons h368 (sk_cons h370 (sk_cons h372 (sk_cons h387 (sk_cons h390 (sk_cons h391 (sk_cons h404 (sk_cons h407 (sk_cons h408 (sk_cons h413 (sk_cons h414 (sk_cons h420 (sk_cons h421 (sk_cons h422 (sk_cons h423 (sk_cons h424 (sk_cons h425 (sk_nil)))))))))))))))))))))))) 4 57967 80007600 17 NB (by decide +kernel) rfl (by decide)
private def h426 : Good 2 61609704247 89821970528000 333 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 61609704247 89821970528000 333 4051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 61609704247 89821970528000 4051 NB (by decide +kernel) rfl (by decide)))
private def h427 : Good 2 64587816839 94150740192000 349 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 64587816839 94150740192000 349 4063 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 64587816839 94150740192000 4063 NB (by decide +kernel) rfl (by decide)))
private def h428 : Good 2 65704609061 95774028816000 355 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 65704609061 95774028816000 355 4073 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 65704609061 95774028816000 4073 NB (by decide +kernel) rfl (by decide)))
private def h429 : Good 2 66821401283 97397317440000 361 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 66821401283 97397317440000 361 3789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 66821401283 97397317440000 3789 NB (by decide +kernel) rfl (by decide)))
private def h430 : Good 2 67193665357 97938413648000 363 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 67193665357 97938413648000 363 3557 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 67193665357 97938413648000 3557 NB (by decide +kernel) rfl (by decide)))
private def h431 : Good 2 68310457579 99561702272000 369 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 68310457579 99561702272000 369 3313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 68310457579 99561702272000 3313 NB (by decide +kernel) rfl (by decide)))
private def h432 : Good 2 69427249801 101184990896000 375 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 69427249801 101184990896000 375 3109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 69427249801 101184990896000 3109 NB (by decide +kernel) rfl (by decide)))
private def h433 : Good 2 71288570171 103890471936000 385 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 71288570171 103890471936000 385 2903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 71288570171 103890471936000 2903 4189 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 71288570171 103890471936000 4189 NB (by decide +kernel) rfl (by decide)))
private def h434 : Good 2 73894418689 107678145392000 399 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 73894418689 107678145392000 399 2567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 73894418689 107678145392000 2567 NB (by decide +kernel) rfl (by decide)))
private def h435 : Good 2 74638946837 108760337808000 403 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 74638946837 108760337808000 403 2567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 74638946837 108760337808000 2567 NB (by decide +kernel) rfl (by decide)))
private def h436 : Good 2 76128003133 110924722640000 411 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 76128003133 110924722640000 411 2391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 76128003133 110924722640000 2391 NB (by decide +kernel) rfl (by decide)))
private def h437 : Good 2 78361587577 114171299888000 423 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 78361587577 114171299888000 423 2251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 78361587577 114171299888000 2251 NB (by decide +kernel) rfl (by decide)))
private def h438 : Good 2 81339700169 118500069552000 439 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 81339700169 118500069552000 439 2243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 81339700169 118500069552000 2243 NB (by decide +kernel) rfl (by decide)))
private def h439 : Good 2 81711964243 119041165760000 441 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 81711964243 119041165760000 441 2111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 81711964243 119041165760000 2111 NB (by decide +kernel) rfl (by decide)))
private def h440 : Good 2 82456492391 120123358176000 445 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 82456492391 120123358176000 445 2201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 82456492391 120123358176000 2201 NB (by decide +kernel) rfl (by decide)))
private def h441 : Good 2 83573284613 121746646800000 451 NB :=
  chkN_sound [] (sk_nil) 2 83573284613 121746646800000 451 NB (by decide +kernel) rfl (by decide)
private def h442 : Good 2 85062340909 123911031632000 459 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 85062340909 123911031632000 459 2021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 85062340909 123911031632000 2021 NB (by decide +kernel) rfl (by decide)))
private def h443 : Good 2 86179133131 125534320256000 465 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 86179133131 125534320256000 465 2017 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 86179133131 125534320256000 2017 NB (by decide +kernel) rfl (by decide)))
private def h444 : Good 2 89157245723 129863089920000 481 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 89157245723 129863089920000 481 2021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 89157245723 129863089920000 2021 NB (by decide +kernel) rfl (by decide)))
private def h445 : Good 2 90646302019 132027474752000 489 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 90646302019 132027474752000 489 1921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 90646302019 132027474752000 1921 NB (by decide +kernel) rfl (by decide)))
private def h446 : Good 2 91390830167 133109667168000 493 NB :=
  chkN_sound [] (sk_nil) 2 91390830167 133109667168000 493 NB (by decide +kernel) rfl (by decide)
private def h447 : Good 2 92879886463 135274052000000 501 NB :=
  chkN_sound [] (sk_nil) 2 92879886463 135274052000000 501 NB (by decide +kernel) rfl (by decide)
private def h448 : Good 2 94741206833 137979533040000 511 NB :=
  chkN_sound [] (sk_nil) 2 94741206833 137979533040000 511 NB (by decide +kernel) rfl (by decide)
private def h449 : Good 2 96974791277 141226110288000 523 NB :=
  chkN_sound [] (sk_nil) 2 96974791277 141226110288000 523 NB (by decide +kernel) rfl (by decide)
private def h450 : Good 2 97347055351 141767206496000 525 NB :=
  chkN_sound [] (sk_nil) 2 97347055351 141767206496000 525 NB (by decide +kernel) rfl (by decide)
private def h451 : Good 2 98091583499 142849398912000 529 NB :=
  chkN_sound [] (sk_nil) 2 98091583499 142849398912000 529 NB (by decide +kernel) rfl (by decide)
private def h452 : Good 2 98463847573 143390495120000 531 NB :=
  chkN_sound [] (sk_nil) 2 98463847573 143390495120000 531 NB (by decide +kernel) rfl (by decide)
private def h453 : Good 2 100697432017 146637072368000 543 NB :=
  chkN_sound [] (sk_nil) 2 100697432017 146637072368000 543 NB (by decide +kernel) rfl (by decide)
private def h454 : Good 2 101814224239 148260360992000 549 NB :=
  chkN_sound [] (sk_nil) 2 101814224239 148260360992000 549 NB (by decide +kernel) rfl (by decide)
private def h455 : Good 2 102558752387 149342553408000 553 NB :=
  chkN_sound [] (sk_nil) 2 102558752387 149342553408000 553 NB (by decide +kernel) rfl (by decide)
private def h456 : Good 2 103675544609 150965842032000 559 NB :=
  chkN_sound [] (sk_nil) 2 103675544609 150965842032000 559 NB (by decide +kernel) rfl (by decide)
private def h457 : Good 2 104792336831 152589130656000 565 NB :=
  chkN_sound [] (sk_nil) 2 104792336831 152589130656000 565 NB (by decide +kernel) rfl (by decide)
private def h458 : Good 2 107398185349 156376804112000 579 NB :=
  chkN_sound [] (sk_nil) 2 107398185349 156376804112000 579 NB (by decide +kernel) rfl (by decide)
private def h459 : Good 2 109631769793 159623381360000 591 NB :=
  chkN_sound [] (sk_nil) 2 109631769793 159623381360000 591 NB (by decide +kernel) rfl (by decide)
private def h460 : Good 2 111493090163 162328862400000 601 NB :=
  chkN_sound [] (sk_nil) 2 111493090163 162328862400000 601 NB (by decide +kernel) rfl (by decide)
private def h461 : Good 2 114098938681 166116535856000 615 NB :=
  chkN_sound [] (sk_nil) 2 114098938681 166116535856000 615 NB (by decide +kernel) rfl (by decide)
private def h462 : Good 2 114843466829 167198728272000 619 NB :=
  chkN_sound [] (sk_nil) 2 114843466829 167198728272000 619 NB (by decide +kernel) rfl (by decide)
private def h463 : Good 2 115215730903 167739824480000 621 NB :=
  chkN_sound [] (sk_nil) 2 115215730903 167739824480000 621 NB (by decide +kernel) rfl (by decide)
private def h464 : Good 2 117449315347 170986401728000 633 NB :=
  chkN_sound [] (sk_nil) 2 117449315347 170986401728000 633 NB (by decide +kernel) rfl (by decide)
private def h465 : Good 2 119310635717 173691882768000 643 NB :=
  chkN_sound [] (sk_nil) 2 119310635717 173691882768000 643 NB (by decide +kernel) rfl (by decide)
private def h466 : Good 2 121544220161 176938460016000 655 NB :=
  chkN_sound [] (sk_nil) 2 121544220161 176938460016000 655 NB (by decide +kernel) rfl (by decide)
private def h467 : Good 2 122661012383 178561748640000 661 NB :=
  chkN_sound [] (sk_nil) 2 122661012383 178561748640000 661 NB (by decide +kernel) rfl (by decide)
private def h468 : Good 2 123033276457 179102844848000 663 NB :=
  chkN_sound [] (sk_nil) 2 123033276457 179102844848000 663 NB (by decide +kernel) rfl (by decide)
private def h469 : Good 2 124150068679 180726133472000 669 NB :=
  chkN_sound [] (sk_nil) 2 124150068679 180726133472000 669 NB (by decide +kernel) rfl (by decide)
private def h470 : Good 2 125266860901 182349422096000 675 NB :=
  chkN_sound [] (sk_nil) 2 125266860901 182349422096000 675 NB (by decide +kernel) rfl (by decide)
private def h471 : Good 2 126011389049 183431614512000 679 NB :=
  chkN_sound [] (sk_nil) 2 126011389049 183431614512000 679 NB (by decide +kernel) rfl (by decide)
private def h472 : Good 2 128617237567 187219287968000 693 NB :=
  chkN_sound [] (sk_nil) 2 128617237567 187219287968000 693 NB (by decide +kernel) rfl (by decide)
private def h473 : Good 2 129734029789 188842576592000 699 NB :=
  chkN_sound [] (sk_nil) 2 129734029789 188842576592000 699 NB (by decide +kernel) rfl (by decide)
private def h474 : Good 2 130850822011 190465865216000 705 NB :=
  chkN_sound [] (sk_nil) 2 130850822011 190465865216000 705 NB (by decide +kernel) rfl (by decide)
private def h475 : Good 2 131967614233 192089153840000 711 NB :=
  chkN_sound [] (sk_nil) 2 131967614233 192089153840000 711 NB (by decide +kernel) rfl (by decide)
private def h476 : Good 2 133828934603 194794634880000 721 NB :=
  chkN_sound [] (sk_nil) 2 133828934603 194794634880000 721 NB (by decide +kernel) rfl (by decide)
private def h477 : Good 2 136062519047 198041212128000 733 NB :=
  chkN_sound [] (sk_nil) 2 136062519047 198041212128000 733 NB (by decide +kernel) rfl (by decide)
private def h478 : Good 2 136434783121 198582308336000 735 NB :=
  chkN_sound [] (sk_nil) 2 136434783121 198582308336000 735 NB (by decide +kernel) rfl (by decide)
private def h479 : Good 2 137551575343 200205596960000 741 NB :=
  chkN_sound [] (sk_nil) 2 137551575343 200205596960000 741 NB (by decide +kernel) rfl (by decide)
private def h480 : Good 2 138296103491 201287789376000 745 NB :=
  chkN_sound [] (sk_nil) 2 138296103491 201287789376000 745 NB (by decide +kernel) rfl (by decide)
private def h481 : Good 2 139785159787 203452174208000 753 NB :=
  chkN_sound [] (sk_nil) 2 139785159787 203452174208000 753 NB (by decide +kernel) rfl (by decide)
private def h482 : Good 2 140901952009 205075462832000 759 NB :=
  chkN_sound [] (sk_nil) 2 140901952009 205075462832000 759 NB (by decide +kernel) rfl (by decide)
private def h483 : Good 2 141646480157 206157655248000 763 NB :=
  chkN_sound [] (sk_nil) 2 141646480157 206157655248000 763 NB (by decide +kernel) rfl (by decide)
private def h484 : Good 2 143880064601 209404232496000 775 NB :=
  chkN_sound [] (sk_nil) 2 143880064601 209404232496000 775 NB (by decide +kernel) rfl (by decide)
private def h485 : Good 2 146485913119 213191905952000 789 NB :=
  chkN_sound [] (sk_nil) 2 146485913119 213191905952000 789 NB (by decide +kernel) rfl (by decide)
private def h486 : Good 2 148719497563 216438483200000 801 NB :=
  chkN_sound [] (sk_nil) 2 148719497563 216438483200000 801 NB (by decide +kernel) rfl (by decide)
private def h487 : Good 2 152069874229 221308349072000 819 NB :=
  chkN_sound [] (sk_nil) 2 152069874229 221308349072000 819 NB (by decide +kernel) rfl (by decide)
private def h488 : Good 2 152814402377 222390541488000 823 NB :=
  chkN_sound [] (sk_nil) 2 152814402377 222390541488000 823 NB (by decide +kernel) rfl (by decide)
private def h489 : Good 2 153186666451 222931637696000 825 NB :=
  chkN_sound [] (sk_nil) 2 153186666451 222931637696000 825 NB (by decide +kernel) rfl (by decide)
private def h490 : Good 2 153931194599 224013830112000 829 NB :=
  chkN_sound [] (sk_nil) 2 153931194599 224013830112000 829 NB (by decide +kernel) rfl (by decide)
private def h491 : Good 2 154303458673 224554926320000 831 NB :=
  chkN_sound [] (sk_nil) 2 154303458673 224554926320000 831 NB (by decide +kernel) rfl (by decide)
private def h492 : Good 2 156537043117 227801503568000 843 NB :=
  chkN_sound [] (sk_nil) 2 156537043117 227801503568000 843 NB (by decide +kernel) rfl (by decide)
private def h493 : Good 2 158398363487 230506984608000 853 NB :=
  chkN_sound [] (sk_nil) 2 158398363487 230506984608000 853 NB (by decide +kernel) rfl (by decide)
private def h494 : Good 2 159887419783 232671369440000 861 NB :=
  chkN_sound [] (sk_nil) 2 159887419783 232671369440000 861 NB (by decide +kernel) rfl (by decide)
private def h495 : Good 2 163237796449 237541235312000 879 NB :=
  chkN_sound [] (sk_nil) 2 163237796449 237541235312000 879 NB (by decide +kernel) rfl (by decide)
private def h496 : Good 2 165099116819 240246716352000 889 NB :=
  chkN_sound [] (sk_nil) 2 165099116819 240246716352000 889 NB (by decide +kernel) rfl (by decide)
private def h497 : Good 3 186132037 270548104000 21 NB :=
  chkN_sound [(2, 61609704247, 89821970528000, 333), (2, 64587816839, 94150740192000, 349), (2, 65704609061, 95774028816000, 355), (2, 66821401283, 97397317440000, 361), (2, 67193665357, 97938413648000, 363), (2, 68310457579, 99561702272000, 369), (2, 69427249801, 101184990896000, 375), (2, 71288570171, 103890471936000, 385), (2, 73894418689, 107678145392000, 399), (2, 74638946837, 108760337808000, 403), (2, 76128003133, 110924722640000, 411), (2, 78361587577, 114171299888000, 423), (2, 81339700169, 118500069552000, 439), (2, 81711964243, 119041165760000, 441), (2, 82456492391, 120123358176000, 445), (2, 83573284613, 121746646800000, 451), (2, 85062340909, 123911031632000, 459), (2, 86179133131, 125534320256000, 465), (2, 89157245723, 129863089920000, 481), (2, 90646302019, 132027474752000, 489), (2, 91390830167, 133109667168000, 493), (2, 92879886463, 135274052000000, 501), (2, 94741206833, 137979533040000, 511), (2, 96974791277, 141226110288000, 523), (2, 97347055351, 141767206496000, 525), (2, 98091583499, 142849398912000, 529), (2, 98463847573, 143390495120000, 531), (2, 100697432017, 146637072368000, 543), (2, 101814224239, 148260360992000, 549), (2, 102558752387, 149342553408000, 553), (2, 103675544609, 150965842032000, 559), (2, 104792336831, 152589130656000, 565), (2, 107398185349, 156376804112000, 579), (2, 109631769793, 159623381360000, 591), (2, 111493090163, 162328862400000, 601), (2, 114098938681, 166116535856000, 615), (2, 114843466829, 167198728272000, 619), (2, 115215730903, 167739824480000, 621), (2, 117449315347, 170986401728000, 633), (2, 119310635717, 173691882768000, 643), (2, 121544220161, 176938460016000, 655), (2, 122661012383, 178561748640000, 661), (2, 123033276457, 179102844848000, 663), (2, 124150068679, 180726133472000, 669), (2, 125266860901, 182349422096000, 675), (2, 126011389049, 183431614512000, 679), (2, 128617237567, 187219287968000, 693), (2, 129734029789, 188842576592000, 699), (2, 130850822011, 190465865216000, 705), (2, 131967614233, 192089153840000, 711), (2, 133828934603, 194794634880000, 721), (2, 136062519047, 198041212128000, 733), (2, 136434783121, 198582308336000, 735), (2, 137551575343, 200205596960000, 741), (2, 138296103491, 201287789376000, 745), (2, 139785159787, 203452174208000, 753), (2, 140901952009, 205075462832000, 759), (2, 141646480157, 206157655248000, 763), (2, 143880064601, 209404232496000, 775), (2, 146485913119, 213191905952000, 789), (2, 148719497563, 216438483200000, 801), (2, 152069874229, 221308349072000, 819), (2, 152814402377, 222390541488000, 823), (2, 153186666451, 222931637696000, 825), (2, 153931194599, 224013830112000, 829), (2, 154303458673, 224554926320000, 831), (2, 156537043117, 227801503568000, 843), (2, 158398363487, 230506984608000, 853), (2, 159887419783, 232671369440000, 861), (2, 163237796449, 237541235312000, 879), (2, 165099116819, 240246716352000, 889)] (sk_cons h426 (sk_cons h427 (sk_cons h428 (sk_cons h429 (sk_cons h430 (sk_cons h431 (sk_cons h432 (sk_cons h433 (sk_cons h434 (sk_cons h435 (sk_cons h436 (sk_cons h437 (sk_cons h438 (sk_cons h439 (sk_cons h440 (sk_cons h441 (sk_cons h442 (sk_cons h443 (sk_cons h444 (sk_cons h445 (sk_cons h446 (sk_cons h447 (sk_cons h448 (sk_cons h449 (sk_cons h450 (sk_cons h451 (sk_cons h452 (sk_cons h453 (sk_cons h454 (sk_cons h455 (sk_cons h456 (sk_cons h457 (sk_cons h458 (sk_cons h459 (sk_cons h460 (sk_cons h461 (sk_cons h462 (sk_cons h463 (sk_cons h464 (sk_cons h465 (sk_cons h466 (sk_cons h467 (sk_cons h468 (sk_cons h469 (sk_cons h470 (sk_cons h471 (sk_cons h472 (sk_cons h473 (sk_cons h474 (sk_cons h475 (sk_cons h476 (sk_cons h477 (sk_cons h478 (sk_cons h479 (sk_cons h480 (sk_cons h481 (sk_cons h482 (sk_cons h483 (sk_cons h484 (sk_cons h485 (sk_cons h486 (sk_cons h487 (sk_cons h488 (sk_cons h489 (sk_cons h490 (sk_cons h491 (sk_cons h492 (sk_cons h493 (sk_cons h494 (sk_cons h495 (sk_cons h496 (sk_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 3 186132037 270548104000 21 NB (by decide +kernel) rfl (by decide)
private def h498 : Good 2 1784741731409 2600833033372800 91 NB :=
  chkN_sound [] (sk_nil) 2 1784741731409 2600833033372800 91 NB (by decide +kernel) rfl (by decide)
private def h499 : Good 2 2120014512161 3086520989673600 99 NB :=
  chkN_sound [] (sk_nil) 2 2120014512161 3086520989673600 99 NB (by decide +kernel) rfl (by decide)
private def h500 : Good 2 22757090629 33115087929600 103 NB :=
  chkN_sound [] (sk_nil) 2 22757090629 33115087929600 103 NB (by decide +kernel) rfl (by decide)
private def h501 : Good 2 2298466153529 3344948538614400 103 NB :=
  chkN_sound [] (sk_nil) 2 2298466153529 3344948538614400 103 NB (by decide +kernel) rfl (by decide)
private def h502 : Good 2 2390395786961 3478058205782400 105 NB :=
  chkN_sound [] (sk_nil) 2 2390395786961 3478058205782400 105 NB (by decide +kernel) rfl (by decide)
private def h503 : Good 2 24559632461 35712349728000 111 NB :=
  chkN_sound [] (sk_nil) 2 24559632461 35712349728000 111 NB (by decide +kernel) rfl (by decide)
private def h504 : Good 2 25460903377 37010980627200 115 NB :=
  chkN_sound [] (sk_nil) 2 25460903377 37010980627200 115 NB (by decide +kernel) rfl (by decide)
private def h505 : Good 2 28615351583 41556188774400 129 NB :=
  chkN_sound [] (sk_nil) 2 28615351583 41556188774400 129 NB (by decide +kernel) rfl (by decide)
private def h506 : Good 2 3634149651041 5277960632073600 129 NB :=
  chkN_sound [] (sk_nil) 2 3634149651041 5277960632073600 129 NB (by decide +kernel) rfl (by decide)
private def h507 : Good 2 29516622499 42854819673600 133 NB :=
  chkN_sound [] (sk_nil) 2 29516622499 42854819673600 133 NB (by decide +kernel) rfl (by decide)
private def h508 : Good 2 3866677547369 5614306034966400 133 NB :=
  chkN_sound [] (sk_nil) 2 3866677547369 5614306034966400 133 NB (by decide +kernel) rfl (by decide)
private def h509 : Good 2 33572341621 48698658720000 151 NB :=
  chkN_sound [] (sk_nil) 2 33572341621 48698658720000 151 NB (by decide +kernel) rfl (by decide)
private def h510 : Good 2 34022977079 49347974169600 153 NB :=
  chkN_sound [] (sk_nil) 2 34022977079 49347974169600 153 NB (by decide +kernel) rfl (by decide)
private def h511 : Good 2 35374883453 51295920518400 159 NB :=
  chkN_sound [] (sk_nil) 2 35374883453 51295920518400 159 NB (by decide +kernel) rfl (by decide)
private def h512 : Good 2 36726789827 53243866867200 165 NB :=
  chkN_sound [] (sk_nil) 2 36726789827 53243866867200 165 NB (by decide +kernel) rfl (by decide)
private def h513 : Good 2 6283886144081 9108921784713600 169 NB :=
  chkN_sound [] (sk_nil) 2 6283886144081 9108921784713600 169 NB (by decide +kernel) rfl (by decide)
private def h514 : Good 2 38979967117 56490444115200 175 NB :=
  chkN_sound [] (sk_nil) 2 38979967117 56490444115200 175 NB (by decide +kernel) rfl (by decide)
private def h515 : Good 2 43486321697 62983598611200 195 NB :=
  chkN_sound [] (sk_nil) 2 43486321697 62983598611200 195 NB (by decide +kernel) rfl (by decide)
private def h516 : Good 2 44838228071 64931544960000 201 NB :=
  chkN_sound [] (sk_nil) 2 44838228071 64931544960000 201 NB (by decide +kernel) rfl (by decide)
private def h517 : Good 3 225317729 324657724800 25 NB :=
  chkN_sound [(2, 1784741731409, 2600833033372800, 91), (2, 2120014512161, 3086520989673600, 99), (2, 22757090629, 33115087929600, 103), (2, 2298466153529, 3344948538614400, 103), (2, 2390395786961, 3478058205782400, 105), (2, 24559632461, 35712349728000, 111), (2, 25460903377, 37010980627200, 115), (2, 28615351583, 41556188774400, 129), (2, 3634149651041, 5277960632073600, 129), (2, 29516622499, 42854819673600, 133), (2, 3866677547369, 5614306034966400, 133), (2, 33572341621, 48698658720000, 151), (2, 34022977079, 49347974169600, 153), (2, 35374883453, 51295920518400, 159), (2, 36726789827, 53243866867200, 165), (2, 6283886144081, 9108921784713600, 169), (2, 38979967117, 56490444115200, 175), (2, 43486321697, 62983598611200, 195), (2, 44838228071, 64931544960000, 201)] (sk_cons h498 (sk_cons h499 (sk_cons h500 (sk_cons h501 (sk_cons h502 (sk_cons h503 (sk_cons h504 (sk_cons h505 (sk_cons h506 (sk_cons h507 (sk_cons h508 (sk_cons h509 (sk_cons h510 (sk_cons h511 (sk_cons h512 (sk_cons h513 (sk_cons h514 (sk_cons h515 (sk_cons h516 (sk_nil)))))))))))))))))))) 3 225317729 324657724800 25 NB (by decide +kernel) rfl (by decide)
private def h518 : Good 3 119193078641 172068594144000 25 NB :=
  chkN_sound [] (sk_nil) 3 119193078641 172068594144000 25 NB (by decide +kernel) rfl (by decide)
private def h519 : Good 2 16761679753 24349329360000 61 NB :=
  chkN_sound [] (sk_nil) 2 16761679753 24349329360000 61 NB (by decide +kernel) rfl (by decide)
private def h520 : Good 2 988939105427 1437016254396000 61 NB :=
  chkN_sound [] (sk_nil) 2 988939105427 1437016254396000 61 NB (by decide +kernel) rfl (by decide)
private def h521 : Good 2 17329872287 25160973672000 63 NB :=
  chkN_sound [] (sk_nil) 2 17329872287 25160973672000 63 NB (by decide +kernel) rfl (by decide)
private def h522 : Good 2 19034449889 27595906608000 69 NB :=
  chkN_sound [] (sk_nil) 2 19034449889 27595906608000 69 NB (by decide +kernel) rfl (by decide)
private def h523 : Good 2 1432129281947 2074968683628000 73 NB :=
  chkN_sound [] (sk_nil) 2 1432129281947 2074968683628000 73 NB (by decide +kernel) rfl (by decide)
private def h524 : Good 2 20739027491 30030839544000 75 NB :=
  chkN_sound [] (sk_nil) 2 20739027491 30030839544000 75 NB (by decide +kernel) rfl (by decide)
private def h525 : Good 2 22443605093 32465772480000 81 NB :=
  chkN_sound [] (sk_nil) 2 22443605093 32465772480000 81 NB (by decide +kernel) rfl (by decide)
private def h526 : Good 3 284096267 405822156000 31 NB :=
  chkN_sound [(2, 16761679753, 24349329360000, 61), (2, 988939105427, 1437016254396000, 61), (2, 17329872287, 25160973672000, 63), (2, 19034449889, 27595906608000, 69), (2, 1432129281947, 2074968683628000, 73), (2, 20739027491, 30030839544000, 75), (2, 22443605093, 32465772480000, 81)] (sk_cons h519 (sk_cons h520 (sk_cons h521 (sk_cons h522 (sk_cons h523 (sk_cons h524 (sk_cons h525 (sk_nil)))))))) 3 284096267 405822156000 31 NB (by decide +kernel) rfl (by decide)
private def h527 : Good 3 238924960547 341702255352000 31 NB :=
  chkN_sound [] (sk_nil) 3 238924960547 341702255352000 31 NB (by decide +kernel) rfl (by decide)
private def h528 : Good 2 14273388311 20778094387200 49 NB :=
  chkN_sound [] (sk_nil) 2 14273388311 20778094387200 49 NB (by decide +kernel) rfl (by decide)
private def h529 : Good 2 670849250617 977003313164800 49 NB :=
  chkN_sound [] (sk_nil) 2 670849250617 977003313164800 49 NB (by decide +kernel) rfl (by decide)
private def h530 : Good 2 17917657667 25972617984000 61 NB :=
  chkN_sound [] (sk_nil) 2 17917657667 25972617984000 61 NB (by decide +kernel) rfl (by decide)
private def h531 : Good 2 1057141802353 1532817338022400 61 NB :=
  chkN_sound [] (sk_nil) 2 1057141802353 1532817338022400 61 NB (by decide +kernel) rfl (by decide)
private def h532 : Good 2 20347170571 29435633715200 69 NB :=
  chkN_sound [] (sk_nil) 2 20347170571 29435633715200 69 NB (by decide +kernel) rfl (by decide)
private def h533 : Good 2 21561927023 31167141580800 73 NB :=
  chkN_sound [] (sk_nil) 2 21561927023 31167141580800 73 NB (by decide +kernel) rfl (by decide)
private def h534 : Good 2 22169305249 32032895513600 75 NB :=
  chkN_sound [] (sk_nil) 2 22169305249 32032895513600 75 NB (by decide +kernel) rfl (by decide)
private def h535 : Good 2 23991439927 34630157312000 81 NB :=
  chkN_sound [] (sk_nil) 2 23991439927 34630157312000 81 NB (by decide +kernel) rfl (by decide)
private def h536 : Good 3 303689113 432876966400 33 NB :=
  chkN_sound [(2, 14273388311, 20778094387200, 49), (2, 670849250617, 977003313164800, 49), (2, 17917657667, 25972617984000, 61), (2, 1057141802353, 1532817338022400, 61), (2, 20347170571, 29435633715200, 69), (2, 21561927023, 31167141580800, 73), (2, 22169305249, 32032895513600, 75), (2, 23991439927, 34630157312000, 81)] (sk_cons h528 (sk_cons h529 (sk_cons h530 (sk_cons h531 (sk_cons h532 (sk_cons h533 (sk_cons h534 (sk_cons h535 (sk_nil))))))))) 3 303689113 432876966400 33 NB (by decide +kernel) rfl (by decide)
private def h537 : Good 2 442475037641 644770241452800 49 NB :=
  chkN_sound [] (sk_nil) 2 442475037641 644770241452800 49 NB (by decide +kernel) rfl (by decide)
private def h538 : Good 2 555447387677 805962801816000 61 NB :=
  chkN_sound [] (sk_nil) 2 555447387677 805962801816000 61 NB (by decide +kernel) rfl (by decide)
private def h539 : Good 3 9414362503 13432713363600 33 NB :=
  chkN_sound [(2, 442475037641, 644770241452800, 49), (2, 555447387677, 805962801816000, 61)] (sk_cons h537 (sk_cons h538 (sk_nil))) 3 9414362503 13432713363600 33 NB (by decide +kernel) rfl (by decide)
private def h540 : Good 2 609308121331 885693328064800 43 NB :=
  chkN_sound [] (sk_nil) 2 609308121331 885693328064800 43 NB (by decide +kernel) rfl (by decide)
private def h541 : Good 2 15586108993 22617821494400 45 NB :=
  chkN_sound [] (sk_nil) 2 15586108993 22617821494400 45 NB (by decide +kernel) rfl (by decide)
private def h542 : Good 2 670202686699 973080365656800 45 NB :=
  chkN_sound [] (sk_nil) 2 670202686699 973080365656800 45 NB (by decide +kernel) rfl (by decide)
private def h543 : Good 2 17035979597 24673987084800 49 NB :=
  chkN_sound [] (sk_nil) 2 17035979597 24673987084800 49 NB (by decide +kernel) rfl (by decide)
private def h544 : Good 2 22110526711 31870566651200 63 NB :=
  chkN_sound [] (sk_nil) 2 22110526711 31870566651200 63 NB (by decide +kernel) rfl (by decide)
private def h545 : Good 3 362467651 514041397600 39 NB :=
  chkN_sound [(2, 609308121331, 885693328064800, 43), (2, 15586108993, 22617821494400, 45), (2, 670202686699, 973080365656800, 45), (2, 17035979597, 24673987084800, 49), (2, 22110526711, 31870566651200, 63)] (sk_cons h540 (sk_cons h541 (sk_cons h542 (sk_cons h543 (sk_cons h544 (sk_nil)))))) 3 362467651 514041397600 39 NB (by decide +kernel) rfl (by decide)
private def h546 : Good 3 496218214219 704236714712000 39 NB :=
  chkN_sound [] (sk_nil) 3 496218214219 704236714712000 39 NB (by decide +kernel) rfl (by decide)
private def h547 : Good 2 708114843709 1025539643022400 45 NB :=
  chkN_sound [] (sk_nil) 2 708114843709 1025539643022400 45 NB (by decide +kernel) rfl (by decide)
private def h548 : Good 3 16467787063 23307719159600 43 NB :=
  chkN_sound [(2, 708114843709, 1025539643022400, 45)] (sk_cons h547 (sk_nil)) 3 16467787063 23307719159600 43 NB (by decide +kernel) rfl (by decide)
private def h549 : Good 2 19798570883 28569879782400 49 NB :=
  chkN_sound [] (sk_nil) 2 19798570883 28569879782400 49 NB (by decide +kernel) rfl (by decide)
private def h550 : Good 2 25696017529 36902761385600 63 NB :=
  chkN_sound [] (sk_nil) 2 25696017529 36902761385600 63 NB (by decide +kernel) rfl (by decide)
private def h551 : Good 3 421246189 595205828800 45 NB :=
  chkN_sound [(2, 19798570883, 28569879782400, 49), (2, 25696017529, 36902761385600, 63)] (sk_cons h549 (sk_cons h550 (sk_nil))) 3 421246189 595205828800 45 NB (by decide +kernel) rfl (by decide)
private def h552 : Good 3 18113586127 25607378043600 45 NB :=
  chkN_sound [] (sk_nil) 3 18113586127 25607378043600 45 NB (by decide +kernel) rfl (by decide)
private def h553 : Good 3 778884203461 1101130783280000 45 NB :=
  chkN_sound [] (sk_nil) 3 778884203461 1101130783280000 45 NB (by decide +kernel) rfl (by decide)
private def h554 : Good 3 460431881 649315449600 49 NB :=
  chkN_sound [] (sk_nil) 3 460431881 649315449600 49 NB (by decide +kernel) rfl (by decide)
private def h555 : Good 3 21640298407 30531353536400 49 NB :=
  chkN_sound [] (sk_nil) 3 21640298407 30531353536400 49 NB (by decide +kernel) rfl (by decide)
private def g_4_9796423_13527405200_17 : Good 4 9796423 13527405200 17 NB :=
  chkN_sound [(3, 186132037, 270548104000, 21), (3, 225317729, 324657724800, 25), (3, 119193078641, 172068594144000, 25), (3, 284096267, 405822156000, 31), (3, 238924960547, 341702255352000, 31), (3, 303689113, 432876966400, 33), (3, 9414362503, 13432713363600, 33), (3, 362467651, 514041397600, 39), (3, 496218214219, 704236714712000, 39), (3, 16467787063, 23307719159600, 43), (3, 421246189, 595205828800, 45), (3, 18113586127, 25607378043600, 45), (3, 778884203461, 1101130783280000, 45), (3, 460431881, 649315449600, 49), (3, 21640298407, 30531353536400, 49)] (sk_cons h497 (sk_cons h517 (sk_cons h518 (sk_cons h526 (sk_cons h527 (sk_cons h536 (sk_cons h539 (sk_cons h545 (sk_cons h546 (sk_cons h548 (sk_cons h551 (sk_cons h552 (sk_cons h553 (sk_cons h554 (sk_cons h555 (sk_nil)))))))))))))))) 4 9796423 13527405200 17 NB (by decide +kernel) rfl (by decide)
private def h556 : Good 2 3845948316301 5596464843820800 103 NB :=
  chkN_sound [] (sk_nil) 2 3845948316301 5596464843820800 103 NB (by decide +kernel) rfl (by decide)
private def h557 : Good 2 4150577885909 6035403262944000 111 NB :=
  chkN_sound [] (sk_nil) 2 4150577885909 6035403262944000 111 NB (by decide +kernel) rfl (by decide)
private def h558 : Good 2 4302892670713 6254872472505600 115 NB :=
  chkN_sound [] (sk_nil) 2 4302892670713 6254872472505600 115 NB (by decide +kernel) rfl (by decide)
private def h559 : Good 2 4835994417527 7023014705971200 129 NB :=
  chkN_sound [] (sk_nil) 2 4835994417527 7023014705971200 129 NB (by decide +kernel) rfl (by decide)
private def h560 : Good 2 4988309202331 7242483915532800 133 NB :=
  chkN_sound [] (sk_nil) 2 4988309202331 7242483915532800 133 NB (by decide +kernel) rfl (by decide)
private def h561 : Good 2 5749883126351 8339829963340800 153 NB :=
  chkN_sound [] (sk_nil) 2 5749883126351 8339829963340800 153 NB (by decide +kernel) rfl (by decide)
private def h562 : Good 3 38078696201 54867302390400 25 NB :=
  chkN_sound [(2, 3845948316301, 5596464843820800, 103), (2, 4150577885909, 6035403262944000, 111), (2, 4302892670713, 6254872472505600, 115), (2, 4835994417527, 7023014705971200, 129), (2, 4988309202331, 7242483915532800, 133), (2, 5749883126351, 8339829963340800, 153)] (sk_cons h556 (sk_cons h557 (sk_cons h558 (sk_cons h559 (sk_cons h560 (sk_cons h561 (sk_nil))))))) 3 38078696201 54867302390400 25 NB (by decide +kernel) rfl (by decide)
private def h563 : Good 2 2928748416503 4252215935256000 63 NB :=
  chkN_sound [] (sk_nil) 2 2928748416503 4252215935256000 63 NB (by decide +kernel) rfl (by decide)
private def h564 : Good 3 48012269123 68584127988000 31 NB :=
  chkN_sound [(2, 2928748416503, 4252215935256000, 63)] (sk_cons h563 (sk_nil)) 3 48012269123 68584127988000 31 NB (by decide +kernel) rfl (by decide)
private def h565 : Good 2 2412202624559 3511507352985600 49 NB :=
  chkN_sound [] (sk_nil) 2 2412202624559 3511507352985600 49 NB (by decide +kernel) rfl (by decide)
private def h566 : Good 3 51323460097 73156403187200 33 NB :=
  chkN_sound [(2, 2412202624559, 3511507352985600, 49)] (sk_cons h565 (sk_nil)) 3 51323460097 73156403187200 33 NB (by decide +kernel) rfl (by decide)
private def h567 : Good 3 61257033019 86873228784800 39 NB :=
  chkN_sound [] (sk_nil) 3 61257033019 86873228784800 39 NB (by decide +kernel) rfl (by decide)
private def h568 : Good 3 71190605941 100590054382400 45 NB :=
  chkN_sound [] (sk_nil) 3 71190605941 100590054382400 45 NB (by decide +kernel) rfl (by decide)
private def g_4_1655595487_2286137599600_17 : Good 4 1655595487 2286137599600 17 NB :=
  chkN_sound [(3, 38078696201, 54867302390400, 25), (3, 48012269123, 68584127988000, 31), (3, 51323460097, 73156403187200, 33), (3, 61257033019, 86873228784800, 39), (3, 71190605941, 100590054382400, 45)] (sk_cons h562 (sk_cons h564 (sk_cons h566 (sk_cons h567 (sk_cons h568 (sk_nil)))))) 4 1655595487 2286137599600 17 NB (by decide +kernel) rfl (by decide)
private def g_4_279795637303_386357260453200_17 : Good 4 279795637303 386357260453200 17 NB :=
  chkN_sound [] (sk_nil) 4 279795637303 386357260453200 17 NB (by decide +kernel) rfl (by decide)
private def h569 : Good 2 2443946687 3563210472840 319 NB :=
  (good_split (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 319 3863 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 3863 7579 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 7579 11301 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 11301 15019 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 15019 18741 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 18741 22459 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2443946687 3563210472840 22459 NB (by decide +kernel) rfl (by decide)))
private def h570 : Good 2 804336006019 1172643602560140 325 NB :=
  chkN_sound [] (sk_nil) 2 804336006019 1172643602560140 325 NB (by decide +kernel) rfl (by decide)
private def h571 : Good 2 2551881241 3720081374160 333 NB :=
  (good_split (good_split (good_split (good_split (good_split (good_split (good_split (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 333 3887 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 3887 7001 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 7001 8249 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 8249 9433 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 9433 10643 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 10643 11849 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 11849 13033 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2551881241 3720081374160 13033 NB (by decide +kernel) rfl (by decide)))
private def h572 : Good 2 875572811659 1276335268332660 339 NB :=
  chkN_sound [] (sk_nil) 2 875572811659 1276335268332660 339 NB (by decide +kernel) rfl (by decide)
private def h573 : Good 2 2675235017 3899362404240 349 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 2675235017 3899362404240 349 3673 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2675235017 3899362404240 3673 5371 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2675235017 3899362404240 5371 NB (by decide +kernel) rfl (by decide)))
private def h574 : Good 2 2721492683 3966592790520 355 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 2721492683 3966592790520 355 3391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2721492683 3966592790520 3391 5077 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2721492683 3966592790520 5077 NB (by decide +kernel) rfl (by decide)))
private def h575 : Good 2 2783169571 4056233305560 363 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 2783169571 4056233305560 363 2971 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2783169571 4056233305560 2971 4177 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2783169571 4056233305560 4177 NB (by decide +kernel) rfl (by decide)))
private def h576 : Good 2 2829427237 4123463691840 369 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 2829427237 4123463691840 369 2797 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2829427237 4123463691840 2797 4021 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2829427237 4123463691840 4021 NB (by decide +kernel) rfl (by decide)))
private def h577 : Good 2 2875684903 4190694078120 375 NB :=
  (good_split (good_split (chkN_sound [] (sk_nil) 2 2875684903 4190694078120 375 2707 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2875684903 4190694078120 2707 3937 (by decide +kernel) rfl (by decide)))
    (chkN_sound [] (sk_nil) 2 2875684903 4190694078120 3937 NB (by decide +kernel) rfl (by decide)))
private def h578 : Good 2 1107416233651 1613764577071980 381 NB :=
  chkN_sound [] (sk_nil) 2 1107416233651 1613764577071980 381 NB (by decide +kernel) rfl (by decide)
private def h579 : Good 2 2952781013 4302744721920 385 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 2952781013 4302744721920 385 2767 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 2952781013 4302744721920 2767 NB (by decide +kernel) rfl (by decide)))
private def h580 : Good 2 1130915127979 1647962433559740 385 NB :=
  chkN_sound [] (sk_nil) 2 1130915127979 1647962433559740 385 NB (by decide +kernel) rfl (by decide)
private def h581 : Good 2 3060715567 4459615623240 399 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 3060715567 4459615623240 399 2333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 3060715567 4459615623240 2333 NB (by decide +kernel) rfl (by decide)))
private def h582 : Good 2 1215104080099 1770478607490660 399 NB :=
  chkN_sound [] (sk_nil) 2 1215104080099 1770478607490660 399 NB (by decide +kernel) rfl (by decide)
private def h583 : Good 2 3091554011 4504435880760 403 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 3091554011 4504435880760 403 2623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 3091554011 4504435880760 2623 NB (by decide +kernel) rfl (by decide)))
private def h584 : Good 2 3153230899 4594076395800 411 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 3153230899 4594076395800 411 2251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 3153230899 4594076395800 2251 NB (by decide +kernel) rfl (by decide)))
private def h585 : Good 2 1289671437691 1878988450946580 411 NB :=
  chkN_sound [] (sk_nil) 2 1289671437691 1878988450946580 411 NB (by decide +kernel) rfl (by decide)
private def h586 : Good 2 3245746231 4728537168360 423 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 3245746231 4728537168360 423 2137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 3245746231 4728537168360 2137 NB (by decide +kernel) rfl (by decide)))
private def h587 : Good 2 1366459163251 1990725352943940 423 NB :=
  chkN_sound [] (sk_nil) 2 1366459163251 1990725352943940 423 NB (by decide +kernel) rfl (by decide)
private def h588 : Good 2 1445467256779 2105689313482740 435 NB :=
  chkN_sound [] (sk_nil) 2 1445467256779 2105689313482740 435 NB (by decide +kernel) rfl (by decide)
private def h589 : Good 2 3369100007 4907818198440 439 NB :=
  chkN_sound [] (sk_nil) 2 3369100007 4907818198440 439 NB (by decide +kernel) rfl (by decide)
private def h590 : Good 2 1472296703059 2144727757782660 439 NB :=
  chkN_sound [] (sk_nil) 2 1472296703059 2144727757782660 439 NB (by decide +kernel) rfl (by decide)
private def h591 : Good 2 3384519229 4930228327200 441 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 3384519229 4930228327200 441 2059 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 3384519229 4930228327200 2059 NB (by decide +kernel) rfl (by decide)))
private def h592 : Good 2 1485803941531 2164381440705180 441 NB :=
  chkN_sound [] (sk_nil) 2 1485803941531 2164381440705180 441 NB (by decide +kernel) rfl (by decide)
private def h593 : Good 2 3415357673 4975048584720 445 NB :=
  chkN_sound [] (sk_nil) 2 3415357673 4975048584720 445 NB (by decide +kernel) rfl (by decide)
private def h594 : Good 2 1554265287211 2263994463043380 451 NB :=
  chkN_sound [] (sk_nil) 2 1554265287211 2263994463043380 451 NB (by decide +kernel) rfl (by decide)
private def h595 : Good 2 3523292227 5131919486040 459 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 3523292227 5131919486040 459 2003 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 3523292227 5131919486040 2003 NB (by decide +kernel) rfl (by decide)))
private def h596 : Good 2 1638454239331 2386488226845540 463 NB :=
  chkN_sound [] (sk_nil) 2 1638454239331 2386488226845540 463 NB (by decide +kernel) rfl (by decide)
private def h597 : Good 2 3569549893 5199149872320 465 NB :=
  chkN_sound [] (sk_nil) 2 3569549893 5199149872320 465 NB (by decide +kernel) rfl (by decide)
private def h598 : Good 2 3692903669 5378430902400 481 NB :=
  chkN_sound [] (sk_nil) 2 3692903669 5378430902400 481 NB (by decide +kernel) rfl (by decide)
private def h599 : Good 2 1768900857451 2576279607313980 481 NB :=
  chkN_sound [] (sk_nil) 2 1768900857451 2576279607313980 481 NB (by decide +kernel) rfl (by decide)
private def h600 : Good 2 3754580557 5468071417440 489 NB :=
  chkN_sound [] (sk_nil) 2 3754580557 5468071417440 489 NB (by decide +kernel) rfl (by decide)
private def h601 : Good 2 3785419001 5512891674960 493 NB :=
  chkN_sound [] (sk_nil) 2 3785419001 5512891674960 493 NB (by decide +kernel) rfl (by decide)
private def h602 : Good 2 1858640729491 2706841017469740 493 NB :=
  chkN_sound [] (sk_nil) 2 1858640729491 2706841017469740 493 NB (by decide +kernel) rfl (by decide)
private def h603 : Good 2 1873813243939 2728914994298340 495 NB :=
  chkN_sound [] (sk_nil) 2 1873813243939 2728914994298340 495 NB (by decide +kernel) rfl (by decide)
private def h604 : Good 2 3847095889 5602532190000 501 NB :=
  chkN_sound [] (sk_nil) 2 3847095889 5602532190000 501 NB (by decide +kernel) rfl (by decide)
private def h605 : Good 2 3924191999 5714582833800 511 NB :=
  chkN_sound [] (sk_nil) 2 3924191999 5714582833800 511 NB (by decide +kernel) rfl (by decide)
private def h606 : Good 2 1997413727491 2908733867468580 511 NB :=
  chkN_sound [] (sk_nil) 2 1997413727491 2908733867468580 511 NB (by decide +kernel) rfl (by decide)
private def h607 : Good 2 2092704519451 3047362923977940 523 NB :=
  chkN_sound [] (sk_nil) 2 2092704519451 3047362923977940 523 NB (by decide +kernel) rfl (by decide)
private def h608 : Good 2 4032126553 5871453735120 525 NB :=
  chkN_sound [] (sk_nil) 2 4032126553 5871453735120 525 NB (by decide +kernel) rfl (by decide)
private def h609 : Good 2 4062964997 5916273992640 529 NB :=
  chkN_sound [] (sk_nil) 2 4062964997 5916273992640 529 NB (by decide +kernel) rfl (by decide)
private def h610 : Good 2 4078384219 5938684121400 531 NB :=
  chkN_sound [] (sk_nil) 2 4078384219 5938684121400 531 NB (by decide +kernel) rfl (by decide)
private def h611 : Good 2 4170899551 6073144893960 543 NB :=
  chkN_sound [] (sk_nil) 2 4170899551 6073144893960 543 NB (by decide +kernel) rfl (by decide)
private def h612 : Good 2 4217157217 6140375280240 549 NB :=
  chkN_sound [] (sk_nil) 2 4217157217 6140375280240 549 NB (by decide +kernel) rfl (by decide)
private def h613 : Good 2 4247995661 6185195537760 553 NB :=
  chkN_sound [] (sk_nil) 2 4247995661 6185195537760 553 NB (by decide +kernel) rfl (by decide)
private def h614 : Good 2 2340645609211 3408053946370140 553 NB :=
  chkN_sound [] (sk_nil) 2 2340645609211 3408053946370140 553 NB (by decide +kernel) rfl (by decide)
private def h615 : Good 2 4340510993 6319656310320 565 NB :=
  chkN_sound [] (sk_nil) 2 4340510993 6319656310320 565 NB (by decide +kernel) rfl (by decide)
private def h616 : Good 2 4448445547 6476527211640 579 NB :=
  chkN_sound [] (sk_nil) 2 4448445547 6476527211640 579 NB (by decide +kernel) rfl (by decide)
private def h617 : Good 2 4540960879 6610987984200 591 NB :=
  chkN_sound [] (sk_nil) 2 4540960879 6610987984200 591 NB (by decide +kernel) rfl (by decide)
private def h618 : Good 2 4618056989 6723038628000 601 NB :=
  chkN_sound [] (sk_nil) 2 4618056989 6723038628000 601 NB (by decide +kernel) rfl (by decide)
private def h619 : Good 2 4725991543 6879909529320 615 NB :=
  chkN_sound [] (sk_nil) 2 4725991543 6879909529320 615 NB (by decide +kernel) rfl (by decide)
private def h620 : Good 2 4756829987 6924729786840 619 NB :=
  chkN_sound [] (sk_nil) 2 4756829987 6924729786840 619 NB (by decide +kernel) rfl (by decide)
private def h621 : Good 2 4772249209 6947139915600 621 NB :=
  chkN_sound [] (sk_nil) 2 4772249209 6947139915600 621 NB (by decide +kernel) rfl (by decide)
private def h622 : Good 2 4864764541 7081600688160 633 NB :=
  chkN_sound [] (sk_nil) 2 4864764541 7081600688160 633 NB (by decide +kernel) rfl (by decide)
private def h623 : Good 2 4941860651 7193651331960 643 NB :=
  chkN_sound [] (sk_nil) 2 4941860651 7193651331960 643 NB (by decide +kernel) rfl (by decide)
private def h624 : Good 2 5034375983 7328112104520 655 NB :=
  chkN_sound [] (sk_nil) 2 5034375983 7328112104520 655 NB (by decide +kernel) rfl (by decide)
private def h625 : Good 2 5080633649 7395342490800 661 NB :=
  chkN_sound [] (sk_nil) 2 5080633649 7395342490800 661 NB (by decide +kernel) rfl (by decide)
private def h626 : Good 2 5096052871 7417752619560 663 NB :=
  chkN_sound [] (sk_nil) 2 5096052871 7417752619560 663 NB (by decide +kernel) rfl (by decide)
private def h627 : Good 2 5142310537 7484983005840 669 NB :=
  chkN_sound [] (sk_nil) 2 5142310537 7484983005840 669 NB (by decide +kernel) rfl (by decide)
private def h628 : Good 2 5188568203 7552213392120 675 NB :=
  chkN_sound [] (sk_nil) 2 5188568203 7552213392120 675 NB (by decide +kernel) rfl (by decide)
private def h629 : Good 2 5219406647 7597033649640 679 NB :=
  chkN_sound [] (sk_nil) 2 5219406647 7597033649640 679 NB (by decide +kernel) rfl (by decide)
private def h630 : Good 2 5327341201 7753904550960 693 NB :=
  chkN_sound [] (sk_nil) 2 5327341201 7753904550960 693 NB (by decide +kernel) rfl (by decide)
private def h631 : Good 2 5373598867 7821134937240 699 NB :=
  chkN_sound [] (sk_nil) 2 5373598867 7821134937240 699 NB (by decide +kernel) rfl (by decide)
private def h632 : Good 2 5419856533 7888365323520 705 NB :=
  chkN_sound [] (sk_nil) 2 5419856533 7888365323520 705 NB (by decide +kernel) rfl (by decide)
private def h633 : Good 2 5466114199 7955595709800 711 NB :=
  chkN_sound [] (sk_nil) 2 5466114199 7955595709800 711 NB (by decide +kernel) rfl (by decide)
private def h634 : Good 2 5635725641 8202107126160 733 NB :=
  chkN_sound [] (sk_nil) 2 5635725641 8202107126160 733 NB (by decide +kernel) rfl (by decide)
private def h635 : Good 2 5651144863 8224517254920 735 NB :=
  chkN_sound [] (sk_nil) 2 5651144863 8224517254920 735 NB (by decide +kernel) rfl (by decide)
private def h636 : Good 2 5697402529 8291747641200 741 NB :=
  chkN_sound [] (sk_nil) 2 5697402529 8291747641200 741 NB (by decide +kernel) rfl (by decide)
private def h637 : Good 2 5728240973 8336567898720 745 NB :=
  chkN_sound [] (sk_nil) 2 5728240973 8336567898720 745 NB (by decide +kernel) rfl (by decide)
private def h638 : Good 2 5789917861 8426208413760 753 NB :=
  chkN_sound [] (sk_nil) 2 5789917861 8426208413760 753 NB (by decide +kernel) rfl (by decide)
private def h639 : Good 2 5836175527 8493438800040 759 NB :=
  chkN_sound [] (sk_nil) 2 5836175527 8493438800040 759 NB (by decide +kernel) rfl (by decide)
private def h640 : Good 2 5867013971 8538259057560 763 NB :=
  chkN_sound [] (sk_nil) 2 5867013971 8538259057560 763 NB (by decide +kernel) rfl (by decide)
private def h641 : Good 2 6067463857 8829590731440 789 NB :=
  chkN_sound [] (sk_nil) 2 6067463857 8829590731440 789 NB (by decide +kernel) rfl (by decide)
private def h642 : Good 2 6159979189 8964051504000 801 NB :=
  chkN_sound [] (sk_nil) 2 6159979189 8964051504000 801 NB (by decide +kernel) rfl (by decide)
private def h643 : Good 2 6298752187 9165742662840 819 NB :=
  chkN_sound [] (sk_nil) 2 6298752187 9165742662840 819 NB (by decide +kernel) rfl (by decide)
private def h644 : Good 2 6329590631 9210562920360 823 NB :=
  chkN_sound [] (sk_nil) 2 6329590631 9210562920360 823 NB (by decide +kernel) rfl (by decide)
private def h645 : Good 2 6345009853 9232973049120 825 NB :=
  chkN_sound [] (sk_nil) 2 6345009853 9232973049120 825 NB (by decide +kernel) rfl (by decide)
private def h646 : Good 2 6391267519 9300203435400 831 NB :=
  chkN_sound [] (sk_nil) 2 6391267519 9300203435400 831 NB (by decide +kernel) rfl (by decide)
private def h647 : Good 2 6483782851 9434664207960 843 NB :=
  chkN_sound [] (sk_nil) 2 6483782851 9434664207960 843 NB (by decide +kernel) rfl (by decide)
private def h648 : Good 2 6560878961 9546714851760 853 NB :=
  chkN_sound [] (sk_nil) 2 6560878961 9546714851760 853 NB (by decide +kernel) rfl (by decide)
private def h649 : Good 2 6622555849 9636355366800 861 NB :=
  chkN_sound [] (sk_nil) 2 6622555849 9636355366800 861 NB (by decide +kernel) rfl (by decide)
private def h650 : Good 2 6761328847 9838046525640 879 NB :=
  chkN_sound [] (sk_nil) 2 6761328847 9838046525640 879 NB (by decide +kernel) rfl (by decide)
private def h651 : Good 3 7709611 11205064380 21 NB :=
  chkN_sound [(2, 2443946687, 3563210472840, 319), (2, 804336006019, 1172643602560140, 325), (2, 2551881241, 3720081374160, 333), (2, 875572811659, 1276335268332660, 339), (2, 2675235017, 3899362404240, 349), (2, 2721492683, 3966592790520, 355), (2, 2783169571, 4056233305560, 363), (2, 2829427237, 4123463691840, 369), (2, 2875684903, 4190694078120, 375), (2, 1107416233651, 1613764577071980, 381), (2, 2952781013, 4302744721920, 385), (2, 1130915127979, 1647962433559740, 385), (2, 3060715567, 4459615623240, 399), (2, 1215104080099, 1770478607490660, 399), (2, 3091554011, 4504435880760, 403), (2, 3153230899, 4594076395800, 411), (2, 1289671437691, 1878988450946580, 411), (2, 3245746231, 4728537168360, 423), (2, 1366459163251, 1990725352943940, 423), (2, 1445467256779, 2105689313482740, 435), (2, 3369100007, 4907818198440, 439), (2, 1472296703059, 2144727757782660, 439), (2, 3384519229, 4930228327200, 441), (2, 1485803941531, 2164381440705180, 441), (2, 3415357673, 4975048584720, 445), (2, 1554265287211, 2263994463043380, 451), (2, 3523292227, 5131919486040, 459), (2, 1638454239331, 2386488226845540, 463), (2, 3569549893, 5199149872320, 465), (2, 3692903669, 5378430902400, 481), (2, 1768900857451, 2576279607313980, 481), (2, 3754580557, 5468071417440, 489), (2, 3785419001, 5512891674960, 493), (2, 1858640729491, 2706841017469740, 493), (2, 1873813243939, 2728914994298340, 495), (2, 3847095889, 5602532190000, 501), (2, 3924191999, 5714582833800, 511), (2, 1997413727491, 2908733867468580, 511), (2, 2092704519451, 3047362923977940, 523), (2, 4032126553, 5871453735120, 525), (2, 4062964997, 5916273992640, 529), (2, 4078384219, 5938684121400, 531), (2, 4170899551, 6073144893960, 543), (2, 4217157217, 6140375280240, 549), (2, 4247995661, 6185195537760, 553), (2, 2340645609211, 3408053946370140, 553), (2, 4340510993, 6319656310320, 565), (2, 4448445547, 6476527211640, 579), (2, 4540960879, 6610987984200, 591), (2, 4618056989, 6723038628000, 601), (2, 4725991543, 6879909529320, 615), (2, 4756829987, 6924729786840, 619), (2, 4772249209, 6947139915600, 621), (2, 4864764541, 7081600688160, 633), (2, 4941860651, 7193651331960, 643), (2, 5034375983, 7328112104520, 655), (2, 5080633649, 7395342490800, 661), (2, 5096052871, 7417752619560, 663), (2, 5142310537, 7484983005840, 669), (2, 5188568203, 7552213392120, 675), (2, 5219406647, 7597033649640, 679), (2, 5327341201, 7753904550960, 693), (2, 5373598867, 7821134937240, 699), (2, 5419856533, 7888365323520, 705), (2, 5466114199, 7955595709800, 711), (2, 5635725641, 8202107126160, 733), (2, 5651144863, 8224517254920, 735), (2, 5697402529, 8291747641200, 741), (2, 5728240973, 8336567898720, 745), (2, 5789917861, 8426208413760, 753), (2, 5836175527, 8493438800040, 759), (2, 5867013971, 8538259057560, 763), (2, 6067463857, 8829590731440, 789), (2, 6159979189, 8964051504000, 801), (2, 6298752187, 9165742662840, 819), (2, 6329590631, 9210562920360, 823), (2, 6345009853, 9232973049120, 825), (2, 6391267519, 9300203435400, 831), (2, 6483782851, 9434664207960, 843), (2, 6560878961, 9546714851760, 853), (2, 6622555849, 9636355366800, 861), (2, 6761328847, 9838046525640, 879)] (sk_cons h569 (sk_cons h570 (sk_cons h571 (sk_cons h572 (sk_cons h573 (sk_cons h574 (sk_cons h575 (sk_cons h576 (sk_cons h577 (sk_cons h578 (sk_cons h579 (sk_cons h580 (sk_cons h581 (sk_cons h582 (sk_cons h583 (sk_cons h584 (sk_cons h585 (sk_cons h586 (sk_cons h587 (sk_cons h588 (sk_cons h589 (sk_cons h590 (sk_cons h591 (sk_cons h592 (sk_cons h593 (sk_cons h594 (sk_cons h595 (sk_cons h596 (sk_cons h597 (sk_cons h598 (sk_cons h599 (sk_cons h600 (sk_cons h601 (sk_cons h602 (sk_cons h603 (sk_cons h604 (sk_cons h605 (sk_cons h606 (sk_cons h607 (sk_cons h608 (sk_cons h609 (sk_cons h610 (sk_cons h611 (sk_cons h612 (sk_cons h613 (sk_cons h614 (sk_cons h615 (sk_cons h616 (sk_cons h617 (sk_cons h618 (sk_cons h619 (sk_cons h620 (sk_cons h621 (sk_cons h622 (sk_cons h623 (sk_cons h624 (sk_cons h625 (sk_cons h626 (sk_cons h627 (sk_cons h628 (sk_cons h629 (sk_cons h630 (sk_cons h631 (sk_cons h632 (sk_cons h633 (sk_cons h634 (sk_cons h635 (sk_cons h636 (sk_cons h637 (sk_cons h638 (sk_cons h639 (sk_cons h640 (sk_cons h641 (sk_cons h642 (sk_cons h643 (sk_cons h644 (sk_cons h645 (sk_cons h646 (sk_cons h647 (sk_cons h648 (sk_cons h649 (sk_cons h650 (sk_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 3 7709611 11205064380 21 NB (by decide +kernel) rfl (by decide)
private def h652 : Good 2 273483031003 398736697988052 1869 NB :=
  chkN_sound [] (sk_nil) 2 273483031003 398736697988052 1869 NB (by decide +kernel) rfl (by decide)
private def h653 : Good 2 274361926657 400017436846686 1875 NB :=
  chkN_sound [] (sk_nil) 2 274361926657 400017436846686 1875 NB (by decide +kernel) rfl (by decide)
private def h654 : Good 2 275240822311 401298175705320 1881 NB :=
  chkN_sound [] (sk_nil) 2 275240822311 401298175705320 1881 NB (by decide +kernel) rfl (by decide)
private def h655 : Good 2 279635300581 407701869998490 1911 NB :=
  chkN_sound [] (sk_nil) 2 279635300581 407701869998490 1911 NB (by decide +kernel) rfl (by decide)
private def h656 : Good 2 281393091889 410263347715758 1923 NB :=
  chkN_sound [] (sk_nil) 2 281393091889 410263347715758 1923 NB (by decide +kernel) rfl (by decide)
private def h657 : Good 2 282271987543 411544086574392 1929 NB :=
  chkN_sound [] (sk_nil) 2 282271987543 411544086574392 1929 NB (by decide +kernel) rfl (by decide)
private def h658 : Good 2 283150883197 412824825433026 1935 NB :=
  chkN_sound [] (sk_nil) 2 283150883197 412824825433026 1935 NB (by decide +kernel) rfl (by decide)
private def h659 : Good 3 146482609 213456476439 21 NB :=
  chkN_sound [(2, 273483031003, 398736697988052, 1869), (2, 274361926657, 400017436846686, 1875), (2, 275240822311, 401298175705320, 1881), (2, 279635300581, 407701869998490, 1911), (2, 281393091889, 410263347715758, 1923), (2, 282271987543, 411544086574392, 1929), (2, 283150883197, 412824825433026, 1935)] (sk_cons h652 (sk_cons h653 (sk_cons h654 (sk_cons h655 (sk_cons h656 (sk_cons h657 (sk_cons h658 (sk_nil)))))))) 3 146482609 213456476439 21 NB (by decide +kernel) rfl (by decide)
private def h660 : Good 2 73924213727 107716524897816 91 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 73924213727 107716524897816 91 2671 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 73924213727 107716524897816 2671 NB (by decide +kernel) rfl (by decide)))
private def h661 : Good 2 95202740087 138534933968568 103 NB :=
  chkN_sound [] (sk_nil) 2 95202740087 138534933968568 103 NB (by decide +kernel) rfl (by decide)
private def h662 : Good 2 1017262883 1479068498160 111 NB :=
  chkN_sound [] (sk_nil) 2 1017262883 1479068498160 111 NB (by decide +kernel) rfl (by decide)
private def h663 : Good 2 1185251249 1721097888768 129 NB :=
  chkN_sound [] (sk_nil) 2 1185251249 1721097888768 129 NB (by decide +kernel) rfl (by decide)
private def h664 : Good 2 160158241607 232523013988008 133 NB :=
  chkN_sound [] (sk_nil) 2 160158241607 232523013988008 133 NB (by decide +kernel) rfl (by decide)
private def h665 : Good 2 1409235737 2043803742912 153 NB :=
  chkN_sound [] (sk_nil) 2 1409235737 2043803742912 153 NB (by decide +kernel) rfl (by decide)
private def h666 : Good 2 1465231859 2124480206448 159 NB :=
  chkN_sound [] (sk_nil) 2 1465231859 2124480206448 159 NB (by decide +kernel) rfl (by decide)
private def h667 : Good 3 9332687 13446077256 25 NB :=
  chkN_sound [(2, 73924213727, 107716524897816, 91), (2, 95202740087, 138534933968568, 103), (2, 1017262883, 1479068498160, 111), (2, 1185251249, 1721097888768, 129), (2, 160158241607, 232523013988008, 133), (2, 1409235737, 2043803742912, 153), (2, 1465231859, 2124480206448, 159)] (sk_cons h660 (sk_cons h661 (sk_cons h662 (sk_cons h663 (sk_cons h664 (sk_cons h665 (sk_cons h666 (sk_nil)))))))) 3 9332687 13446077256 25 NB (by decide +kernel) rfl (by decide)
private def h668 : Good 2 538132065107 783906304024800 111 NB :=
  chkN_sound [] (sk_nil) 2 538132065107 783906304024800 111 NB (by decide +kernel) rfl (by decide)
private def h669 : Good 2 626997910721 912181881047040 129 NB :=
  chkN_sound [] (sk_nil) 2 626997910721 912181881047040 129 NB (by decide +kernel) rfl (by decide)
private def h670 : Good 2 745485704873 1083215983743360 153 NB :=
  chkN_sound [] (sk_nil) 2 745485704873 1083215983743360 153 NB (by decide +kernel) rfl (by decide)
private def h671 : Good 3 4936991423 7126420945680 25 NB :=
  chkN_sound [(2, 538132065107, 783906304024800, 111), (2, 626997910721, 912181881047040, 129), (2, 745485704873, 1083215983743360, 153)] (sk_cons h668 (sk_cons h669 (sk_cons h670 (sk_nil)))) 3 4936991423 7126420945680 25 NB (by decide +kernel) rfl (by decide)
private def h672 : Good 3 113550802729 163908242003859 25 NB :=
  chkN_sound [] (sk_nil) 3 113550802729 163908242003859 25 NB (by decide +kernel) rfl (by decide)
private def h673 : Good 2 40961974781 59515699454370 61 NB :=
  chkN_sound [] (sk_nil) 2 40961974781 59515699454370 61 NB (by decide +kernel) rfl (by decide)
private def h674 : Good 2 788409167 1142916566760 69 NB :=
  chkN_sound [] (sk_nil) 2 788409167 1142916566760 69 NB (by decide +kernel) rfl (by decide)
private def h675 : Good 2 859012973 1243762146180 75 NB :=
  chkN_sound [] (sk_nil) 2 859012973 1243762146180 75 NB (by decide +kernel) rfl (by decide)
private def h676 : Good 2 929616779 1344607725600 81 NB :=
  chkN_sound [] (sk_nil) 2 929616779 1344607725600 81 NB (by decide +kernel) rfl (by decide)
private def h677 : Good 3 11767301 16807596570 31 NB :=
  chkN_sound [(2, 40961974781, 59515699454370, 61), (2, 788409167, 1142916566760, 69), (2, 859012973, 1243762146180, 75), (2, 929616779, 1344607725600, 81)] (sk_cons h673 (sk_cons h674 (sk_cons h675 (sk_cons h676 (sk_nil))))) 3 11767301 16807596570 31 NB (by decide +kernel) rfl (by decide)
private def h678 : Good 3 9896300141 14151996311940 31 NB :=
  chkN_sound [] (sk_nil) 3 9896300141 14151996311940 31 NB (by decide +kernel) rfl (by decide)
private def h679 : Good 3 286992704089 410408453299479 31 NB :=
  chkN_sound [] (sk_nil) 3 286992704089 410408453299479 31 NB (by decide +kernel) rfl (by decide)
private def h680 : Good 2 591205433 860548944384 49 NB :=
  chkN_sound [] (sk_nil) 2 591205433 860548944384 49 NB (by decide +kernel) rfl (by decide)
private def h681 : Good 2 27786655351 40463728489056 49 NB :=
  chkN_sound [] (sk_nil) 2 27786655351 40463728489056 49 NB (by decide +kernel) rfl (by decide)
private def h682 : Good 2 742151501 1075686180480 61 NB :=
  chkN_sound [] (sk_nil) 2 742151501 1075686180480 61 NB (by decide +kernel) rfl (by decide)
private def h683 : Good 2 43786938559 63483412751328 61 NB :=
  chkN_sound [] (sk_nil) 2 43786938559 63483412751328 61 NB (by decide +kernel) rfl (by decide)
private def h684 : Good 2 2583429374981 3745539280431360 61 NB :=
  chkN_sound [] (sk_nil) 2 2583429374981 3745539280431360 61 NB (by decide +kernel) rfl (by decide)
private def h685 : Good 2 842782213 1219111004544 69 NB :=
  chkN_sound [] (sk_nil) 2 842782213 1219111004544 69 NB (by decide +kernel) rfl (by decide)
private def h686 : Good 2 63409927399 91666390679904 73 NB :=
  chkN_sound [] (sk_nil) 2 63409927399 91666390679904 73 NB (by decide +kernel) rfl (by decide)
private def h687 : Good 2 918255247 1326679622592 75 NB :=
  chkN_sound [] (sk_nil) 2 918255247 1326679622592 75 NB (by decide +kernel) rfl (by decide)
private def h688 : Good 2 993728281 1434248240640 81 NB :=
  chkN_sound [] (sk_nil) 2 993728281 1434248240640 81 NB (by decide +kernel) rfl (by decide)
private def h689 : Good 2 86655621871 125012662274784 85 NB :=
  chkN_sound [] (sk_nil) 2 86655621871 125012662274784 85 NB (by decide +kernel) rfl (by decide)
private def h690 : Good 3 12578839 17928103008 33 NB :=
  chkN_sound [(2, 591205433, 860548944384, 49), (2, 27786655351, 40463728489056, 49), (2, 742151501, 1075686180480, 61), (2, 43786938559, 63483412751328, 61), (2, 2583429374981, 3745539280431360, 61), (2, 842782213, 1219111004544, 69), (2, 63409927399, 91666390679904, 73), (2, 918255247, 1326679622592, 75), (2, 993728281, 1434248240640, 81), (2, 86655621871, 125012662274784, 85)] (sk_cons h680 (sk_cons h681 (sk_cons h682 (sk_cons h683 (sk_cons h684 (sk_cons h685 (sk_cons h686 (sk_cons h687 (sk_cons h688 (sk_cons h689 (sk_nil))))))))))) 3 12578839 17928103008 33 NB (by decide +kernel) rfl (by decide)
private def h691 : Good 2 861386315881 1255640074676019 49 NB :=
  chkN_sound [] (sk_nil) 2 861386315881 1255640074676019 49 NB (by decide +kernel) rfl (by decide)
private def h692 : Good 3 389944009 556331446467 33 NB :=
  chkN_sound [(2, 861386315881, 1255640074676019, 49)] (sk_cons h691 (sk_nil)) 3 389944009 556331446467 33 NB (by decide +kernel) rfl (by decide)
private def h693 : Good 3 374736192649 534652448157795 33 NB :=
  chkN_sound [] (sk_nil) 3 374736192649 534652448157795 33 NB (by decide +kernel) rfl (by decide)
private def h694 : Good 2 25237614493 36682019260806 43 NB :=
  chkN_sound [] (sk_nil) 2 25237614493 36682019260806 43 NB (by decide +kernel) rfl (by decide)
private def h695 : Good 2 645578479 936743382168 45 NB :=
  chkN_sound [] (sk_nil) 2 645578479 936743382168 45 NB (by decide +kernel) rfl (by decide)
private def h696 : Good 2 27759874597 40301255055546 45 NB :=
  chkN_sound [] (sk_nil) 2 27759874597 40301255055546 45 NB (by decide +kernel) rfl (by decide)
private def h697 : Good 2 705632291 1021901871456 49 NB :=
  chkN_sound [] (sk_nil) 2 705632291 1021901871456 49 NB (by decide +kernel) rfl (by decide)
private def h698 : Good 2 52261829893 75386552642202 61 NB :=
  chkN_sound [] (sk_nil) 2 52261829893 75386552642202 61 NB (by decide +kernel) rfl (by decide)
private def h699 : Good 2 1005901351 1447694317896 69 NB :=
  chkN_sound [] (sk_nil) 2 1005901351 1447694317896 69 NB (by decide +kernel) rfl (by decide)
private def h700 : Good 3 15013453 21289622322 39 NB :=
  chkN_sound [(2, 25237614493, 36682019260806, 43), (2, 645578479, 936743382168, 45), (2, 27759874597, 40301255055546, 45), (2, 705632291, 1021901871456, 49), (2, 52261829893, 75386552642202, 61), (2, 1005901351, 1447694317896, 69)] (sk_cons h694 (sk_cons h695 (sk_cons h696 (sk_cons h697 (sk_cons h698 (sk_cons h699 (sk_nil))))))) 3 15013453 21289622322 39 NB (by decide +kernel) rfl (by decide)
private def h701 : Good 3 20553417157 29166782581140 39 NB :=
  chkN_sound [] (sk_nil) 3 20553417157 29166782581140 39 NB (by decide +kernel) rfl (by decide)
private def h702 : Good 3 760476434809 1079171515755399 39 NB :=
  chkN_sound [] (sk_nil) 3 760476434809 1079171515755399 39 NB (by decide +kernel) rfl (by decide)
private def h703 : Good 2 29330200627 42473917038828 45 NB :=
  chkN_sound [] (sk_nil) 2 29330200627 42473917038828 45 NB (by decide +kernel) rfl (by decide)
private def h704 : Good 3 682097689 965316296337 43 NB :=
  chkN_sound [(2, 29330200627, 42473917038828, 45)] (sk_cons h703 (sk_nil)) 3 682097689 965316296337 43 NB (by decide +kernel) rfl (by decide)
private def h705 : Good 3 1146606215209 1622720224777695 43 NB :=
  chkN_sound [] (sk_nil) 3 1146606215209 1622720224777695 43 NB (by decide +kernel) rfl (by decide)
private def h706 : Good 2 38542780003 55637626672452 49 NB :=
  chkN_sound [] (sk_nil) 2 38542780003 55637626672452 49 NB (by decide +kernel) rfl (by decide)
private def h707 : Good 3 17448067 24651141636 45 NB :=
  chkN_sound [(2, 38542780003, 55637626672452, 49)] (sk_cons h706 (sk_nil)) 3 17448067 24651141636 45 NB (by decide +kernel) rfl (by decide)
private def h708 : Good 3 750266881 1060559343567 45 NB :=
  chkN_sound [] (sk_nil) 3 750266881 1060559343567 45 NB (by decide +kernel) rfl (by decide)
private def h709 : Good 3 32261475883 45604612026600 45 NB :=
  chkN_sound [] (sk_nil) 3 32261475883 45604612026600 45 NB (by decide +kernel) rfl (by decide)
private def h710 : Good 3 19071143 26892154512 49 NB :=
  chkN_sound [] (sk_nil) 3 19071143 26892154512 49 NB (by decide +kernel) rfl (by decide)
private def h711 : Good 3 896343721 1264491515283 49 NB :=
  chkN_sound [] (sk_nil) 3 896343721 1264491515283 49 NB (by decide +kernel) rfl (by decide)
private def g_4_405769_560253219_17 : Good 4 405769 560253219 17 NB :=
  chkN_sound [(3, 7709611, 11205064380, 21), (3, 146482609, 213456476439, 21), (3, 9332687, 13446077256, 25), (3, 4936991423, 7126420945680, 25), (3, 113550802729, 163908242003859, 25), (3, 11767301, 16807596570, 31), (3, 9896300141, 14151996311940, 31), (3, 286992704089, 410408453299479, 31), (3, 12578839, 17928103008, 33), (3, 389944009, 556331446467, 33), (3, 374736192649, 534652448157795, 33), (3, 15013453, 21289622322, 39), (3, 20553417157, 29166782581140, 39), (3, 760476434809, 1079171515755399, 39), (3, 682097689, 965316296337, 43), (3, 1146606215209, 1622720224777695, 43), (3, 17448067, 24651141636, 45), (3, 750266881, 1060559343567, 45), (3, 32261475883, 45604612026600, 45), (3, 19071143, 26892154512, 49), (3, 896343721, 1264491515283, 49)] (sk_cons h651 (sk_cons h659 (sk_cons h667 (sk_cons h671 (sk_cons h672 (sk_cons h677 (sk_cons h678 (sk_cons h679 (sk_cons h690 (sk_cons h692 (sk_cons h693 (sk_cons h700 (sk_cons h701 (sk_cons h702 (sk_cons h704 (sk_cons h705 (sk_cons h707 (sk_cons h708 (sk_cons h709 (sk_cons h710 (sk_cons h711 (sk_nil)))))))))))))))))))))) 4 405769 560253219 17 NB (by decide +kernel) rfl (by decide)
private def h712 : Good 2 485990748607 708547898749240 375 NB :=
  chkN_sound [] (sk_nil) 2 485990748607 708547898749240 375 NB (by decide +kernel) rfl (by decide)
private def h713 : Good 2 499019991197 727493029731840 385 NB :=
  chkN_sound [] (sk_nil) 2 499019991197 727493029731840 385 NB (by decide +kernel) rfl (by decide)
private def h714 : Good 2 517260930823 754016213107480 399 NB :=
  chkN_sound [] (sk_nil) 2 517260930823 754016213107480 399 NB (by decide +kernel) rfl (by decide)
private def h715 : Good 2 522472627859 761594265500520 403 NB :=
  chkN_sound [] (sk_nil) 2 522472627859 761594265500520 403 NB (by decide +kernel) rfl (by decide)
private def h716 : Good 2 532896021931 776750370286600 411 NB :=
  chkN_sound [] (sk_nil) 2 532896021931 776750370286600 411 NB (by decide +kernel) rfl (by decide)
private def h717 : Good 2 548531113039 799484527465720 423 NB :=
  chkN_sound [] (sk_nil) 2 548531113039 799484527465720 423 NB (by decide +kernel) rfl (by decide)
private def h718 : Good 2 569377901183 829796737037880 439 NB :=
  chkN_sound [] (sk_nil) 2 569377901183 829796737037880 439 NB (by decide +kernel) rfl (by decide)
private def h719 : Good 2 571983749701 833585763234400 441 NB :=
  chkN_sound [] (sk_nil) 2 571983749701 833585763234400 441 NB (by decide +kernel) rfl (by decide)
private def h720 : Good 2 577195446737 841163815627440 445 NB :=
  chkN_sound [] (sk_nil) 2 577195446737 841163815627440 445 NB (by decide +kernel) rfl (by decide)
private def h721 : Good 2 585012992291 852530894217000 451 NB :=
  chkN_sound [] (sk_nil) 2 585012992291 852530894217000 451 NB (by decide +kernel) rfl (by decide)
private def h722 : Good 2 595436386363 867686999003080 459 NB :=
  chkN_sound [] (sk_nil) 2 595436386363 867686999003080 459 NB (by decide +kernel) rfl (by decide)
private def h723 : Good 2 603253931917 879054077592640 465 NB :=
  chkN_sound [] (sk_nil) 2 603253931917 879054077592640 465 NB (by decide +kernel) rfl (by decide)
private def h724 : Good 2 624100720061 909366287164800 481 NB :=
  chkN_sound [] (sk_nil) 2 624100720061 909366287164800 481 NB (by decide +kernel) rfl (by decide)
private def h725 : Good 2 634524114133 924522391950880 489 NB :=
  chkN_sound [] (sk_nil) 2 634524114133 924522391950880 489 NB (by decide +kernel) rfl (by decide)
private def h726 : Good 2 639735811169 932100444343920 493 NB :=
  chkN_sound [] (sk_nil) 2 639735811169 932100444343920 493 NB (by decide +kernel) rfl (by decide)
private def h727 : Good 2 650159205241 947256549130000 501 NB :=
  chkN_sound [] (sk_nil) 2 650159205241 947256549130000 501 NB (by decide +kernel) rfl (by decide)
private def h728 : Good 2 663188447831 966201680112600 511 NB :=
  chkN_sound [] (sk_nil) 2 663188447831 966201680112600 511 NB (by decide +kernel) rfl (by decide)
private def h729 : Good 2 678823538939 988935837291720 523 NB :=
  chkN_sound [] (sk_nil) 2 678823538939 988935837291720 523 NB (by decide +kernel) rfl (by decide)
private def h730 : Good 2 681429387457 992724863488240 525 NB :=
  chkN_sound [] (sk_nil) 2 681429387457 992724863488240 525 NB (by decide +kernel) rfl (by decide)
private def h731 : Good 2 686641084493 1000302915881280 529 NB :=
  chkN_sound [] (sk_nil) 2 686641084493 1000302915881280 529 NB (by decide +kernel) rfl (by decide)
private def h732 : Good 2 689246933011 1004091942077800 531 NB :=
  chkN_sound [] (sk_nil) 2 689246933011 1004091942077800 531 NB (by decide +kernel) rfl (by decide)
private def h733 : Good 2 704882024119 1026826099256920 543 NB :=
  chkN_sound [] (sk_nil) 2 704882024119 1026826099256920 543 NB (by decide +kernel) rfl (by decide)
private def h734 : Good 2 712699569673 1038193177846480 549 NB :=
  chkN_sound [] (sk_nil) 2 712699569673 1038193177846480 549 NB (by decide +kernel) rfl (by decide)
private def h735 : Good 2 717911266709 1045771230239520 553 NB :=
  chkN_sound [] (sk_nil) 2 717911266709 1045771230239520 553 NB (by decide +kernel) rfl (by decide)
private def h736 : Good 2 725728812263 1057138308829080 559 NB :=
  chkN_sound [] (sk_nil) 2 725728812263 1057138308829080 559 NB (by decide +kernel) rfl (by decide)
private def h737 : Good 2 733546357817 1068505387418640 565 NB :=
  chkN_sound [] (sk_nil) 2 733546357817 1068505387418640 565 NB (by decide +kernel) rfl (by decide)
private def h738 : Good 2 751787297443 1095028570794280 579 NB :=
  chkN_sound [] (sk_nil) 2 751787297443 1095028570794280 579 NB (by decide +kernel) rfl (by decide)
private def h739 : Good 2 767422388551 1117762727973400 591 NB :=
  chkN_sound [] (sk_nil) 2 767422388551 1117762727973400 591 NB (by decide +kernel) rfl (by decide)
private def h740 : Good 2 780451631141 1136707858956000 601 NB :=
  chkN_sound [] (sk_nil) 2 780451631141 1136707858956000 601 NB (by decide +kernel) rfl (by decide)
private def h741 : Good 2 798692570767 1163231042331640 615 NB :=
  chkN_sound [] (sk_nil) 2 798692570767 1163231042331640 615 NB (by decide +kernel) rfl (by decide)
private def h742 : Good 2 803904267803 1170809094724680 619 NB :=
  chkN_sound [] (sk_nil) 2 803904267803 1170809094724680 619 NB (by decide +kernel) rfl (by decide)
private def h743 : Good 2 806510116321 1174598120921200 621 NB :=
  chkN_sound [] (sk_nil) 2 806510116321 1174598120921200 621 NB (by decide +kernel) rfl (by decide)
private def h744 : Good 2 822145207429 1197332278100320 633 NB :=
  chkN_sound [] (sk_nil) 2 822145207429 1197332278100320 633 NB (by decide +kernel) rfl (by decide)
private def h745 : Good 2 835174450019 1216277409082920 643 NB :=
  chkN_sound [] (sk_nil) 2 835174450019 1216277409082920 643 NB (by decide +kernel) rfl (by decide)
private def h746 : Good 2 850809541127 1239011566262040 655 NB :=
  chkN_sound [] (sk_nil) 2 850809541127 1239011566262040 655 NB (by decide +kernel) rfl (by decide)
private def h747 : Good 2 858627086681 1250378644851600 661 NB :=
  chkN_sound [] (sk_nil) 2 858627086681 1250378644851600 661 NB (by decide +kernel) rfl (by decide)
private def h748 : Good 2 861232935199 1254167671048120 663 NB :=
  chkN_sound [] (sk_nil) 2 861232935199 1254167671048120 663 NB (by decide +kernel) rfl (by decide)
private def h749 : Good 2 869050480753 1265534749637680 669 NB :=
  chkN_sound [] (sk_nil) 2 869050480753 1265534749637680 669 NB (by decide +kernel) rfl (by decide)
private def h750 : Good 2 876868026307 1276901828227240 675 NB :=
  chkN_sound [] (sk_nil) 2 876868026307 1276901828227240 675 NB (by decide +kernel) rfl (by decide)
private def h751 : Good 2 882079723343 1284479880620280 679 NB :=
  chkN_sound [] (sk_nil) 2 882079723343 1284479880620280 679 NB (by decide +kernel) rfl (by decide)
private def h752 : Good 2 900320662969 1311003063995920 693 NB :=
  chkN_sound [] (sk_nil) 2 900320662969 1311003063995920 693 NB (by decide +kernel) rfl (by decide)
private def h753 : Good 2 908138208523 1322370142585480 699 NB :=
  chkN_sound [] (sk_nil) 2 908138208523 1322370142585480 699 NB (by decide +kernel) rfl (by decide)
private def h754 : Good 2 915955754077 1333737221175040 705 NB :=
  chkN_sound [] (sk_nil) 2 915955754077 1333737221175040 705 NB (by decide +kernel) rfl (by decide)
private def h755 : Good 2 923773299631 1345104299764600 711 NB :=
  chkN_sound [] (sk_nil) 2 923773299631 1345104299764600 711 NB (by decide +kernel) rfl (by decide)
private def h756 : Good 2 936802542221 1364049430747200 721 NB :=
  chkN_sound [] (sk_nil) 2 936802542221 1364049430747200 721 NB (by decide +kernel) rfl (by decide)
private def h757 : Good 2 952437633329 1386783587926320 733 NB :=
  chkN_sound [] (sk_nil) 2 952437633329 1386783587926320 733 NB (by decide +kernel) rfl (by decide)
private def h758 : Good 2 955043481847 1390572614122840 735 NB :=
  chkN_sound [] (sk_nil) 2 955043481847 1390572614122840 735 NB (by decide +kernel) rfl (by decide)
private def h759 : Good 2 962861027401 1401939692712400 741 NB :=
  chkN_sound [] (sk_nil) 2 962861027401 1401939692712400 741 NB (by decide +kernel) rfl (by decide)
private def h760 : Good 2 968072724437 1409517745105440 745 NB :=
  chkN_sound [] (sk_nil) 2 968072724437 1409517745105440 745 NB (by decide +kernel) rfl (by decide)
private def h761 : Good 2 978496118509 1424673849891520 753 NB :=
  chkN_sound [] (sk_nil) 2 978496118509 1424673849891520 753 NB (by decide +kernel) rfl (by decide)
private def h762 : Good 2 986313664063 1436040928481080 759 NB :=
  chkN_sound [] (sk_nil) 2 986313664063 1436040928481080 759 NB (by decide +kernel) rfl (by decide)
private def h763 : Good 2 991525361099 1443618980874120 763 NB :=
  chkN_sound [] (sk_nil) 2 991525361099 1443618980874120 763 NB (by decide +kernel) rfl (by decide)
private def h764 : Good 2 1007160452207 1466353138053240 775 NB :=
  chkN_sound [] (sk_nil) 2 1007160452207 1466353138053240 775 NB (by decide +kernel) rfl (by decide)
private def h765 : Good 2 1025401391833 1492876321428880 789 NB :=
  chkN_sound [] (sk_nil) 2 1025401391833 1492876321428880 789 NB (by decide +kernel) rfl (by decide)
private def h766 : Good 2 1041036482941 1515610478608000 801 NB :=
  chkN_sound [] (sk_nil) 2 1041036482941 1515610478608000 801 NB (by decide +kernel) rfl (by decide)
private def h767 : Good 2 1064489119603 1549711714376680 819 NB :=
  chkN_sound [] (sk_nil) 2 1064489119603 1549711714376680 819 NB (by decide +kernel) rfl (by decide)
private def h768 : Good 2 1069700816639 1557289766769720 823 NB :=
  chkN_sound [] (sk_nil) 2 1069700816639 1557289766769720 823 NB (by decide +kernel) rfl (by decide)
private def h769 : Good 2 1072306665157 1561078792966240 825 NB :=
  chkN_sound [] (sk_nil) 2 1072306665157 1561078792966240 825 NB (by decide +kernel) rfl (by decide)
private def h770 : Good 2 1077518362193 1568656845359280 829 NB :=
  chkN_sound [] (sk_nil) 2 1077518362193 1568656845359280 829 NB (by decide +kernel) rfl (by decide)
private def h771 : Good 2 1080124210711 1572445871555800 831 NB :=
  chkN_sound [] (sk_nil) 2 1080124210711 1572445871555800 831 NB (by decide +kernel) rfl (by decide)
private def h772 : Good 2 1095759301819 1595180028734920 843 NB :=
  chkN_sound [] (sk_nil) 2 1095759301819 1595180028734920 843 NB (by decide +kernel) rfl (by decide)
private def h773 : Good 2 1108788544409 1614125159717520 853 NB :=
  chkN_sound [] (sk_nil) 2 1108788544409 1614125159717520 853 NB (by decide +kernel) rfl (by decide)
private def h774 : Good 2 1119211938481 1629281264503600 861 NB :=
  chkN_sound [] (sk_nil) 2 1119211938481 1629281264503600 861 NB (by decide +kernel) rfl (by decide)
private def h775 : Good 2 1142664575143 1663382500272280 879 NB :=
  chkN_sound [] (sk_nil) 2 1142664575143 1663382500272280 879 NB (by decide +kernel) rfl (by decide)
private def h776 : Good 2 1155693817733 1682327631254880 889 NB :=
  chkN_sound [] (sk_nil) 2 1155693817733 1682327631254880 889 NB (by decide +kernel) rfl (by decide)
private def h777 : Good 2 1163511363287 1693694709844440 895 NB :=
  chkN_sound [] (sk_nil) 2 1163511363287 1693694709844440 895 NB (by decide +kernel) rfl (by decide)
private def h778 : Good 2 1171328908841 1705061788434000 901 NB :=
  chkN_sound [] (sk_nil) 2 1171328908841 1705061788434000 901 NB (by decide +kernel) rfl (by decide)
private def h779 : Good 2 1173934757359 1708850814630520 903 NB :=
  chkN_sound [] (sk_nil) 2 1173934757359 1708850814630520 903 NB (by decide +kernel) rfl (by decide)
private def h780 : Good 2 1181752302913 1720217893220080 909 NB :=
  chkN_sound [] (sk_nil) 2 1181752302913 1720217893220080 909 NB (by decide +kernel) rfl (by decide)
private def h781 : Good 2 1197387394021 1742952050399200 921 NB :=
  chkN_sound [] (sk_nil) 2 1197387394021 1742952050399200 921 NB (by decide +kernel) rfl (by decide)
private def h782 : Good 3 1302924259 1894513098260 21 NB :=
  chkN_sound [(2, 485990748607, 708547898749240, 375), (2, 499019991197, 727493029731840, 385), (2, 517260930823, 754016213107480, 399), (2, 522472627859, 761594265500520, 403), (2, 532896021931, 776750370286600, 411), (2, 548531113039, 799484527465720, 423), (2, 569377901183, 829796737037880, 439), (2, 571983749701, 833585763234400, 441), (2, 577195446737, 841163815627440, 445), (2, 585012992291, 852530894217000, 451), (2, 595436386363, 867686999003080, 459), (2, 603253931917, 879054077592640, 465), (2, 624100720061, 909366287164800, 481), (2, 634524114133, 924522391950880, 489), (2, 639735811169, 932100444343920, 493), (2, 650159205241, 947256549130000, 501), (2, 663188447831, 966201680112600, 511), (2, 678823538939, 988935837291720, 523), (2, 681429387457, 992724863488240, 525), (2, 686641084493, 1000302915881280, 529), (2, 689246933011, 1004091942077800, 531), (2, 704882024119, 1026826099256920, 543), (2, 712699569673, 1038193177846480, 549), (2, 717911266709, 1045771230239520, 553), (2, 725728812263, 1057138308829080, 559), (2, 733546357817, 1068505387418640, 565), (2, 751787297443, 1095028570794280, 579), (2, 767422388551, 1117762727973400, 591), (2, 780451631141, 1136707858956000, 601), (2, 798692570767, 1163231042331640, 615), (2, 803904267803, 1170809094724680, 619), (2, 806510116321, 1174598120921200, 621), (2, 822145207429, 1197332278100320, 633), (2, 835174450019, 1216277409082920, 643), (2, 850809541127, 1239011566262040, 655), (2, 858627086681, 1250378644851600, 661), (2, 861232935199, 1254167671048120, 663), (2, 869050480753, 1265534749637680, 669), (2, 876868026307, 1276901828227240, 675), (2, 882079723343, 1284479880620280, 679), (2, 900320662969, 1311003063995920, 693), (2, 908138208523, 1322370142585480, 699), (2, 915955754077, 1333737221175040, 705), (2, 923773299631, 1345104299764600, 711), (2, 936802542221, 1364049430747200, 721), (2, 952437633329, 1386783587926320, 733), (2, 955043481847, 1390572614122840, 735), (2, 962861027401, 1401939692712400, 741), (2, 968072724437, 1409517745105440, 745), (2, 978496118509, 1424673849891520, 753), (2, 986313664063, 1436040928481080, 759), (2, 991525361099, 1443618980874120, 763), (2, 1007160452207, 1466353138053240, 775), (2, 1025401391833, 1492876321428880, 789), (2, 1041036482941, 1515610478608000, 801), (2, 1064489119603, 1549711714376680, 819), (2, 1069700816639, 1557289766769720, 823), (2, 1072306665157, 1561078792966240, 825), (2, 1077518362193, 1568656845359280, 829), (2, 1080124210711, 1572445871555800, 831), (2, 1095759301819, 1595180028734920, 843), (2, 1108788544409, 1614125159717520, 853), (2, 1119211938481, 1629281264503600, 861), (2, 1142664575143, 1663382500272280, 879), (2, 1155693817733, 1682327631254880, 889), (2, 1163511363287, 1693694709844440, 895), (2, 1171328908841, 1705061788434000, 901), (2, 1173934757359, 1708850814630520, 903), (2, 1181752302913, 1720217893220080, 909), (2, 1197387394021, 1742952050399200, 921)] (sk_cons h712 (sk_cons h713 (sk_cons h714 (sk_cons h715 (sk_cons h716 (sk_cons h717 (sk_cons h718 (sk_cons h719 (sk_cons h720 (sk_cons h721 (sk_cons h722 (sk_cons h723 (sk_cons h724 (sk_cons h725 (sk_cons h726 (sk_cons h727 (sk_cons h728 (sk_cons h729 (sk_cons h730 (sk_cons h731 (sk_cons h732 (sk_cons h733 (sk_cons h734 (sk_cons h735 (sk_cons h736 (sk_cons h737 (sk_cons h738 (sk_cons h739 (sk_cons h740 (sk_cons h741 (sk_cons h742 (sk_cons h743 (sk_cons h744 (sk_cons h745 (sk_cons h746 (sk_cons h747 (sk_cons h748 (sk_cons h749 (sk_cons h750 (sk_cons h751 (sk_cons h752 (sk_cons h753 (sk_cons h754 (sk_cons h755 (sk_cons h756 (sk_cons h757 (sk_cons h758 (sk_cons h759 (sk_cons h760 (sk_cons h761 (sk_cons h762 (sk_cons h763 (sk_cons h764 (sk_cons h765 (sk_cons h766 (sk_cons h767 (sk_cons h768 (sk_cons h769 (sk_cons h770 (sk_cons h771 (sk_cons h772 (sk_cons h773 (sk_cons h774 (sk_cons h775 (sk_cons h776 (sk_cons h777 (sk_cons h778 (sk_cons h779 (sk_cons h780 (sk_cons h781 (sk_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 3 1302924259 1894513098260 21 NB (by decide +kernel) rfl (by decide)
private def h783 : Good 2 159299634403 231888403227024 103 NB :=
  chkN_sound [] (sk_nil) 2 159299634403 231888403227024 103 NB (by decide +kernel) rfl (by decide)
private def h784 : Good 2 171917427227 250075728970320 111 NB :=
  chkN_sound [] (sk_nil) 2 171917427227 250075728970320 111 NB (by decide +kernel) rfl (by decide)
private def h785 : Good 2 178226323639 259169391841968 115 NB :=
  chkN_sound [] (sk_nil) 2 178226323639 259169391841968 115 NB (by decide +kernel) rfl (by decide)
private def h786 : Good 2 200307461081 290997211892736 129 NB :=
  chkN_sound [] (sk_nil) 2 200307461081 290997211892736 129 NB (by decide +kernel) rfl (by decide)
private def h787 : Good 2 206616357493 300090874764384 133 NB :=
  chkN_sound [] (sk_nil) 2 206616357493 300090874764384 133 NB (by decide +kernel) rfl (by decide)
private def h788 : Good 2 235006391347 341012357686800 151 NB :=
  chkN_sound [] (sk_nil) 2 235006391347 341012357686800 151 NB (by decide +kernel) rfl (by decide)
private def h789 : Good 2 238160839553 345559189122624 153 NB :=
  chkN_sound [] (sk_nil) 2 238160839553 345559189122624 153 NB (by decide +kernel) rfl (by decide)
private def h790 : Good 2 247624184171 359199683430096 159 NB :=
  chkN_sound [] (sk_nil) 2 247624184171 359199683430096 159 NB (by decide +kernel) rfl (by decide)
private def h791 : Good 2 257087528789 372840177737568 165 NB :=
  chkN_sound [] (sk_nil) 2 257087528789 372840177737568 165 NB (by decide +kernel) rfl (by decide)
private def h792 : Good 3 1577224103 2273415717912 25 NB :=
  chkN_sound [(2, 159299634403, 231888403227024, 103), (2, 171917427227, 250075728970320, 111), (2, 178226323639, 259169391841968, 115), (2, 200307461081, 290997211892736, 129), (2, 206616357493, 300090874764384, 133), (2, 235006391347, 341012357686800, 151), (2, 238160839553, 345559189122624, 153), (2, 247624184171, 359199683430096, 159), (2, 257087528789, 372840177737568, 165)] (sk_cons h783 (sk_cons h784 (sk_cons h785 (sk_cons h786 (sk_cons h787 (sk_cons h788 (sk_cons h789 (sk_cons h790 (sk_cons h791 (sk_nil)))))))))) 3 1577224103 2273415717912 25 NB (by decide +kernel) rfl (by decide)
private def h793 : Good 2 117331758271 170506178843400 61 NB :=
  chkN_sound [] (sk_nil) 2 117331758271 170506178843400 61 NB (by decide +kernel) rfl (by decide)
private def h794 : Good 2 6922573737989 10062706321407990 61 NB :=
  chkN_sound [] (sk_nil) 2 6922573737989 10062706321407990 61 NB (by decide +kernel) rfl (by decide)
private def h795 : Good 2 121309106009 176189718138180 63 NB :=
  chkN_sound [] (sk_nil) 2 121309106009 176189718138180 63 NB (by decide +kernel) rfl (by decide)
private def h796 : Good 2 133241149223 193240336022520 69 NB :=
  chkN_sound [] (sk_nil) 2 133241149223 193240336022520 69 NB (by decide +kernel) rfl (by decide)
private def h797 : Good 2 10024904973629 14529968207105070 73 NB :=
  chkN_sound [] (sk_nil) 2 10024904973629 14529968207105070 73 NB (by decide +kernel) rfl (by decide)
private def h798 : Good 2 145173192437 210290953906860 75 NB :=
  chkN_sound [] (sk_nil) 2 145173192437 210290953906860 75 NB (by decide +kernel) rfl (by decide)
private def h799 : Good 2 157105235651 227341571791200 81 NB :=
  chkN_sound [] (sk_nil) 2 157105235651 227341571791200 81 NB (by decide +kernel) rfl (by decide)
private def h800 : Good 3 1988673869 2841769647390 31 NB :=
  chkN_sound [(2, 117331758271, 170506178843400, 61), (2, 6922573737989, 10062706321407990, 61), (2, 121309106009, 176189718138180, 63), (2, 133241149223, 193240336022520, 69), (2, 10024904973629, 14529968207105070, 73), (2, 145173192437, 210290953906860, 75), (2, 157105235651, 227341571791200, 81)] (sk_cons h793 (sk_cons h794 (sk_cons h795 (sk_cons h796 (sk_cons h797 (sk_cons h798 (sk_cons h799 (sk_nil)))))))) 3 1988673869 2841769647390 31 NB (by decide +kernel) rfl (by decide)
private def h801 : Good 2 99913718177 145498605946368 49 NB :=
  chkN_sound [] (sk_nil) 2 99913718177 145498605946368 49 NB (by decide +kernel) rfl (by decide)
private def h802 : Good 2 4695944754319 6841465700436512 49 NB :=
  chkN_sound [] (sk_nil) 2 4695944754319 6841465700436512 49 NB (by decide +kernel) rfl (by decide)
private def h803 : Good 2 125423603669 181873257432960 61 NB :=
  chkN_sound [] (sk_nil) 2 125423603669 181873257432960 61 NB (by decide +kernel) rfl (by decide)
private def h804 : Good 2 7399992616471 10733553409501856 61 NB :=
  chkN_sound [] (sk_nil) 2 7399992616471 10733553409501856 61 NB (by decide +kernel) rfl (by decide)
private def h805 : Good 2 142430193997 206123025090688 69 NB :=
  chkN_sound [] (sk_nil) 2 142430193997 206123025090688 69 NB (by decide +kernel) rfl (by decide)
private def h806 : Good 2 10716277730431 15498632754245408 73 NB :=
  chkN_sound [] (sk_nil) 2 10716277730431 15498632754245408 73 NB (by decide +kernel) rfl (by decide)
private def h807 : Good 2 155185136743 224310350833984 75 NB :=
  chkN_sound [] (sk_nil) 2 155185136743 224310350833984 75 NB (by decide +kernel) rfl (by decide)
private def h808 : Good 2 167940079489 242497676577280 81 NB :=
  chkN_sound [] (sk_nil) 2 167940079489 242497676577280 81 NB (by decide +kernel) rfl (by decide)
private def h809 : Good 3 2125823791 3031220957216 33 NB :=
  chkN_sound [(2, 99913718177, 145498605946368, 49), (2, 4695944754319, 6841465700436512, 49), (2, 125423603669, 181873257432960, 61), (2, 7399992616471, 10733553409501856, 61), (2, 142430193997, 206123025090688, 69), (2, 10716277730431, 15498632754245408, 73), (2, 155185136743, 224310350833984, 75), (2, 167940079489, 242497676577280, 81)] (sk_cons h801 (sk_cons h802 (sk_cons h803 (sk_cons h804 (sk_cons h805 (sk_cons h806 (sk_cons h807 (sk_cons h808 (sk_nil))))))))) 3 2125823791 3031220957216 33 NB (by decide +kernel) rfl (by decide)
private def h810 : Good 3 65900537521 94062575328609 33 NB :=
  chkN_sound [] (sk_nil) 3 65900537521 94062575328609 33 NB (by decide +kernel) rfl (by decide)
private def h811 : Good 2 4265156849317 6202067529773762 43 NB :=
  chkN_sound [] (sk_nil) 2 4265156849317 6202067529773762 43 NB (by decide +kernel) rfl (by decide)
private def h812 : Good 2 109102762951 158381295014536 45 NB :=
  chkN_sound [] (sk_nil) 2 109102762951 158381295014536 45 NB (by decide +kernel) rfl (by decide)
private def h813 : Good 2 4691418806893 6813995260511742 45 NB :=
  chkN_sound [] (sk_nil) 2 4691418806893 6813995260511742 45 NB (by decide +kernel) rfl (by decide)
private def h814 : Good 2 119251857179 172779594561312 49 NB :=
  chkN_sound [] (sk_nil) 2 119251857179 172779594561312 49 NB (by decide +kernel) rfl (by decide)
private def h815 : Good 2 154773686977 223173642975028 63 NB :=
  chkN_sound [] (sk_nil) 2 154773686977 223173642975028 63 NB (by decide +kernel) rfl (by decide)
private def h816 : Good 3 2537273557 3599574886694 39 NB :=
  chkN_sound [(2, 4265156849317, 6202067529773762, 43), (2, 109102762951, 158381295014536, 45), (2, 4691418806893, 6813995260511742, 45), (2, 119251857179, 172779594561312, 49), (2, 154773686977, 223173642975028, 63)] (sk_cons h811 (sk_cons h812 (sk_cons h813 (sk_cons h814 (sk_cons h815 (sk_nil)))))) 3 2537273557 3599574886694 39 NB (by decide +kernel) rfl (by decide)
private def h817 : Good 3 115274509441 163212303415099 43 NB :=
  chkN_sound [] (sk_nil) 3 115274509441 163212303415099 43 NB (by decide +kernel) rfl (by decide)
private def h818 : Good 2 138589996181 200060583176256 49 NB :=
  chkN_sound [] (sk_nil) 2 138589996181 200060583176256 49 NB (by decide +kernel) rfl (by decide)
private def h819 : Good 3 2948723323 4167928816172 45 NB :=
  chkN_sound [(2, 138589996181, 200060583176256, 49)] (sk_cons h818 (sk_nil)) 3 2948723323 4167928816172 45 NB (by decide +kernel) rfl (by decide)
private def h820 : Good 3 126795102889 179315664750309 45 NB :=
  chkN_sound [] (sk_nil) 3 126795102889 179315664750309 45 NB (by decide +kernel) rfl (by decide)
private def h821 : Good 3 3223023167 4546831435824 49 NB :=
  chkN_sound [] (sk_nil) 3 3223023167 4546831435824 49 NB (by decide +kernel) rfl (by decide)
private def g_4_68574961_94725654913_17 : Good 4 68574961 94725654913 17 NB :=
  chkN_sound [(3, 1302924259, 1894513098260, 21), (3, 1577224103, 2273415717912, 25), (3, 1988673869, 2841769647390, 31), (3, 2125823791, 3031220957216, 33), (3, 65900537521, 94062575328609, 33), (3, 2537273557, 3599574886694, 39), (3, 115274509441, 163212303415099, 43), (3, 2948723323, 4167928816172, 45), (3, 126795102889, 179315664750309, 45), (3, 3223023167, 4546831435824, 49)] (sk_cons h782 (sk_cons h792 (sk_cons h800 (sk_cons h809 (sk_cons h810 (sk_cons h816 (sk_cons h817 (sk_cons h819 (sk_cons h820 (sk_cons h821 (sk_nil))))))))))) 4 68574961 94725654913 17 NB (by decide +kernel) rfl (by decide)
private def h822 : Good 3 336085883861 480260356235970 31 NB :=
  chkN_sound [] (sk_nil) 3 336085883861 480260356235970 31 NB (by decide +kernel) rfl (by decide)
private def h823 : Good 3 359264220679 512277713318368 33 NB :=
  chkN_sound [] (sk_nil) 3 359264220679 512277713318368 33 NB (by decide +kernel) rfl (by decide)
private def h824 : Good 3 428799231133 608329784565562 39 NB :=
  chkN_sound [] (sk_nil) 3 428799231133 608329784565562 39 NB (by decide +kernel) rfl (by decide)
private def g_4_11589168409_16008678541199_17 : Good 4 11589168409 16008678541199 17 NB :=
  chkN_sound [(3, 336085883861, 480260356235970, 31), (3, 359264220679, 512277713318368, 33), (3, 428799231133, 608329784565562, 39)] (sk_cons h822 (sk_cons h823 (sk_cons h824 (sk_nil)))) 4 11589168409 16008678541199 17 NB (by decide +kernel) rfl (by decide)
private def g_4_1958569461121_2705466716323533_17 : Good 4 1958569461121 2705466716323533 17 NB :=
  chkN_sound [] (sk_nil) 4 1958569461121 2705466716323533 17 NB (by decide +kernel) rfl (by decide)
private def h825 : Good 2 194506587457 283260545595648 49 NB :=
  chkN_sound [] (sk_nil) 2 194506587457 283260545595648 49 NB (by decide +kernel) rfl (by decide)
private def h826 : Good 3 88051873 125503121664 33 NB :=
  chkN_sound [(2, 194506587457, 283260545595648, 49)] (sk_cons h825 (sk_nil)) 3 88051873 125503121664 33 NB (by decide +kernel) rfl (by decide)
private def h827 : Good 3 105094171 149034956976 39 NB :=
  chkN_sound [] (sk_nil) 3 105094171 149034956976 39 NB (by decide +kernel) rfl (by decide)
private def g_4_2840383_3921972552_17 : Good 4 2840383 3921972552 17 NB :=
  chkN_sound [(3, 88051873, 125503121664, 33), (3, 105094171, 149034956976, 39)] (sk_cons h826 (sk_cons h827 (sk_nil))) 4 2840383 3921972552 17 NB (by decide +kernel) rfl (by decide)
private def h828 : Good 2 1203421990589 1750619383666560 111 NB :=
  chkN_sound [] (sk_nil) 2 1203421990589 1750619383666560 111 NB (by decide +kernel) rfl (by decide)
private def h829 : Good 3 11040568721 15914721669696 25 NB :=
  chkN_sound [(2, 1203421990589, 1750619383666560, 111)] (sk_cons h828 (sk_nil)) 3 11040568721 15914721669696 25 NB (by decide +kernel) rfl (by decide)
private def h830 : Good 3 13920717083 19893402087120 31 NB :=
  chkN_sound [] (sk_nil) 3 13920717083 19893402087120 31 NB (by decide +kernel) rfl (by decide)
private def h831 : Good 2 699396027239 1018542186860544 49 NB :=
  chkN_sound [] (sk_nil) 2 699396027239 1018542186860544 49 NB (by decide +kernel) rfl (by decide)
private def h832 : Good 3 14880766537 21219628892928 33 NB :=
  chkN_sound [(2, 699396027239, 1018542186860544, 49)] (sk_cons h831 (sk_nil)) 3 14880766537 21219628892928 33 NB (by decide +kernel) rfl (by decide)
private def h833 : Good 3 17760914899 25198309310352 39 NB :=
  chkN_sound [] (sk_nil) 3 17760914899 25198309310352 39 NB (by decide +kernel) rfl (by decide)
private def h834 : Good 3 806921566087 1142544393203592 43 NB :=
  chkN_sound [] (sk_nil) 3 806921566087 1142544393203592 43 NB (by decide +kernel) rfl (by decide)
private def g_4_480024727_663113402904_17 : Good 4 480024727 663113402904 17 NB :=
  chkN_sound [(3, 11040568721, 15914721669696, 25), (3, 13920717083, 19893402087120, 31), (3, 14880766537, 21219628892928, 33), (3, 17760914899, 25198309310352, 39), (3, 806921566087, 1142544393203592, 43)] (sk_cons h829 (sk_cons h830 (sk_cons h832 (sk_cons h833 (sk_cons h834 (sk_nil)))))) 4 480024727 663113402904 17 NB (by decide +kernel) rfl (by decide)
private def g_4_81124178863_112066465132392_17 : Good 4 81124178863 112066465132392 17 NB :=
  chkN_sound [] (sk_nil) 4 81124178863 112066465132392 17 NB (by decide +kernel) rfl (by decide)
private def h835 : Good 2 125042180809 182294612343120 333 NB :=
  chkN_sound [] (sk_nil) 2 125042180809 182294612343120 333 NB (by decide +kernel) rfl (by decide)
private def h836 : Good 2 131086515833 191079894865680 349 NB :=
  chkN_sound [] (sk_nil) 2 131086515833 191079894865680 349 NB (by decide +kernel) rfl (by decide)
private def h837 : Good 2 133353141467 194374375811640 355 NB :=
  chkN_sound [] (sk_nil) 2 133353141467 194374375811640 355 NB (by decide +kernel) rfl (by decide)
private def h838 : Good 2 136375308979 198767017072920 363 NB :=
  chkN_sound [] (sk_nil) 2 136375308979 198767017072920 363 NB (by decide +kernel) rfl (by decide)
private def h839 : Good 2 138641934613 202061498018880 369 NB :=
  chkN_sound [] (sk_nil) 2 138641934613 202061498018880 369 NB (by decide +kernel) rfl (by decide)
private def h840 : Good 2 140908560247 205355978964840 375 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 140908560247 205355978964840 375 3049 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 140908560247 205355978964840 3049 NB (by decide +kernel) rfl (by decide)))
private def h841 : Good 2 144686269637 210846780541440 385 NB :=
  chkN_sound [] (sk_nil) 2 144686269637 210846780541440 385 NB (by decide +kernel) rfl (by decide)
private def h842 : Good 2 149975062783 218533902748680 399 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 149975062783 218533902748680 399 2683 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 149975062783 218533902748680 2683 NB (by decide +kernel) rfl (by decide)))
private def h843 : Good 2 151486146539 220730223379320 403 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 151486146539 220730223379320 403 2971 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 151486146539 220730223379320 2971 NB (by decide +kernel) rfl (by decide)))
private def h844 : Good 2 154508314051 225122864640600 411 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 154508314051 225122864640600 411 2555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 154508314051 225122864640600 2555 NB (by decide +kernel) rfl (by decide)))
private def h845 : Good 2 159041565319 231711826532520 423 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 159041565319 231711826532520 423 2377 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 159041565319 231711826532520 2377 NB (by decide +kernel) rfl (by decide)))
private def h846 : Good 2 165085900343 240497109055080 439 NB :=
  chkN_sound [] (sk_nil) 2 165085900343 240497109055080 439 NB (by decide +kernel) rfl (by decide)
private def h847 : Good 2 165841442221 241595269370400 441 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 165841442221 241595269370400 441 2237 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 165841442221 241595269370400 2237 NB (by decide +kernel) rfl (by decide)))
private def h848 : Good 2 167352525977 243791590001040 445 NB :=
  chkN_sound [] (sk_nil) 2 167352525977 243791590001040 445 NB (by decide +kernel) rfl (by decide)
private def h849 : Good 2 172641319123 251478712208280 459 NB :=
  (good_split (chkN_sound [] (sk_nil) 2 172641319123 251478712208280 459 2143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] (sk_nil) 2 172641319123 251478712208280 2143 NB (by decide +kernel) rfl (by decide)))
private def h850 : Good 2 174907944757 254773193154240 465 NB :=
  chkN_sound [] (sk_nil) 2 174907944757 254773193154240 465 NB (by decide +kernel) rfl (by decide)
private def h851 : Good 2 180952279781 263558475676800 481 NB :=
  chkN_sound [] (sk_nil) 2 180952279781 263558475676800 481 NB (by decide +kernel) rfl (by decide)
private def h852 : Good 2 183974447293 267951116938080 489 NB :=
  chkN_sound [] (sk_nil) 2 183974447293 267951116938080 489 NB (by decide +kernel) rfl (by decide)
private def h853 : Good 2 185485531049 270147437568720 493 NB :=
  chkN_sound [] (sk_nil) 2 185485531049 270147437568720 493 NB (by decide +kernel) rfl (by decide)
private def h854 : Good 2 188507698561 274540078830000 501 NB :=
  chkN_sound [] (sk_nil) 2 188507698561 274540078830000 501 NB (by decide +kernel) rfl (by decide)
private def h855 : Good 2 192285407951 280030880406600 511 NB :=
  chkN_sound [] (sk_nil) 2 192285407951 280030880406600 511 NB (by decide +kernel) rfl (by decide)
private def h856 : Good 2 197574201097 287718002613840 525 NB :=
  chkN_sound [] (sk_nil) 2 197574201097 287718002613840 525 NB (by decide +kernel) rfl (by decide)
private def h857 : Good 2 199085284853 289914323244480 529 NB :=
  chkN_sound [] (sk_nil) 2 199085284853 289914323244480 529 NB (by decide +kernel) rfl (by decide)
private def h858 : Good 2 199840826731 291012483559800 531 NB :=
  chkN_sound [] (sk_nil) 2 199840826731 291012483559800 531 NB (by decide +kernel) rfl (by decide)
private def h859 : Good 2 204374077999 297601445451720 543 NB :=
  chkN_sound [] (sk_nil) 2 204374077999 297601445451720 543 NB (by decide +kernel) rfl (by decide)
private def h860 : Good 2 206640703633 300895926397680 549 NB :=
  chkN_sound [] (sk_nil) 2 206640703633 300895926397680 549 NB (by decide +kernel) rfl (by decide)
private def h861 : Good 2 212685038657 309681208920240 565 NB :=
  chkN_sound [] (sk_nil) 2 212685038657 309681208920240 565 NB (by decide +kernel) rfl (by decide)
private def h862 : Good 2 217973831803 317368331127480 579 NB :=
  chkN_sound [] (sk_nil) 2 217973831803 317368331127480 579 NB (by decide +kernel) rfl (by decide)
private def h863 : Good 2 222507083071 323957293019400 591 NB :=
  chkN_sound [] (sk_nil) 2 222507083071 323957293019400 591 NB (by decide +kernel) rfl (by decide)
private def h864 : Good 2 226284792461 329448094596000 601 NB :=
  chkN_sound [] (sk_nil) 2 226284792461 329448094596000 601 NB (by decide +kernel) rfl (by decide)
private def h865 : Good 2 231573585607 337135216803240 615 NB :=
  chkN_sound [] (sk_nil) 2 231573585607 337135216803240 615 NB (by decide +kernel) rfl (by decide)
private def h866 : Good 2 233084669363 339331537433880 619 NB :=
  chkN_sound [] (sk_nil) 2 233084669363 339331537433880 619 NB (by decide +kernel) rfl (by decide)
private def h867 : Good 2 233840211241 340429697749200 621 NB :=
  chkN_sound [] (sk_nil) 2 233840211241 340429697749200 621 NB (by decide +kernel) rfl (by decide)
private def h868 : Good 2 238373462509 347018659641120 633 NB :=
  chkN_sound [] (sk_nil) 2 238373462509 347018659641120 633 NB (by decide +kernel) rfl (by decide)
private def h869 : Good 2 242151171899 352509461217720 643 NB :=
  chkN_sound [] (sk_nil) 2 242151171899 352509461217720 643 NB (by decide +kernel) rfl (by decide)
private def h870 : Good 2 246684423167 359098423109640 655 NB :=
  chkN_sound [] (sk_nil) 2 246684423167 359098423109640 655 NB (by decide +kernel) rfl (by decide)
private def h871 : Good 2 248951048801 362392904055600 661 NB :=
  chkN_sound [] (sk_nil) 2 248951048801 362392904055600 661 NB (by decide +kernel) rfl (by decide)
private def h872 : Good 2 249706590679 363491064370920 663 NB :=
  chkN_sound [] (sk_nil) 2 249706590679 363491064370920 663 NB (by decide +kernel) rfl (by decide)
private def h873 : Good 2 254239841947 370080026262840 675 NB :=
  chkN_sound [] (sk_nil) 2 254239841947 370080026262840 675 NB (by decide +kernel) rfl (by decide)
private def h874 : Good 2 255750925703 372276346893480 679 NB :=
  chkN_sound [] (sk_nil) 2 255750925703 372276346893480 679 NB (by decide +kernel) rfl (by decide)
private def h875 : Good 2 261039718849 379963469100720 693 NB :=
  chkN_sound [] (sk_nil) 2 261039718849 379963469100720 693 NB (by decide +kernel) rfl (by decide)
private def h876 : Good 2 263306344483 383257950046680 699 NB :=
  chkN_sound [] (sk_nil) 2 263306344483 383257950046680 699 NB (by decide +kernel) rfl (by decide)
private def h877 : Good 2 265572970117 386552430992640 705 NB :=
  chkN_sound [] (sk_nil) 2 265572970117 386552430992640 705 NB (by decide +kernel) rfl (by decide)
private def h878 : Good 2 267839595751 389846911938600 711 NB :=
  chkN_sound [] (sk_nil) 2 267839595751 389846911938600 711 NB (by decide +kernel) rfl (by decide)
private def h879 : Good 2 276150556409 401926675407120 733 NB :=
  chkN_sound [] (sk_nil) 2 276150556409 401926675407120 733 NB (by decide +kernel) rfl (by decide)
private def h880 : Good 2 276906098287 403024835722440 735 NB :=
  chkN_sound [] (sk_nil) 2 276906098287 403024835722440 735 NB (by decide +kernel) rfl (by decide)
private def h881 : Good 2 279172723921 406319316668400 741 NB :=
  chkN_sound [] (sk_nil) 2 279172723921 406319316668400 741 NB (by decide +kernel) rfl (by decide)
private def h882 : Good 2 280683807677 408515637299040 745 NB :=
  chkN_sound [] (sk_nil) 2 280683807677 408515637299040 745 NB (by decide +kernel) rfl (by decide)
private def h883 : Good 2 283705975189 412908278560320 753 NB :=
  chkN_sound [] (sk_nil) 2 283705975189 412908278560320 753 NB (by decide +kernel) rfl (by decide)
private def h884 : Good 2 285972600823 416202759506280 759 NB :=
  chkN_sound [] (sk_nil) 2 285972600823 416202759506280 759 NB (by decide +kernel) rfl (by decide)
private def h885 : Good 2 287483684579 418399080136920 763 NB :=
  chkN_sound [] (sk_nil) 2 287483684579 418399080136920 763 NB (by decide +kernel) rfl (by decide)
private def h886 : Good 2 297305728993 432675164236080 789 NB :=
  chkN_sound [] (sk_nil) 2 297305728993 432675164236080 789 NB (by decide +kernel) rfl (by decide)
private def h887 : Good 2 301838980261 439264126128000 801 NB :=
  chkN_sound [] (sk_nil) 2 301838980261 439264126128000 801 NB (by decide +kernel) rfl (by decide)
private def h888 : Good 2 308638857163 449147568965880 819 NB :=
  chkN_sound [] (sk_nil) 2 308638857163 449147568965880 819 NB (by decide +kernel) rfl (by decide)
private def h889 : Good 2 310149940919 451343889596520 823 NB :=
  chkN_sound [] (sk_nil) 2 310149940919 451343889596520 823 NB (by decide +kernel) rfl (by decide)
private def h890 : Good 2 310905482797 452442049911840 825 NB :=
  chkN_sound [] (sk_nil) 2 310905482797 452442049911840 825 NB (by decide +kernel) rfl (by decide)
private def h891 : Good 2 313172108431 455736530857800 831 NB :=
  chkN_sound [] (sk_nil) 2 313172108431 455736530857800 831 NB (by decide +kernel) rfl (by decide)
private def h892 : Good 2 324505236601 472208935587600 861 NB :=
  chkN_sound [] (sk_nil) 2 324505236601 472208935587600 861 NB (by decide +kernel) rfl (by decide)
private def h893 : Good 3 377770939 549080157660 21 NB :=
  chkN_sound [(2, 125042180809, 182294612343120, 333), (2, 131086515833, 191079894865680, 349), (2, 133353141467, 194374375811640, 355), (2, 136375308979, 198767017072920, 363), (2, 138641934613, 202061498018880, 369), (2, 140908560247, 205355978964840, 375), (2, 144686269637, 210846780541440, 385), (2, 149975062783, 218533902748680, 399), (2, 151486146539, 220730223379320, 403), (2, 154508314051, 225122864640600, 411), (2, 159041565319, 231711826532520, 423), (2, 165085900343, 240497109055080, 439), (2, 165841442221, 241595269370400, 441), (2, 167352525977, 243791590001040, 445), (2, 172641319123, 251478712208280, 459), (2, 174907944757, 254773193154240, 465), (2, 180952279781, 263558475676800, 481), (2, 183974447293, 267951116938080, 489), (2, 185485531049, 270147437568720, 493), (2, 188507698561, 274540078830000, 501), (2, 192285407951, 280030880406600, 511), (2, 197574201097, 287718002613840, 525), (2, 199085284853, 289914323244480, 529), (2, 199840826731, 291012483559800, 531), (2, 204374077999, 297601445451720, 543), (2, 206640703633, 300895926397680, 549), (2, 212685038657, 309681208920240, 565), (2, 217973831803, 317368331127480, 579), (2, 222507083071, 323957293019400, 591), (2, 226284792461, 329448094596000, 601), (2, 231573585607, 337135216803240, 615), (2, 233084669363, 339331537433880, 619), (2, 233840211241, 340429697749200, 621), (2, 238373462509, 347018659641120, 633), (2, 242151171899, 352509461217720, 643), (2, 246684423167, 359098423109640, 655), (2, 248951048801, 362392904055600, 661), (2, 249706590679, 363491064370920, 663), (2, 254239841947, 370080026262840, 675), (2, 255750925703, 372276346893480, 679), (2, 261039718849, 379963469100720, 693), (2, 263306344483, 383257950046680, 699), (2, 265572970117, 386552430992640, 705), (2, 267839595751, 389846911938600, 711), (2, 276150556409, 401926675407120, 733), (2, 276906098287, 403024835722440, 735), (2, 279172723921, 406319316668400, 741), (2, 280683807677, 408515637299040, 745), (2, 283705975189, 412908278560320, 753), (2, 285972600823, 416202759506280, 759), (2, 287483684579, 418399080136920, 763), (2, 297305728993, 432675164236080, 789), (2, 301838980261, 439264126128000, 801), (2, 308638857163, 449147568965880, 819), (2, 310149940919, 451343889596520, 823), (2, 310905482797, 452442049911840, 825), (2, 313172108431, 455736530857800, 831), (2, 324505236601, 472208935587600, 861)] (sk_cons h835 (sk_cons h836 (sk_cons h837 (sk_cons h838 (sk_cons h839 (sk_cons h840 (sk_cons h841 (sk_cons h842 (sk_cons h843 (sk_cons h844 (sk_cons h845 (sk_cons h846 (sk_cons h847 (sk_cons h848 (sk_cons h849 (sk_cons h850 (sk_cons h851 (sk_cons h852 (sk_cons h853 (sk_cons h854 (sk_cons h855 (sk_cons h856 (sk_cons h857 (sk_cons h858 (sk_cons h859 (sk_cons h860 (sk_cons h861 (sk_cons h862 (sk_cons h863 (sk_cons h864 (sk_cons h865 (sk_cons h866 (sk_cons h867 (sk_cons h868 (sk_cons h869 (sk_cons h870 (sk_cons h871 (sk_cons h872 (sk_cons h873 (sk_cons h874 (sk_cons h875 (sk_cons h876 (sk_cons h877 (sk_cons h878 (sk_cons h879 (sk_cons h880 (sk_cons h881 (sk_cons h882 (sk_cons h883 (sk_cons h884 (sk_cons h885 (sk_cons h886 (sk_cons h887 (sk_cons h888 (sk_cons h889 (sk_cons h890 (sk_cons h891 (sk_cons h892 (sk_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 3 377770939 549080157660 21 NB (by decide +kernel) rfl (by decide)
private def h894 : Good 2 3622286472623 5278417371617112 91 NB :=
  chkN_sound [] (sk_nil) 2 3622286472623 5278417371617112 91 NB (by decide +kernel) rfl (by decide)
private def h895 : Good 2 49845881267 72478580811120 111 NB :=
  chkN_sound [] (sk_nil) 2 49845881267 72478580811120 111 NB (by decide +kernel) rfl (by decide)
private def h896 : Good 2 58077311201 84338712216576 129 NB :=
  chkN_sound [] (sk_nil) 2 58077311201 84338712216576 129 NB (by decide +kernel) rfl (by decide)
private def h897 : Good 2 69052551113 100152220757184 153 NB :=
  chkN_sound [] (sk_nil) 2 69052551113 100152220757184 153 NB (by decide +kernel) rfl (by decide)
private def h898 : Good 3 457301663 658896189192 25 NB :=
  chkN_sound [(2, 3622286472623, 5278417371617112, 91), (2, 49845881267, 72478580811120, 111), (2, 58077311201, 84338712216576, 129), (2, 69052551113, 100152220757184, 153)] (sk_cons h894 (sk_cons h895 (sk_cons h896 (sk_cons h897 (sk_nil))))) 3 457301663 658896189192 25 NB (by decide +kernel) rfl (by decide)
private def h899 : Good 2 28969066217 42169356108288 49 NB :=
  chkN_sound [] (sk_nil) 2 28969066217 42169356108288 49 NB (by decide +kernel) rfl (by decide)
private def h900 : Good 2 1361546112199 1982838265341792 49 NB :=
  chkN_sound [] (sk_nil) 2 1361546112199 1982838265341792 49 NB (by decide +kernel) rfl (by decide)
private def h901 : Good 2 36365423549 52711695135360 61 NB :=
  chkN_sound [] (sk_nil) 2 36365423549 52711695135360 61 NB (by decide +kernel) rfl (by decide)
private def h902 : Good 2 2145559989391 3110868541238496 61 NB :=
  chkN_sound [] (sk_nil) 2 2145559989391 3110868541238496 61 NB (by decide +kernel) rfl (by decide)
private def h903 : Good 2 41296328437 59739921153408 69 NB :=
  chkN_sound [] (sk_nil) 2 41296328437 59739921153408 69 NB (by decide +kernel) rfl (by decide)
private def h904 : Good 3 616363111 878528252256 33 NB :=
  chkN_sound [(2, 28969066217, 42169356108288, 49), (2, 1361546112199, 1982838265341792, 49), (2, 36365423549, 52711695135360, 61), (2, 2145559989391, 3110868541238496, 61), (2, 41296328437, 59739921153408, 69)] (sk_cons h899 (sk_cons h900 (sk_cons h901 (sk_cons h902 (sk_cons h903 (sk_nil)))))) 3 616363111 878528252256 33 NB (by decide +kernel) rfl (by decide)
private def h905 : Good 3 19107256441 27261829827819 33 NB :=
  chkN_sound [] (sk_nil) 3 19107256441 27261829827819 33 NB (by decide +kernel) rfl (by decide)
private def h906 : Good 2 1236643110157 1797523712131542 43 NB :=
  chkN_sound [] (sk_nil) 2 1236643110157 1797523712131542 43 NB (by decide +kernel) rfl (by decide)
private def h907 : Good 2 31633345471 45903101180376 45 NB :=
  chkN_sound [] (sk_nil) 2 31633345471 45903101180376 45 NB (by decide +kernel) rfl (by decide)
private def h908 : Good 2 34575982259 50076110378592 49 NB :=
  chkN_sound [] (sk_nil) 2 34575982259 50076110378592 49 NB (by decide +kernel) rfl (by decide)
private def h909 : Good 3 735659197 1043252299554 39 NB :=
  chkN_sound [(2, 1236643110157, 1797523712131542, 43), (2, 31633345471, 45903101180376, 45), (2, 34575982259, 50076110378592, 49)] (sk_cons h906 (sk_cons h907 (sk_cons h908 (sk_nil)))) 3 735659197 1043252299554 39 NB (by decide +kernel) rfl (by decide)
private def h910 : Good 3 1007117440693 1429255650388980 39 NB :=
  chkN_sound [] (sk_nil) 3 1007117440693 1429255650388980 39 NB (by decide +kernel) rfl (by decide)
private def h911 : Good 3 33422786761 47303255582409 43 NB :=
  chkN_sound [] (sk_nil) 3 33422786761 47303255582409 43 NB (by decide +kernel) rfl (by decide)
private def h912 : Good 3 854955283 1207976346852 45 NB :=
  chkN_sound [] (sk_nil) 3 854955283 1207976346852 45 NB (by decide +kernel) rfl (by decide)
private def h913 : Good 3 934486007 1317792378384 49 NB :=
  chkN_sound [] (sk_nil) 3 934486007 1317792378384 49 NB (by decide +kernel) rfl (by decide)
private def g_4_19882681_27454007883_17 : Good 4 19882681 27454007883 17 NB :=
  chkN_sound [(3, 377770939, 549080157660, 21), (3, 457301663, 658896189192, 25), (3, 616363111, 878528252256, 33), (3, 19107256441, 27261829827819, 33), (3, 735659197, 1043252299554, 39), (3, 1007117440693, 1429255650388980, 39), (3, 33422786761, 47303255582409, 43), (3, 854955283, 1207976346852, 45), (3, 934486007, 1317792378384, 49)] (sk_cons h893 (sk_cons h898 (sk_cons h904 (sk_cons h905 (sk_cons h909 (sk_cons h910 (sk_cons h911 (sk_cons h912 (sk_cons h913 (sk_nil)))))))))) 4 19882681 27454007883 17 NB (by decide +kernel) rfl (by decide)
private def h914 : Good 2 9815065592969 14259694506519552 129 NB :=
  chkN_sound [] (sk_nil) 2 9815065592969 14259694506519552 129 NB (by decide +kernel) rfl (by decide)
private def h915 : Good 2 11669881138097 16933387226491968 153 NB :=
  chkN_sound [] (sk_nil) 2 11669881138097 16933387226491968 153 NB (by decide +kernel) rfl (by decide)
private def h916 : Good 2 12597288910661 18270233586478176 165 NB :=
  chkN_sound [] (sk_nil) 2 12597288910661 18270233586478176 165 NB (by decide +kernel) rfl (by decide)
private def h917 : Good 3 77283981047 111403863332184 25 NB :=
  chkN_sound [(2, 9815065592969, 14259694506519552, 129), (2, 11669881138097, 16933387226491968, 153), (2, 12597288910661, 18270233586478176, 165)] (sk_cons h914 (sk_cons h915 (sk_cons h916 (sk_nil)))) 3 77283981047 111403863332184 25 NB (by decide +kernel) rfl (by decide)
private def h918 : Good 2 6145756579781 8912309066574720 61 NB :=
  chkN_sound [] (sk_nil) 2 6145756579781 8912309066574720 61 NB (by decide +kernel) rfl (by decide)
private def h919 : Good 3 104165365759 148538484442912 33 NB :=
  chkN_sound [(2, 6145756579781, 8912309066574720, 61)] (sk_cons h918 (sk_nil)) 3 104165365759 148538484442912 33 NB (by decide +kernel) rfl (by decide)
private def h920 : Good 3 124326404293 176389450275958 39 NB :=
  chkN_sound [] (sk_nil) 3 124326404293 176389450275958 39 NB (by decide +kernel) rfl (by decide)
private def g_4_3360173089_4641827638841_17 : Good 4 3360173089 4641827638841 17 NB :=
  chkN_sound [(3, 77283981047, 111403863332184, 25), (3, 104165365759, 148538484442912, 33), (3, 124326404293, 176389450275958, 39)] (sk_cons h917 (sk_cons h919 (sk_cons h920 (sk_nil)))) 4 3360173089 4641827638841 17 NB (by decide +kernel) rfl (by decide)
private def g_4_567869252041_784470971270743_17 : Good 4 567869252041 784470971270743 17 NB :=
  chkN_sound [] (sk_nil) 4 567869252041 784470971270743 17 NB (by decide +kernel) rfl (by decide)
private def h921 : Good 2 875295265663 1276063614528000 333 NB :=
  chkN_sound [] (sk_nil) 2 875295265663 1276063614528000 333 NB (by decide +kernel) rfl (by decide)
private def h922 : Good 2 917605610831 1337560656192000 349 NB :=
  chkN_sound [] (sk_nil) 2 917605610831 1337560656192000 349 NB (by decide +kernel) rfl (by decide)
private def h923 : Good 2 933471990269 1360622046816000 355 NB :=
  chkN_sound [] (sk_nil) 2 933471990269 1360622046816000 355 NB (by decide +kernel) rfl (by decide)
private def h924 : Good 2 954627162853 1391370567648000 363 NB :=
  chkN_sound [] (sk_nil) 2 954627162853 1391370567648000 363 NB (by decide +kernel) rfl (by decide)
private def h925 : Good 2 970493542291 1414431958272000 369 NB :=
  chkN_sound [] (sk_nil) 2 970493542291 1414431958272000 369 NB (by decide +kernel) rfl (by decide)
private def h926 : Good 2 986359921729 1437493348896000 375 NB :=
  chkN_sound [] (sk_nil) 2 986359921729 1437493348896000 375 NB (by decide +kernel) rfl (by decide)
private def h927 : Good 2 1012803887459 1475928999936000 385 NB :=
  chkN_sound [] (sk_nil) 2 1012803887459 1475928999936000 385 NB (by decide +kernel) rfl (by decide)
private def h928 : Good 2 1049825439481 1529738911392000 399 NB :=
  chkN_sound [] (sk_nil) 2 1049825439481 1529738911392000 399 NB (by decide +kernel) rfl (by decide)
private def h929 : Good 2 1060403025773 1545113171808000 403 NB :=
  chkN_sound [] (sk_nil) 2 1060403025773 1545113171808000 403 NB (by decide +kernel) rfl (by decide)
private def h930 : Good 2 1081558198357 1575861692640000 411 NB :=
  chkN_sound [] (sk_nil) 2 1081558198357 1575861692640000 411 NB (by decide +kernel) rfl (by decide)
private def h931 : Good 2 1113290957233 1621984473888000 423 NB :=
  chkN_sound [] (sk_nil) 2 1113290957233 1621984473888000 423 NB (by decide +kernel) rfl (by decide)
private def h932 : Good 2 1155601302401 1683481515552000 439 NB :=
  chkN_sound [] (sk_nil) 2 1155601302401 1683481515552000 439 NB (by decide +kernel) rfl (by decide)
private def h933 : Good 2 1160890095547 1691168645760000 441 NB :=
  chkN_sound [] (sk_nil) 2 1160890095547 1691168645760000 441 NB (by decide +kernel) rfl (by decide)
private def h934 : Good 2 1171467681839 1706542906176000 445 NB :=
  chkN_sound [] (sk_nil) 2 1171467681839 1706542906176000 445 NB (by decide +kernel) rfl (by decide)
private def h935 : Good 2 1208489233861 1760352817632000 459 NB :=
  chkN_sound [] (sk_nil) 2 1208489233861 1760352817632000 459 NB (by decide +kernel) rfl (by decide)
private def h936 : Good 2 1224355613299 1783414208256000 465 NB :=
  chkN_sound [] (sk_nil) 2 1224355613299 1783414208256000 465 NB (by decide +kernel) rfl (by decide)
private def h937 : Good 2 1266665958467 1844911249920000 481 NB :=
  chkN_sound [] (sk_nil) 2 1266665958467 1844911249920000 481 NB (by decide +kernel) rfl (by decide)
private def h938 : Good 2 1287821131051 1875659770752000 489 NB :=
  chkN_sound [] (sk_nil) 2 1287821131051 1875659770752000 489 NB (by decide +kernel) rfl (by decide)
private def h939 : Good 2 1298398717343 1891034031168000 493 NB :=
  chkN_sound [] (sk_nil) 2 1298398717343 1891034031168000 493 NB (by decide +kernel) rfl (by decide)
private def h940 : Good 2 1319553889927 1921782552000000 501 NB :=
  chkN_sound [] (sk_nil) 2 1319553889927 1921782552000000 501 NB (by decide +kernel) rfl (by decide)
private def h941 : Good 2 1345997855657 1960218203040000 511 NB :=
  chkN_sound [] (sk_nil) 2 1345997855657 1960218203040000 511 NB (by decide +kernel) rfl (by decide)
private def h942 : Good 2 1383019407679 2014028114496000 525 NB :=
  chkN_sound [] (sk_nil) 2 1383019407679 2014028114496000 525 NB (by decide +kernel) rfl (by decide)
private def h943 : Good 2 1393596993971 2029402374912000 529 NB :=
  chkN_sound [] (sk_nil) 2 1393596993971 2029402374912000 529 NB (by decide +kernel) rfl (by decide)
private def h944 : Good 2 1398885787117 2037089505120000 531 NB :=
  chkN_sound [] (sk_nil) 2 1398885787117 2037089505120000 531 NB (by decide +kernel) rfl (by decide)
private def h945 : Good 2 1430618545993 2083212286368000 543 NB :=
  chkN_sound [] (sk_nil) 2 1430618545993 2083212286368000 543 NB (by decide +kernel) rfl (by decide)
private def h946 : Good 2 1446484925431 2106273676992000 549 NB :=
  chkN_sound [] (sk_nil) 2 1446484925431 2106273676992000 549 NB (by decide +kernel) rfl (by decide)
private def h947 : Good 2 1457062511723 2121647937408000 553 NB :=
  chkN_sound [] (sk_nil) 2 1457062511723 2121647937408000 553 NB (by decide +kernel) rfl (by decide)
private def h948 : Good 2 1488795270599 2167770718656000 565 NB :=
  chkN_sound [] (sk_nil) 2 1488795270599 2167770718656000 565 NB (by decide +kernel) rfl (by decide)
private def h949 : Good 2 1525816822621 2221580630112000 579 NB :=
  chkN_sound [] (sk_nil) 2 1525816822621 2221580630112000 579 NB (by decide +kernel) rfl (by decide)
private def h950 : Good 2 1557549581497 2267703411360000 591 NB :=
  chkN_sound [] (sk_nil) 2 1557549581497 2267703411360000 591 NB (by decide +kernel) rfl (by decide)
private def h951 : Good 2 1583993547227 2306139062400000 601 NB :=
  chkN_sound [] (sk_nil) 2 1583993547227 2306139062400000 601 NB (by decide +kernel) rfl (by decide)
private def h952 : Good 2 1621015099249 2359948973856000 615 NB :=
  chkN_sound [] (sk_nil) 2 1621015099249 2359948973856000 615 NB (by decide +kernel) rfl (by decide)
private def h953 : Good 2 1631592685541 2375323234272000 619 NB :=
  chkN_sound [] (sk_nil) 2 1631592685541 2375323234272000 619 NB (by decide +kernel) rfl (by decide)
private def h954 : Good 2 1636881478687 2383010364480000 621 NB :=
  chkN_sound [] (sk_nil) 2 1636881478687 2383010364480000 621 NB (by decide +kernel) rfl (by decide)
private def h955 : Good 2 1668614237563 2429133145728000 633 NB :=
  chkN_sound [] (sk_nil) 2 1668614237563 2429133145728000 633 NB (by decide +kernel) rfl (by decide)
private def h956 : Good 2 1695058203293 2467568796768000 643 NB :=
  chkN_sound [] (sk_nil) 2 1695058203293 2467568796768000 643 NB (by decide +kernel) rfl (by decide)
private def h957 : Good 2 1726790962169 2513691578016000 655 NB :=
  chkN_sound [] (sk_nil) 2 1726790962169 2513691578016000 655 NB (by decide +kernel) rfl (by decide)
private def h958 : Good 2 1742657341607 2536752968640000 661 NB :=
  chkN_sound [] (sk_nil) 2 1742657341607 2536752968640000 661 NB (by decide +kernel) rfl (by decide)
private def h959 : Good 2 1747946134753 2544440098848000 663 NB :=
  chkN_sound [] (sk_nil) 2 1747946134753 2544440098848000 663 NB (by decide +kernel) rfl (by decide)
private def h960 : Good 2 1763812514191 2567501489472000 669 NB :=
  chkN_sound [] (sk_nil) 2 1763812514191 2567501489472000 669 NB (by decide +kernel) rfl (by decide)
private def h961 : Good 2 1779678893629 2590562880096000 675 NB :=
  chkN_sound [] (sk_nil) 2 1779678893629 2590562880096000 675 NB (by decide +kernel) rfl (by decide)
private def h962 : Good 2 1827278031943 2659747051968000 693 NB :=
  chkN_sound [] (sk_nil) 2 1827278031943 2659747051968000 693 NB (by decide +kernel) rfl (by decide)
private def h963 : Good 2 1843144411381 2682808442592000 699 NB :=
  chkN_sound [] (sk_nil) 2 1843144411381 2682808442592000 699 NB (by decide +kernel) rfl (by decide)
private def h964 : Good 3 2644396573 3843565104000 21 NB :=
  chkN_sound [(2, 875295265663, 1276063614528000, 333), (2, 917605610831, 1337560656192000, 349), (2, 933471990269, 1360622046816000, 355), (2, 954627162853, 1391370567648000, 363), (2, 970493542291, 1414431958272000, 369), (2, 986359921729, 1437493348896000, 375), (2, 1012803887459, 1475928999936000, 385), (2, 1049825439481, 1529738911392000, 399), (2, 1060403025773, 1545113171808000, 403), (2, 1081558198357, 1575861692640000, 411), (2, 1113290957233, 1621984473888000, 423), (2, 1155601302401, 1683481515552000, 439), (2, 1160890095547, 1691168645760000, 441), (2, 1171467681839, 1706542906176000, 445), (2, 1208489233861, 1760352817632000, 459), (2, 1224355613299, 1783414208256000, 465), (2, 1266665958467, 1844911249920000, 481), (2, 1287821131051, 1875659770752000, 489), (2, 1298398717343, 1891034031168000, 493), (2, 1319553889927, 1921782552000000, 501), (2, 1345997855657, 1960218203040000, 511), (2, 1383019407679, 2014028114496000, 525), (2, 1393596993971, 2029402374912000, 529), (2, 1398885787117, 2037089505120000, 531), (2, 1430618545993, 2083212286368000, 543), (2, 1446484925431, 2106273676992000, 549), (2, 1457062511723, 2121647937408000, 553), (2, 1488795270599, 2167770718656000, 565), (2, 1525816822621, 2221580630112000, 579), (2, 1557549581497, 2267703411360000, 591), (2, 1583993547227, 2306139062400000, 601), (2, 1621015099249, 2359948973856000, 615), (2, 1631592685541, 2375323234272000, 619), (2, 1636881478687, 2383010364480000, 621), (2, 1668614237563, 2429133145728000, 633), (2, 1695058203293, 2467568796768000, 643), (2, 1726790962169, 2513691578016000, 655), (2, 1742657341607, 2536752968640000, 661), (2, 1747946134753, 2544440098848000, 663), (2, 1763812514191, 2567501489472000, 669), (2, 1779678893629, 2590562880096000, 675), (2, 1827278031943, 2659747051968000, 693), (2, 1843144411381, 2682808442592000, 699)] (sk_cons h921 (sk_cons h922 (sk_cons h923 (sk_cons h924 (sk_cons h925 (sk_cons h926 (sk_cons h927 (sk_cons h928 (sk_cons h929 (sk_cons h930 (sk_cons h931 (sk_cons h932 (sk_cons h933 (sk_cons h934 (sk_cons h935 (sk_cons h936 (sk_cons h937 (sk_cons h938 (sk_cons h939 (sk_cons h940 (sk_cons h941 (sk_cons h942 (sk_cons h943 (sk_cons h944 (sk_cons h945 (sk_cons h946 (sk_cons h947 (sk_cons h948 (sk_cons h949 (sk_cons h950 (sk_cons h951 (sk_cons h952 (sk_cons h953 (sk_cons h954 (sk_cons h955 (sk_cons h956 (sk_cons h957 (sk_cons h958 (sk_cons h959 (sk_cons h960 (sk_cons h961 (sk_cons h962 (sk_cons h963 (sk_nil)))))))))))))))))))))))))))))))))))))))))))) 3 2644396573 3843565104000 21 NB (by decide +kernel) rfl (by decide)
private def h965 : Good 2 348921168869 507350593728000 111 NB :=
  chkN_sound [] (sk_nil) 2 348921168869 507350593728000 111 NB (by decide +kernel) rfl (by decide)
private def h966 : Good 3 3201111641 4612278124800 25 NB :=
  chkN_sound [(2, 348921168869, 507350593728000, 111)] (sk_cons h965 (sk_nil)) 3 3201111641 4612278124800 25 NB (by decide +kernel) rfl (by decide)
private def h967 : Good 3 4036184243 5765347656000 31 NB :=
  chkN_sound [] (sk_nil) 3 4036184243 5765347656000 31 NB (by decide +kernel) rfl (by decide)
private def h968 : Good 2 202783463519 295185799987200 49 NB :=
  chkN_sound [] (sk_nil) 2 202783463519 295185799987200 49 NB (by decide +kernel) rfl (by decide)
private def h969 : Good 2 254557964843 368982249984000 61 NB :=
  chkN_sound [] (sk_nil) 2 254557964843 368982249984000 61 NB (by decide +kernel) rfl (by decide)
private def h970 : Good 2 289074299059 418179883315200 69 NB :=
  chkN_sound [] (sk_nil) 2 289074299059 418179883315200 69 NB (by decide +kernel) rfl (by decide)
private def h971 : Good 2 314961549721 455078108313600 75 NB :=
  chkN_sound [] (sk_nil) 2 314961549721 455078108313600 75 NB (by decide +kernel) rfl (by decide)
private def h972 : Good 3 4314541777 6149704166400 33 NB :=
  chkN_sound [(2, 202783463519, 295185799987200, 49), (2, 254557964843, 368982249984000, 61), (2, 289074299059, 418179883315200, 69), (2, 314961549721, 455078108313600, 75)] (sk_cons h968 (sk_cons h969 (sk_cons h970 (sk_cons h971 (sk_nil))))) 3 4314541777 6149704166400 33 NB (by decide +kernel) rfl (by decide)
private def h973 : Good 3 133750795087 190833007413600 33 NB :=
  chkN_sound [] (sk_nil) 3 133750795087 190833007413600 33 NB (by decide +kernel) rfl (by decide)
private def h974 : Good 2 221433418297 321322042694400 45 NB :=
  chkN_sound [] (sk_nil) 2 221433418297 321322042694400 45 NB (by decide +kernel) rfl (by decide)
private def h975 : Good 3 5149614379 7302773697600 39 NB :=
  chkN_sound [(2, 221433418297, 321322042694400, 45)] (sk_cons h974 (sk_nil)) 3 5149614379 7302773697600 39 NB (by decide +kernel) rfl (by decide)
private def h976 : Good 3 233959507327 331123133709600 43 NB :=
  chkN_sound [] (sk_nil) 3 233959507327 331123133709600 43 NB (by decide +kernel) rfl (by decide)
private def h977 : Good 3 5984686981 8455843228800 45 NB :=
  chkN_sound [] (sk_nil) 3 5984686981 8455843228800 45 NB (by decide +kernel) rfl (by decide)
private def g_4_139178767_192178255200_17 : Good 4 139178767 192178255200 17 NB :=
  chkN_sound [(3, 2644396573, 3843565104000, 21), (3, 3201111641, 4612278124800, 25), (3, 4036184243, 5765347656000, 31), (3, 4314541777, 6149704166400, 33), (3, 133750795087, 190833007413600, 33), (3, 5149614379, 7302773697600, 39), (3, 233959507327, 331123133709600, 43), (3, 5984686981, 8455843228800, 45)] (sk_cons h964 (sk_cons h966 (sk_cons h967 (sk_cons h972 (sk_cons h973 (sk_cons h975 (sk_cons h976 (sk_cons h977 (sk_nil))))))))) 4 139178767 192178255200 17 NB (by decide +kernel) rfl (by decide)
private def h978 : Good 3 729157560313 1039770473292800 33 NB :=
  chkN_sound [] (sk_nil) 3 729157560313 1039770473292800 33 NB (by decide +kernel) rfl (by decide)
private def h979 : Good 3 870284830051 1234727437035200 39 NB :=
  chkN_sound [] (sk_nil) 3 870284830051 1234727437035200 39 NB (by decide +kernel) rfl (by decide)
private def g_4_23521211623_32492827290400_17 : Good 4 23521211623 32492827290400 17 NB :=
  chkN_sound [(3, 729157560313, 1039770473292800, 33), (3, 870284830051, 1234727437035200, 39)] (sk_cons h978 (sk_cons h979 (sk_nil))) 4 23521211623 32492827290400 17 NB (by decide +kernel) rfl (by decide)
private def g_4_3975084764287_5491302514239200_17 : Good 4 3975084764287 5491302514239200 17 NB :=
  chkN_sound [] (sk_nil) 4 3975084764287 5491302514239200 17 NB (by decide +kernel) rfl (by decide)
private def g_4_164648481361_227449824851313_17 : Good 4 164648481361 227449824851313 17 NB :=
  chkN_sound [] (sk_nil) 4 164648481361 227449824851313 17 NB (by decide +kernel) rfl (by decide)
private def h980 : Good 3 197773027907 282502083148560 31 NB :=
  chkN_sound [] (sk_nil) 3 197773027907 282502083148560 31 NB (by decide +kernel) rfl (by decide)
private def h981 : Good 3 211412547073 301335555358464 33 NB :=
  chkN_sound [] (sk_nil) 3 211412547073 301335555358464 33 NB (by decide +kernel) rfl (by decide)
private def h982 : Good 3 252331104571 357835971988176 39 NB :=
  chkN_sound [] (sk_nil) 3 252331104571 357835971988176 39 NB (by decide +kernel) rfl (by decide)
private def g_4_6819759583_9416736104952_17 : Good 4 6819759583 9416736104952 17 NB :=
  chkN_sound [(3, 197773027907, 282502083148560, 31), (3, 211412547073, 301335555358464, 33), (3, 252331104571, 357835971988176, 39)] (sk_cons h980 (sk_cons h981 (sk_cons h982 (sk_nil)))) 4 6819759583 9416736104952 17 NB (by decide +kernel) rfl (by decide)
private def g_4_1152539369527_1592148807777704_17 : Good 4 1152539369527 1592148807777704 17 NB :=
  chkN_sound [] (sk_nil) 4 1152539369527 1592148807777704 17 NB (by decide +kernel) rfl (by decide)
private def g_4_47738317081_65917152934683_17 : Good 4 47738317081 65917152934683 17 NB :=
  chkN_sound [] (sk_nil) 4 47738317081 65917152934683 17 NB (by decide +kernel) rfl (by decide)
private def g_4_8067775586689_11145041688262441_17 : Good 4 8067775586689 11145041688262441 17 NB :=
  chkN_sound [] (sk_nil) 4 8067775586689 11145041688262441 17 NB (by decide +kernel) rfl (by decide)
private def g_4_2339177536969_3229940495399619_17 : Good 4 2339177536969 3229940495399619 17 NB :=
  chkN_sound [] (sk_nil) 4 2339177536969 3229940495399619 17 NB (by decide +kernel) rfl (by decide)
private def g_4_16374242758783_22609583467997352_17 : Good 4 16374242758783 22609583467997352 17 NB :=
  chkN_sound [] (sk_nil) 4 16374242758783 22609583467997352 17 NB (by decide +kernel) rfl (by decide)



/- ### Hard case: the last prime is too large to lift the coverage -/

private def HSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧ s < 2 * (729 * u) ∧
      2 * (729 * (u * q ^ e)) < s * sigmaPE q e ∧ 729 * (u * q ^ e) < NB ∧
      s < 729 * u + 22 * q + 19
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (729 * (u * q ^ e)) ∧
      HSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def HGood (k u s lo : ℕ) : Prop :=
  1093 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → HSol u s lo ys → False

private def okU (x : ℕ) : Bool := Nat.blt (729 * x * (364 * x - 18)) (22 * NB)

private lemma okU_mono {x y : ℕ} (h : x ≤ y) (hy : okU y = true) : okU x = true := by
  simp only [okU, Nat.blt_eq] at hy ⊢
  have : 729 * x * (364 * x - 18) ≤ 729 * y * (364 * y - 18) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _)
  exact lt_of_le_of_lt this hy

private lemma hsol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1093 * u ≤ s → HSol u s lo ys →
    ∃ W T u3, 2 * (729 * (u * T)) < s * W ∧ lo ^ (ys.length - 1) * u ≤ u3 ∧ okU u3 = true ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, _, h => h.elim
  | [(q, e)], u, s, lo, hinv, h => by
    obtain ⟨hlo, hq, he, _, hab, hsz, hnl⟩ := h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e, q ^ e, u, hab, by simp, ?_, ?_, pow_pos hq.pos e⟩
    · simp only [okU, Nat.blt_eq]
      have h1 : 364 * u - 18 ≤ 22 * q := by omega
      have h2 : 729 * u * q ≤ 729 * (u * q ^ e) := by
        calc 729 * u * q ≤ 729 * u * q ^ e := Nat.mul_le_mul_left _ hqe
          _ = 729 * (u * q ^ e) := by ring
      calc 729 * u * (364 * u - 18) ≤ 729 * u * (22 * q) := Nat.mul_le_mul_left _ h1
        _ = 22 * (729 * u * q) := by ring
        _ < 22 * NB := by omega
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, hinv, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    have hinv' : 1093 * (u * q ^ e) ≤ s * sigmaPE q e := by
      calc 1093 * (u * q ^ e) = (1093 * u) * q ^ e := by ring
        _ ≤ s * sigmaPE q e := Nat.mul_le_mul hinv (sigmaPE_ge_pow q e)
    obtain ⟨W, T, u3, hab, hu3, hok, hrat, hT⟩ := hsol_total (y :: ys) _ _ _ hinv' hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, u3, ?_, ?_, hok, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (729 * (u * (q ^ e * T))) = 2 * (729 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · simp only [List.length_cons, Nat.add_sub_cancel] at hu3 ⊢
      have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ (ys.length + 1) * u = lo ^ ys.length * lo * u := by rw [pow_succ]
        _ ≤ (q + 2) ^ ys.length * q ^ e * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = (q + 2) ^ ys.length * (u * q ^ e) := by ring
        _ ≤ u3 := hu3
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma hgood_of_okU {k u s lo : ℕ} (hlo : 1 ≤ lo) (h : okU u = false) : HGood k u s lo := by
  intro hinv ys hlen hsol
  obtain ⟨W, T, u3, -, hu3, hok, -, -⟩ := hsol_total ys _ _ _ hinv hsol
  have hu : u ≤ u3 := le_trans (Nat.le_mul_of_pos_left u (pow_pos hlo _)) hu3
  rw [okU_mono hu hok] at h
  cases h

private def hLeaf (u s lo : ℕ) : Bool :=
  if Nat.blt s (2 * (729 * u)) then
    Nat.blt (min ((NB - 1) / (729 * u)) ((2 * (729 * u) - 1) / (2 * (729 * u) - s)))
      (max lo ((s - 729 * u - 19) / 22 + 1))
  else true

private lemma hleaf_sound {u s lo : ℕ} (h : hLeaf u s lo = true) : HGood 1 u s lo := by
  intro _ ys hlen hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, hdef, hab, hsz, hnl⟩ := hsol
    have hb : Nat.blt s (2 * (729 * u)) = true := Nat.blt_eq.mpr hdef
    rw [hLeaf, if_pos hb, Nat.blt_eq] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; omega
      · exact h0
    have hA : 729 * u * q < NB := by
      calc 729 * u * q ≤ 729 * u * q ^ e := Nat.mul_le_mul_left _ hqe
        _ = 729 * (u * q ^ e) := by ring
        _ < NB := hsz
    have hA' : q ≤ (NB - 1) / (729 * u) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have : q * (729 * u) = 729 * u * q := by ring
      omega
    have hs1 := sigmaPE_mul_sub_lt hq1 e
    have hB : 2 * (729 * u) * (q - 1) < s * q := by
      have hpos : 0 < q - 1 := by have := hq.two_le; omega
      have e1 : 2 * (729 * u) * q ^ e * (q - 1) < s * sigmaPE q e * (q - 1) := by
        apply Nat.mul_lt_mul_of_pos_right _ hpos
        calc 2 * (729 * u) * q ^ e = 2 * (729 * (u * q ^ e)) := by ring
          _ < s * sigmaPE q e := hab
      have e2 : s * sigmaPE q e * (q - 1) ≤ s * (q * q ^ e) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs1.le
      have e3 : (2 * (729 * u) * (q - 1)) * q ^ e < (s * q) * q ^ e := by
        calc (2 * (729 * u) * (q - 1)) * q ^ e = 2 * (729 * u) * q ^ e * (q - 1) := by ring
          _ < s * (q * q ^ e) := lt_of_lt_of_le e1 e2
          _ = (s * q) * q ^ e := by ring
      exact Nat.lt_of_mul_lt_mul_right e3
    have hB' : q ≤ (2 * (729 * u) - 1) / (2 * (729 * u) - s) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, 2 * (729 * u) = s + d + 1 := ⟨2 * (729 * u) - s - 1, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [hd] at hB ⊢
      rw [show s + d + 1 - s = d + 1 by omega, show s + d + 1 - 1 = s + d by omega]
      rw [show r + 1 - 1 = r by omega] at hB
      nlinarith
    have hC : (s - 729 * u - 19) / 22 + 1 ≤ q := by
      have : (s - 729 * u - 19) / 22 < q := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      omega
    have h1 := le_min hA' hB'
    have h2 := max_le hlo hC
    omega
  · simp at hlen

private def heLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okU (u * pe * q ^ (k - 1)) then
      (if Nat.blt (s * se) (2 * (729 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        heLoop k u s next q f (pe * q) (se + pe * q)
    else true

private lemma heLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hinv : 1093 * u ≤ s)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → HGood k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → heLoop k' u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        HSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [heLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hsol
    simp only [heLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1093 * (u * q ^ e) ≤ s * sigmaPE q e := by
      calc 1093 * (u * q ^ e) = (1093 * u) * q ^ e := by ring
        _ ≤ s * sigmaPE q e := Nat.mul_le_mul hinv (sigmaPE_ge_pow q e)
    subst hpe hse
    by_cases hb : okU (u * q ^ j * q ^ (k' - 1)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ h1 hinv' ys hlen hsol
      · exact heLoop_sound hk hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hsol
    · exfalso
      apply hb
      obtain ⟨W, T, u3, -, hu3, hok, -, -⟩ := hsol_total ys _ _ _ hinv' hsol
      apply okU_mono _ hok
      rw [hlen] at hu3
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ (k' - 1) ≤ (q + 2) ^ (k' - 1) := Nat.pow_le_pow_left (by omega) _
      calc u * q ^ j * q ^ (k' - 1) ≤ u * q ^ e * (q + 2) ^ (k' - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = (q + 2) ^ (k' - 1) * (u * q ^ e) := by ring
        _ ≤ u3 := hu3

private def hcondB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (729 * u) * (q - 1) ^ k) (s * q ^ k) && okU (u * q ^ (k - 1))

private def hqLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if hcondB k u s q then
      (if wheelB q then heLoop (k - 1) u s next q 80 q (1 + q) else true) &&
        hqLoop k u s next f (q + 2)
    else true

private lemma hqLoop_sound {k' u s : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hinv : 1093 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → HGood k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → hqLoop (k' + 1) u s next f q = true →
      ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → HSol u s q ys → False
  | 0, _, _, _, h => by simp [hqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro ys hlen hsol
    simp only [hqLoop, Nat.add_sub_cancel] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨y, ys⟩⟩
    · simp at hlen
    · simp at hlen; omega
    have hlen' : (y :: ys).length = k' := by simpa using hlen
    by_cases hb : hcondB (k' + 1) u s q = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h17)] at h1
        exact heLoop_sound hk hq hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 e1 (y :: ys) he hlen' hdefq hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact hqLoop_sound hk hinv hnext f (q + 2) (by omega) (by omega) h.2 _ hlen
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      obtain ⟨W, T, u3, hab, hu3, hok, hrat, hT⟩ := hsol_total _ _ _ _ hinv hsol
      rw [hlen] at hu3 hrat
      simp only [Nat.add_sub_cancel] at hu3
      simp only [hcondB, Bool.and_eq_true, Nat.blt_eq, Nat.add_sub_cancel]
      constructor
      · have hr := hrat q (by omega) le_rfl
        have hpos : 0 < (q - 1) ^ (k' + 1) := pow_pos (by omega) _
        have e1 : 2 * (729 * u) * (q - 1) ^ (k' + 1) * T < s * q ^ (k' + 1) * T := by
          calc 2 * (729 * u) * (q - 1) ^ (k' + 1) * T
              = 2 * (729 * (u * T)) * (q - 1) ^ (k' + 1) := by ring
            _ < s * W * (q - 1) ^ (k' + 1) := Nat.mul_lt_mul_of_pos_right hab hpos
            _ = s * (W * (q - 1) ^ (k' + 1)) := by ring
            _ ≤ s * (T * q ^ (k' + 1)) := Nat.mul_le_mul_left _ hr
            _ = s * q ^ (k' + 1) * T := by ring
        exact Nat.lt_of_mul_lt_mul_right e1
      · apply okU_mono _ hok
        calc u * q ^ k' = q ^ k' * u := by ring
          _ ≤ u3 := hu3

private def hchk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, u, s, lo => hLeaf u s lo
  | k + 2, u, s, lo => hqLoop (k + 2) u s (fun u' s' lo' => hchk (k + 1) u' s' lo') 1000000 lo

private lemma hchk_sound : ∀ (k u s lo : ℕ), hchk k u s lo = true → lo % 2 = 1 → 17 ≤ lo →
    HGood k u s lo
  | 0, _, _, _, h, _, _ => by simp [hchk] at h
  | 1, u, s, lo, h, _, _ => hleaf_sound h
  | k + 2, u, s, lo, h, hodd, h17 => by
    intro hinv ys hlen hsol
    exact hqLoop_sound (k' := k + 1) (by omega) hinv
      (fun q u' s' _ _ hn => hchk_sound (k + 1) u' s' (q + 2) hn (by omega) (by omega))
      1000000 lo hodd h17 h ys hlen hsol

private def hardAll : Bool :=
  (List.range 9).all fun i => (List.range 7).all fun j =>
    !okU (7 ^ (i + 2) * 13 ^ (j + 1)) ||
      hchk 4 (7 ^ (i + 2) * 13 ^ (j + 1)) (1093 * sigmaPE 7 (i + 2) * sigmaPE 13 (j + 1)) 17

private def hardAll_ok : hardAll = true := by decide +kernel

private lemma hard_root {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    HGood 4 (7 ^ a * 13 ^ b) (1093 * sigmaPE 7 a * sigmaPE 13 b) 17 := by
  by_cases hab : a ≤ 10 ∧ b ≤ 7
  · have h := List.all_eq_true.mp hardAll_ok (a - 2) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h (b - 1) (List.mem_range.mpr (by omega))
    rw [show a - 2 + 2 = a by omega, show b - 1 + 1 = b by omega] at h2
    rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
    · exact hgood_of_okU (by norm_num : 1 ≤ 17) (by simpa using h3)
    · exact hchk_sound 4 _ _ 17 h3 (by norm_num) le_rfl
  · apply hgood_of_okU (by norm_num : 1 ≤ 17)
    have hbig : 7 ^ 11 * 13 ≤ 7 ^ a * 13 ^ b ∨ 7 ^ 2 * 13 ^ 8 ≤ 7 ^ a * 13 ^ b := by
      rcases not_and_or.mp hab with h | h
      · left
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb))
      · right
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
    cases hc : okU (7 ^ a * 13 ^ b)
    · rfl
    · exfalso
      rcases hbig with h | h
      · have := okU_mono h hc
        revert this; decide
      · have := okU_mono h hc
        revert this; decide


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


/- ### The base block 3^6 * 7^2 * 13 -/

private def baseL : List ℕ := [22113, 9477, 7371, 5103, 3159, 2457, 1701, 1053, 819, 729, 567, 351, 273, 243, 189, 117, 91, 81, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (66339 % d) 0 && Nat.blt d 66339) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 19 && Nat.ble 56058 iv.2)

private def baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 19 ≤ t → t ≤ 56058 → ∃ T ⊆ (66339 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (66339 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 464373 % d = 0 ∧ d < 464373) {N : ℕ}
    (hN : 464373 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (464373 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 464373 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 19)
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

private lemma sig729 : ∑ d ∈ Nat.divisors 729, d = 1093 := by
  rw [show (729 : ℕ) = 3 ^ 6 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig9477 : ∑ d ∈ Nat.divisors 9477, d = 15302 := by
  rw [show (9477 : ℕ) = 729 * 13 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig729]
  rfl

private lemma base_sum : ∑ d ∈ (66339 : ℕ).properDivisors, d = 56077 := by
  have h1 := propsum (N := 9477 * 7 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig9477] at h1
  have h2 : sigmaPE 7 1 = 8 := rfl
  rw [h2] at h1
  have e : 9477 * 7 ^ 1 = 66339 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (66339 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma base_low {N : ℕ} (h : 66339 ∣ N) (hN : N ≠ 0) :
    ∀ t, 19 ≤ t → t ≤ 56058 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma sub729 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 729) : R ⊆ Nat.divisors 729 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res7 : ∀ c, c < 7 → ∃ R ⊆ Nat.divisors 729, ∑ d ∈ R, d ≤ 1093 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub729 (by decide), by decide⟩
  · exact ⟨{1}, sub729 (by decide), by decide⟩
  · exact ⟨{9}, sub729 (by decide), by decide⟩
  · exact ⟨{3}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub729 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub729 (by decide), by decide⟩
  · exact ⟨{27}, sub729 (by decide), by decide⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 729, ∑ d ∈ R, d ≤ 1093 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub729 (by decide), by decide⟩
  · exact ⟨{1}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub729 (by decide), by decide⟩
  · exact ⟨{3}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 3, 27}, sub729 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 3, 81}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 3, 27, 81}, sub729 (by decide), by decide⟩
  · exact ⟨{9}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub729 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub729 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub729 (by decide), by decide⟩

private lemma res_lift {m p : ℕ} (hm : m ≠ 0) (h729 : 729 ∣ m)
    (h : ∀ c, c < p → ∃ R ⊆ Nat.divisors 729, ∑ d ∈ R, d ≤ 1093 ∧ (∑ d ∈ R, d) % p = c) :
    ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 1093 ∧ (∑ d ∈ R, d) % p = c := by
  intro c hc
  obtain ⟨R, hR, h1⟩ := h c hc
  exact ⟨R, hR.trans (Nat.divisors_subset_of_dvd hm h729), h1⟩

private lemma cov_base : Cov 66339 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma cov7 : ∀ k, Cov (9477 * 7 ^ (k + 1))
  | 0 => by
    rw [show 9477 * 7 ^ (0 + 1) = 66339 by norm_num]; exact cov_base
  | k + 1 => by
    have hN : 9477 * 7 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 1093 (cov7 k)
      (res_lift (by norm_num) (by norm_num) res7) ?_ ?_
    · intro t h1 h2
      exact base_low ⟨7 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have := propsum_mono (d := 66339) (N := 9477 * 7 ^ (k + 1)) ⟨7 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig9477]
      omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma divs_sub_prop {m N : ℕ} (h : m ∣ N) (hlt : m < N) : m.divisors ⊆ N.properDivisors := by
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [Nat.mem_properDivisors]
  exact ⟨hd.1.trans h, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hlt⟩

private lemma cov13 (j : ℕ) : ∀ k, Cov (729 * 7 ^ (j + 2) * 13 ^ (k + 1))
  | 0 => by
    have := cov7 (j + 1)
    rwa [show 729 * 7 ^ (j + 2) * 13 ^ (0 + 1) = 9477 * 7 ^ (j + 1 + 1) by ring]
  | k + 1 => by
    have hm : 0 < 729 * 7 ^ (j + 2) := by positivity
    have hnd : ¬ 13 ∣ 729 * 7 ^ (j + 2) := by
      intro h
      rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h | h
      · norm_num at h
      · exact not_dvd_pow (by norm_num) (by norm_num) (by norm_num) h
    have hN : 729 * 7 ^ (j + 2) * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) hnd hm 1093 (cov13 j k)
      (res_lift hm.ne' ⟨7 ^ (j + 2), rfl⟩ res13) ?_ ?_
    · intro t h1 h2
      exact base_low ⟨7 ^ (j + 1) * 13 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have hb := propsum_mono (d := 66339) (N := 729 * 7 ^ (j + 2) * 13 ^ (k + 1))
        ⟨7 ^ (j + 1) * 13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at hb
      have hlt : 729 * 7 ^ (j + 2) < 729 * 7 ^ (j + 2) * 13 ^ (k + 1) := by
        have : 13 ≤ 13 ^ (k + 1) := Nat.le_self_pow (by omega) 13
        nlinarith
      have hd := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d)
        (divs_sub_prop (m := 729 * 7 ^ (j + 2)) (N := 729 * 7 ^ (j + 2) * 13 ^ (k + 1))
          ⟨13 ^ (k + 1), rfl⟩ hlt)
      omega

private lemma covM0 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Cov (729 * 7 ^ a * 13 ^ b) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  exact cov13 j k


/- ### Assembly of the cases -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma inv_step {u s q e : ℕ} (h : 1093 * u ≤ s) : 1093 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1093 * (u * q ^ e) = (1093 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 729 * u)
    (hs : ∑ d ∈ (729 * u).divisors, d = s) :
    ∑ d ∈ (729 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 729 * (u * q ^ e) = 729 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 729 * u) : ¬ q ∣ 729 * (u * p ^ k) := by
  rw [show 729 * (u * p ^ k) = 729 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 729 * (7 ^ a * 13 ^ b) := by
  rw [show 729 * (7 ^ a * 13 ^ b) = 3 ^ 6 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sig_zero (a b : ℕ) :
    ∑ d ∈ (729 * (7 ^ a * 13 ^ b)).divisors, d = 1093 * sigmaPE 7 a * sigmaPE 13 b := by
  rw [show 729 * (7 ^ a * 13 ^ b) = 729 * 7 ^ a * 13 ^ b by ring]
  have h7 : ¬ 13 ∣ 729 * 7 ^ a := by
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp hd with h | h
    · norm_num at h
    · exact not_dvd_pow (by norm_num) (by norm_num) (by norm_num) h
  rw [sig_mul_pow (by norm_num) h7, sig_mul_pow (by norm_num) (by norm_num), sig729]

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 637 ≤ u0) (hS0 : ∑ d ∈ (729 * u0).divisors, d = S0) (hinv0 : 1093 * u0 ≤ S0)
    (hcov0 : Cov (729 * u0)) (h464 : 464373 ∣ 729 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 729 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hhard : HGood 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 729 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hI1 := inv_step (q := q1) (e := e1) hinv0
  have hI2 := inv_step (q := q2) (e := e2) hI1
  have hI3 := inv_step (q := q3) (e := e3) hI2
  have hI4 := inv_step (q := q4) (e := e4) hI3
  have hb1 : 637 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 637 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 637 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 637 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 729 * u0 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 729 * u0 ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 729 * (u0 * q1 ^ e1) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 729 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 729 * u0) (by omega)
  have hP1 := propsum (N := 729 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h464 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hNB : NB = 10 ^ 21 := rfl
  have h3 : ∀ u, 3 ∣ 729 * u := fun u => ⟨243 * u, by ring⟩
  by_cases L1 : 22 * q1 + 19 ≤ ∑ d ∈ (729 * u0).properDivisors, d
  swap
  · have hq : 10539 ≤ q1 := by omega
    have : 637 * 10539 * 10539 * 10539 * 10539 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu0 (le_trans hq g1))
        (le_trans (by omega) g2)) (le_trans (by omega) g3)) (le_trans (by omega) g4)
    omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 729 * u0 * q1 ^ e1 = 729 * (u0 * q1 ^ e1) by ring] at cov1
  by_cases L2 : 22 * q2 + 19 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1)).properDivisors, d
  swap
  · have hq : 179170 ≤ q2 := by omega
    have : 637 * 17 * 179170 * 179170 * 179170 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 (le_trans hq g2))
        (le_trans (by omega) g3)) (le_trans (by omega) g4)
    omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 729 * (u0 * q1 ^ e1) * q2 ^ e2 = 729 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  by_cases L3 : 22 * q3 + 19 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d
  swap
  · have hq : 3404243 ≤ q3 := by omega
    have : 637 * 17 * 19 * 3404243 * 3404243 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul hb2 (le_trans hq g3)) (le_trans (by omega) g4)
    omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  by_cases L4 : 22 * q4 + 19 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d
  · have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
      729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
    obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
    exact finish T hT hs
  · exact hhard hinv0 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl
      ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
        hd3, hAb, hn, by omega⟩

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hroot : Good 4 (7 ^ a * 13 ^ b) (1093 * sigmaPE 7 a * sigmaPE 13 b) 17 NB)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 637 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by norm_num) ha))
      (le_trans (by norm_num : 13 ≤ 13 ^ 1) (Nat.pow_le_pow_right (by norm_num) hb))
  have hinv0 : 1093 * (7 ^ a * 13 ^ b) ≤ 1093 * sigmaPE 7 a * sigmaPE 13 b := by
    calc 1093 * (7 ^ a * 13 ^ b) = 1093 * 7 ^ a * 13 ^ b := by ring
      _ ≤ 1093 * sigmaPE 7 a * sigmaPE 13 b :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (sigmaPE_ge_pow 7 a)) (sigmaPE_ge_pow 13 b)
  have hcov0 := covM0 ha hb
  rw [mul_assoc] at hcov0
  have h464 : 464373 ∣ 729 * (7 ^ a * 13 ^ b) := by
    have := Nat.mul_dvd_mul_left 729 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 13 hb))
    simpa using this
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by norm_num)) (Nat.Coprime.pow_left b (by norm_num))
  exact core_gen hu0 (sig_zero a b) hinv0 hcov0 h464 (fun q hq h => nd_zero hq h) hcop hroot
    (hard_root ha hb) hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma good_eq {u s u' s' : ℕ} (hu : u = u') (hs : s = s') (h : Good 4 u' s' 17 NB) :
    Good 4 u s 17 NB := hu ▸ hs ▸ h

private lemma root_good {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Good 4 (7 ^ a * 13 ^ b) (1093 * sigmaPE 7 a * sigmaPE 13 b) 17 NB := by
  by_cases hbig : NB ≤ 729 * (7 ^ a * 13 ^ b) * 17 ^ 4
  · exact good_of_big hbig
  have hb1 : 13 ^ 1 ≤ 13 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have ha2 : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have ha' : a ≤ 14 := by
    by_contra h
    apply hbig
    have h1 : 7 ^ 15 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : NB ≤ 729 * (7 ^ 15 * 13 ^ 1) * 17 ^ 4 := by decide +kernel
    exact le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 hb1)))
  have hb' : b ≤ 10 := by
    by_contra h
    apply hbig
    have h1 : 13 ^ 11 ≤ 13 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : NB ≤ 729 * (7 ^ 2 * 13 ^ 11) * 17 ^ 4 := by decide +kernel
    exact le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha2 h1)))
  clear hb1 ha2
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_8281_11401083_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_1399489_1927655241_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_236513641_325774607943_17
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_6755066100601_9304448725736403_17
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_57967_80007600_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_9796423_13527405200_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_1655595487_2286137599600_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_279795637303_386357260453200_17
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_405769_560253219_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_68574961_94725654913_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_11589168409_16008678541199_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_1958569461121_2705466716323533_17
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_2840383_3921972552_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_480024727_663113402904_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_81124178863_112066465132392_17
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_19882681_27454007883_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_3360173089_4641827638841_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_567869252041_784470971270743_17
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_139178767_192178255200_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_23521211623_32492827290400_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_3975084764287_5491302514239200_17
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_164648481361_227449824851313_17
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_6819759583_9416736104952_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_1152539369527_1592148807777704_17
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_47738317081_65917152934683_17
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_8067775586689_11145041688262441_17
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_2339177536969_3229940495399619_17
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact good_eq (by norm_num) (by decide +kernel) g_4_16374242758783_22609583467997352_17
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    · exact good_of_okB (by decide +kernel)
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig
    · exact absurd (by decide +kernel) hbig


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

private lemma box (hH1 : Closes [(3,6,true),(7,1,true),(13,1,false)] 17 4 (10^21)) :
    Closes [(3,6,true),(7,1,false),(13,1,false)] 17 4 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha_lo, _⟩
  rcases h13 with ⟨_, rfl, hb_lo, _⟩
  change 1 ≤ a at ha_lo
  change 1 ≤ b at hb_lo
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst he3
  by_cases ha1 : a = 1
  · subst ha1
    exact hH1 _ ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, le_refl _, fun _ => rfl⟩
      (List.Forall₂.cons ⟨by norm_num, rfl, le_refl _, fun _ => rfl⟩
      (List.Forall₂.cons ⟨by norm_num, rfl, hb_lo, fun h => absurd h (by decide)⟩
      List.Forall₂.nil)), hys, hlen⟩ hpp
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  have ha2 : 2 ≤ a := by omega
  exact core ha2 hb_lo (root_good ha2 hb_lo) hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end S99

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun h => S99.box h
