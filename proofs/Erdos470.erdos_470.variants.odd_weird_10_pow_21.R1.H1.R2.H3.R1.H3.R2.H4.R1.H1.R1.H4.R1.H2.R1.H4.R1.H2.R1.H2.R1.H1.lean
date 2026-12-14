import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace Erdos470W2C2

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

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private def PP (A : ℕ) : Prop :=
  ∀ t, 12 ≤ t → t + 12 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 11]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [9]
  | 10 => [1, 9]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 12 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 45 % x = 0 ∧ x < 45 := by decide

private lemma shift_ok : ∀ b, b < 12 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 45 ∣ B) (hB : 45 ≤ B) (hb : b < 12) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 45 ≤ A) (hP0 : 45 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 23 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 24 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 12 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 12) q
  have hml := Nat.mod_lt (t - 12) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 12 ≤ a ∧ a ≤ 2 * q + 11 ∧
      (b < 12 → bad b = false) ∧ q * b + 12 ≤ t := by
    by_cases hbad : (t - 12) / q < 12 ∧ bad ((t - 12) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 12) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 12) / q) ≤ q * ((t - 12) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 12) / q - shf ((t - 12) / q)) =
          q * ((t - 12) / q) - q * shf ((t - 12) / q) := Nat.mul_sub _ _ _
      exact ⟨12 + (t - 12) % q + q * shf ((t - 12) / q), (t - 12) / q - shf ((t - 12) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨12 + (t - 12) % q, (t - 12) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 12) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 12 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 12 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 45 ≤ A) (hP0 : 45 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 23 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 24 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

private lemma grow' {A q : ℕ} (hA : 34543665 ≤ A) (hP0 : 45 ∣ A) (hP : PP A)
    (hr : 1938 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 15 ≤ q)
    (h1 : 2 * q + 23 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1938 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 24 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1938 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 15 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 34543665 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1938 * A) = 1938 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step (by omega) hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1938 * (A * q ^ e) = (1938 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 34543665 ≤ A) (hP0 : 45 ∣ A) (hP : PP A)
    (hr : 1938 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 15 ≤ q) (hs : 3 * q + 25 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1938 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 25 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 25 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

private lemma finish {A r e : ℕ} (hA : 34543665 ≤ A) (hP0 : 45 ∣ A) (hP : PP A)
    (hr0 : 1938 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 23 ≤ r) (he : 0 < e)
    (hg1 : 6 ∣ ∑ d ∈ A.divisors, d) (hg2 : 6 ∣ 2 * A)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : 6 ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : 6 ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : 6 ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : 6 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * 6 ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 23 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 45 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 45 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 12 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad (by decide : holesOK 6 = true) gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 24) ||
    containedB [(12, S - P - 12)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1938 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1938 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private def PF (b2 : ℕ) : ℕ := 3 ^ 12 * 5 * 13 ^ b2

private def SF (b2 : ℕ) : ℕ := sigmaPE 3 12 * sigmaPE 5 1 * sigmaPE 13 b2

private lemma sigPF (b2 : ℕ) : ∑ d ∈ (PF b2).divisors, d = SF b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 12 * 5) (q := 13) (by norm_num)
      (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)) b2,
    show (3 ^ 12 * 5 : ℕ) = 3 ^ 12 * 5 ^ 1 by ring,
    sig_mul_pow (A := 3 ^ 12) (q := 5) (by norm_num)
      (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b2 q : ℕ} (hq : q.Prime) (h : 13 < q) : ¬ q ∣ PF b2 := by
  unfold PF
  have h5 : ¬ q ∣ 5 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) h5)
    (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b2 : ℕ} (hb2 : 1 ≤ b2) : 34543665 ≤ PF b2 := by
  unfold PF
  calc (34543665 : ℕ) = 3 ^ 12 * 5 * 13 ^ 1 := by norm_num
    _ ≤ 3 ^ 12 * 5 * 13 ^ b2 := by gcongr <;> omega

private lemma P0_dvd {b2 : ℕ} (hb2 : 1 ≤ b2) : 45 ∣ PF b2 := by
  unfold PF
  have h1 : 45 ∣ 3 ^ 12 * 5 := by decide
  exact Dvd.dvd.mul_right h1 _

private def B1 : PLift (baseOK (PF 1) (SF 1) [(3, 12), (5, 1), (13, 1)] = true) := ⟨by decide +kernel⟩
private def B2 : PLift (baseOK (PF 2) (SF 2) [(3, 12), (5, 1), (13, 2)] = true) := ⟨by decide +kernel⟩
private def B3 : PLift (baseOK (PF 3) (SF 3) [(3, 12), (5, 1), (13, 3)] = true) := ⟨by decide +kernel⟩
private def B4 : PLift (baseOK (PF 4) (SF 4) [(3, 12), (5, 1), (13, 4)] = true) := ⟨by decide +kernel⟩
private def B5 : PLift (baseOK (PF 5) (SF 5) [(3, 12), (5, 1), (13, 5)] = true) := ⟨by decide +kernel⟩
private def B6 : PLift (baseOK (PF 6) (SF 6) [(3, 12), (5, 1), (13, 6)] = true) := ⟨by decide +kernel⟩
private def B7 : PLift (baseOK (PF 7) (SF 7) [(3, 12), (5, 1), (13, 7)] = true) := ⟨by decide +kernel⟩

private lemma base_all {b2 : ℕ} (hb2 : 1 ≤ b2) (hb2_le : b2 ≤ 7) :
    PP (PF b2) ∧ 1938 * PF b2 ≤ 1000 * ∑ d ∈ (PF b2).divisors, d := by
  interval_cases b2
  · exact pp_of_baseOK (sigPF 1) B1.down
  · exact pp_of_baseOK (sigPF 2) B2.down
  · exact pp_of_baseOK (sigPF 3) B3.down
  · exact pp_of_baseOK (sigPF 4) B4.down
  · exact pp_of_baseOK (sigPF 5) B5.down
  · exact pp_of_baseOK (sigPF 6) B6.down
  · exact pp_of_baseOK (sigPF 7) B7.down

private lemma sig_ab_b1_ge2 : 2 * (3 ^ 12 * 5 ^ 2 * 13) ≤ ∑ d ∈ (3 ^ 12 * 5 ^ 2 * 13 : ℕ).divisors, d := by
  have h : ∑ d ∈ (3 ^ 12 * 5 ^ 2 * 13 : ℕ).divisors, d = sigmaPE 3 12 * sigmaPE 5 2 * sigmaPE 13 1 := by
    rw [show (3 ^ 12 * 5 ^ 2 * 13 : ℕ) = 3 ^ 12 * 5 ^ 2 * 13 ^ 1 by ring,
      sig_mul_pow (A := 3 ^ 12 * 5 ^ 2) (q := 13) (by norm_num)
        (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) 1,
      sig_mul_pow (A := 3 ^ 12) (q := 5) (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rw [h]
  decide +kernel

private lemma mainC {b1 b2 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ}
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 15 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hlt : 3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21)
    (hw : (3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) :
    False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l2 : 17 ≤ q2 := by omega
  have l3 : 19 ≤ q3 := by omega
  have l4 : 21 ≤ q4 := by omega
  have l5 : 23 ≤ q5 := by omega
  by_cases hb1_2 : 2 ≤ b1
  · have hdvd : 3 ^ 12 * 5 ^ 2 * 13 ∣ 3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
      have h0 : 3 ^ 12 * 5 ^ 2 * 13 ∣ 3 ^ 12 * 5 ^ b1 * 13 ^ b2 := by
        rw [show (3 ^ 12 * 5 ^ 2 * 13 : ℕ) = 3 ^ 12 * 5 ^ 2 * 13 ^ 1 by ring]
        exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1_2)) (pow_dvd_pow 13 hb2)
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right h0 _) _) _) _) _
    have hlt_d : 3 ^ 12 * 5 ^ 2 * 13 < 3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
      have h1 : 3 ^ 12 * 5 ^ 2 * 13 ≤ 3 ^ 12 * 5 ^ b1 * 13 ^ b2 := by
        calc 3 ^ 12 * 5 ^ 2 * 13 = 3 ^ 12 * 5 ^ 2 * 13 ^ 1 := by ring
          _ ≤ 3 ^ 12 * 5 ^ b1 * 13 ^ b2 := by gcongr <;> omega
      have h2 : 2 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (show 15 ≤ q1 ^ f1 by omega) (show 17 ≤ q2 ^ f2 by omega))
          (show 19 ≤ q3 ^ f3 by omega)) (show 21 ≤ q4 ^ f4 by omega))
          (show 23 ≤ q5 ^ f5 by omega)
        omega
      have hmul : (3 ^ 12 * 5 ^ 2 * 13) * 2 ≤
          (3 ^ 12 * 5 ^ b1 * 13 ^ b2) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
        Nat.mul_le_mul h1 h2
      have heq : 3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 =
          (3 ^ 12 * 5 ^ b1 * 13 ^ b2) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
      omega
    exact nd_contra hdef hdvd hlt_d sig_ab_b1_ge2
  have hb1_eq : b1 = 1 := by omega
  subst hb1_eq
  have hNeq : 3 ^ 12 * 5 ^ 1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 =
      PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
    unfold PF; ring
  rw [hNeq] at hlt hw hdef
  have hP := P0_le hb2
  have hPd := P0_dvd hb2
  have hb2_le : b2 ≤ 7 := by
    by_contra hc
    have h1 : PF 8 ≤ PF b2 := by unfold PF; gcongr <;> omega
    have h2 : 15 * 17 * 19 * 21 * 23 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (show 15 ≤ q1 ^ f1 by omega) (show 17 ≤ q2 ^ f2 by omega))
        (show 19 ≤ q3 ^ f3 by omega)) (show 21 ≤ q4 ^ f4 by omega))
        (show 23 ≤ q5 ^ f5 by omega)
    have h3 : PF 8 * (15 * 17 * 19 * 21 * 23) ≤ PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
      calc PF 8 * (15 * 17 * 19 * 21 * 23)
          ≤ PF b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul h1 h2
        _ = PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
    have h4 : 10 ^ 21 ≤ PF 8 * (15 * 17 * 19 * 21 * 23) := by norm_num [PF]
    omega
  have sz0 : PF b2 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b2 * q1 ^ 5 = PF b2 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (show q1 ≤ q1 ^ f1 by omega) (show q1 ≤ q2 ^ f2 by omega))
          (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
          (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b2 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b2 * q1 ^ f1 * q2 ^ 4 = PF b2 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (show q2 ≤ q2 ^ f2 by omega) (show q2 ≤ q3 ^ f3 by omega))
          (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (show q3 ≤ q3 ^ f3 by omega) (show q3 ≤ q4 ^ f4 by omega))
          (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (show q4 ≤ q4 ^ f4 by omega) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 34543665 * 15 ≤ PF b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 15 ≤ q1 ^ f1 by omega)
  have M2 : 34543665 * 15 * 17 ≤ PF b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 17 ≤ q2 ^ f2 by omega)
  have M3 : 34543665 * 15 * 17 * 19 ≤ PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 19 ≤ q3 ^ f3 by omega)
  have M4 : 34543665 * 15 * 17 * 19 * 21 ≤ PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 21 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b2 * q1 ^ f1 * q2 ^ f2 :=
    ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  obtain ⟨PB, RB⟩ := base_all hb2 hb2_le
  have g0_1 : 6 ∣ ∑ d ∈ (PF b2).divisors, d := by
    rw [sigPF]; unfold SF
    have h6 : 6 ∣ sigmaPE 5 1 := by decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h6 _) _
  have g0_2 : 6 ∣ 2 * PF b2 := by
    have h3 : 3 ∣ PF b2 := dvd_trans (by decide : 3 ∣ 45) hPd
    rcases h3 with ⟨u, hu⟩
    exact ⟨u, by omega⟩
  have G1 := grow hP hPd PB RB hp1 nd1 l1 (size_ok (QB := 500) sz0 hP (by norm_num) (by norm_num)) f1
  have c1 := carry (e := f1) hp1 nd1 g0_1 g0_2
  have G2 := grow (by omega) (Dvd.dvd.mul_right hPd _) G1.1 G1.2 hp2 nd2 (by omega)
    (size_ok (QB := 1200) sz1 M1 (by norm_num) (by norm_num)) f2
  have c2 := carry (e := f2) hp2 nd2 c1.1 c1.2
  have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) G2.1 G2.2 hp3 nd3 (by omega)
    (size_ok (QB := 4900) sz2 M2 (by norm_num) (by norm_num)) f3
  have c3 := carry (e := f3) hp3 nd3 c2.1 c2.2
  have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
    (size_ok (QB := 78000) sz3 M3 (by norm_num) (by norm_num)) f4
  have c4 := carry (e := f4) hp4 nd4 c3.1 c3.2
  exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) _) _)
    G4.1 G4.2 hp5 nd5 l5 hf5 c4.1 c4.2 hw.1 hdef)

end Erdos470W2C2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1]
  intro xs ys hm _hpw
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩, ⟨-, rfl, hb2⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hc1, -, hp1, -, hf1, hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := ht
  suffices H : ∀ N : ℕ, N = 3 ^ 12 * 5 ^ b1 * 13 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 →
      N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact H _ (by simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hlt hw hdef
  exact Erdos470W2C2.mainC hb1 hb2 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 hlt hw hdef
