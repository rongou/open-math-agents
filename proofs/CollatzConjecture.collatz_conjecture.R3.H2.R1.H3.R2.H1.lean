import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2.H1 (Krasikov-Type Square-Root Predecessor Bound)
-- Credit: @Twalways

/-!
# Krasikov-Type Square-Root Predecessor Growth (`P_b(X) >= sqrt(X / (2000 * b))`)

We prove unconditionally for every `b` with `b % 6 = 5` and every `X > b` that
`X <= (2000 * b) * (#{m < X | m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t, collatzStep^[t] m = b})^2`:

1. **Suffix-free inverse Syracuse word system (`allWords`, 26 words, max depth 3, max `e = 8`)**:
   Every word `w ∈ allWords` satisfies `2 ^ w.sum > 3 ^ w.length`, and its reversed exponent
   sequence is uniquely parsed by the forward Syracuse map (`q22`, `q14`).
2. **Exact mod-81 eigen-q4 certificate (`q4`, `q43`)**:
   For every residue `r < 81` with `r % 3 ≠ 0`,
   `1000 * q4 r <= ∑_{w ∈ q12 r} q11 w * q2 (q5 w 81 r)`,
   where `q11 w = Nat.sqrt (1000000 * 3 ^ w.length / 2 ^ w.sum)` satisfies
   `(q11 w : ℝ) / 1000 <= sqrt (3 ^ w.length / 2 ^ w.sum)`.
3. **Disjoint subtree induction (`q33`)**:
   Strong induction on `X - x` produces a finite predecessor tree `S ⊆ [x, X)` with
   `q14 z ∈ S ∧ q14 z < z` for every `z ∈ S \ {x}`, guaranteeing pairwise disjointness of
   child subtrees via a 10-line descent on `q14` and yielding
   `(q4 (x % 81) / (100 * sqrt 86)) * sqrt (X / x) <= S.card`.
-/

open CollatzConjecture

private def q13 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then q13 ((n + 1) / 2) else n + 1

private def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

private lemma q35 {x : ℕ} (hx : x % 2 = 1) : q13 x = x := by
  cases x with
  | zero => omega
  | succ k =>
    conv_lhs => unfold q13
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma q42 {x : ℕ} (hx : x % 2 = 1) : v2 x = 0 := by
  cases x with
  | zero => omega
  | succ k =>
    conv_lhs => unfold v2
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma q34 {m : ℕ} (hm : 0 < m) : q13 (2 * m) = q13 m := by
  cases h : 2 * m with
  | zero => omega
  | succ k =>
    conv_lhs => unfold q13
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]

private lemma q41 {m : ℕ} (hm : 0 < m) : v2 (2 * m) = 1 + v2 m := by
  cases h : 2 * m with
  | zero => omega
  | succ k =>
    conv_lhs => unfold v2
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]

private lemma q9 : ∀ k x : ℕ, x % 2 = 1 → q13 (2 ^ k * x) = x
  | 0, x, hx => by simpa using q35 hx
  | k + 1, x, hx => by
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) (by omega)
    rw [pow_succ', mul_assoc, q34 hpos]
    exact q9 k x hx

private lemma q19 : ∀ k x : ℕ, x % 2 = 1 → v2 (2 ^ k * x) = k
  | 0, x, hx => by simpa using q42 hx
  | k + 1, x, hx => by
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) (by omega)
    rw [pow_succ', mul_assoc, q41 hpos, q19 k x hx]
    omega

private def syr (y : ℕ) : ℕ := q13 (3 * y + 1)
private def q36 (y : ℕ) : ℕ := v2 (3 * y + 1)

private def q3 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z => q36 z :: q3 k (syr z)

private lemma q37 (a b z : ℕ) :
    q3 (a + b) z = q3 a z ++ q3 b (syr^[a] z) := by
  induction a generalizing z with
  | zero => simp [q3]
  | succ a ih =>
    rw [Nat.succ_add, q3, q3, List.cons_append, ih (syr z), Function.iterate_succ_apply]

private lemma q15 : ∀ e x : ℕ, collatzStep^[e] (2 ^ e * x) = x
  | 0, x => by simp
  | e + 1, x => by
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (e + 1) * x) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have hstep : collatzStep (2 ^ (e + 1) * x) = 2 ^ e * x := by
      simp only [collatzStep, if_pos he]
      rw [pow_succ', mul_assoc]
      omega
    rw [hstep]
    exact q15 e x

private lemma q25 {c x e : ℕ} (hc : c % 2 = 1) (h3 : 3 * c + 1 = 2 ^ e * x) :
    ∃ t : ℕ, collatzStep^[t] c = x := by
  refine ⟨e + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have ho : ¬ Even c := by rw [Nat.even_iff]; omega
  have hstep : collatzStep c = 2 ^ e * x := by
    simp only [collatzStep, if_neg ho, h3]
  rw [hstep]
  exact q15 e x

private def q1 (e x : ℕ) : ℕ := (2 ^ e * x - 1) / 3

private def q0 : List ℕ → ℕ → ℕ
  | [], x => x
  | e :: es, x => q0 es (q1 e x)

private def allWords : List (List ℕ) :=
  [[3, 1, 1], [4, 1, 1], [5, 1, 1], [6, 1, 1], [7, 1, 1], [8, 1, 1],
   [2, 2, 1], [3, 2, 1], [4, 2, 1], [5, 2, 1], [6, 2, 1], [7, 2, 1], [8, 2, 1],
   [3, 1], [4, 1], [5, 1], [6, 1], [7, 1], [8, 1],
   [2], [3], [4], [5], [6], [7], [8]]

private def weightTable : List ℕ :=
  [0, 91, 39, 0, 67, 55, 0, 43, 33, 0, 81, 79, 0, 39, 60, 0, 46, 25,
   0, 69, 50, 0, 50, 54, 0, 30, 27, 0, 91, 36, 0, 60, 65, 0, 36, 34,
   0, 100, 63, 0, 35, 60, 0, 39, 30, 0, 84, 70, 0, 68, 43, 0, 38, 21,
   0, 80, 37, 0, 58, 69, 0, 43, 27, 0, 96, 66, 0, 37, 51, 0, 48, 30,
   0, 78, 49, 0, 61, 50, 0, 35, 25]

private def q4 (r : ℕ) : ℕ := weightTable.getD (r % 81) 0

private def q5 : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], m, v => if 3 ≤ m ∧ v % 3 ≠ 0 then some (m, v) else none
  | e :: es, m, v =>
      if 3 ≤ m ∧ 1 ≤ e ∧ (2 ^ e * v) % 3 = 1 then
        let m' := m / 3
        let v' := ((2 ^ e * v - 1) / 3) % m'
        q5 es m' v'
      else none

private def q2 (m' v' : ℕ) : ℕ :=
  (List.range (81 / m')).foldl (fun acc j => min acc (q4 (v' + j * m'))) 100

private def q11 (w : List ℕ) : ℕ :=
  match w.length, w.sum with
  | 1, 2 => 866
  | 1, 3 => 612
  | 1, 4 => 433
  | 1, 5 => 306
  | 1, 6 => 216
  | 1, 7 => 153
  | 1, 8 => 108
  | 2, 4 => 750
  | 2, 5 => 530
  | 2, 6 => 375
  | 2, 7 => 265
  | 2, 8 => 187
  | 2, 9 => 132
  | 3, 5 => 918
  | 3, 6 => 649
  | 3, 7 => 459
  | 3, 8 => 324
  | 3, 9 => 229
  | 3, 10 => 162
  | 3, 11 => 114
  | _, _ => 0

private lemma q40 :
    ∀ w ∈ allWords, (q11 w) ^ 2 * 2 ^ w.sum ≤ 1000000 * 3 ^ w.length := by
  decide

private def q12 (r : ℕ) : List (List ℕ) :=
  allWords.filter (fun w => (q5 w 81 r).isSome)

private def q26 (r : ℕ) (w : List ℕ) : ℕ :=
  match q5 w 81 r with
  | some (m', v') => q11 w * q2 m' v'
  | none => 0

private def q29 (r : ℕ) : ℕ :=
  (q12 r).foldl (fun acc w => acc + q26 r w) 0

private lemma q38 :
    ∀ r : Fin 81, r.val % 3 ≠ 0 → 21 ≤ q4 r.val ∧ q4 r.val ≤ 100 := by
  decide

private lemma q39 : ∀ r : Fin 81, q4 r.val ≤ 100 := by
  decide

private lemma allWords_nodup : allWords.Nodup := by
  decide

private lemma q43 :
    ∀ r : Fin 81, r.val % 3 ≠ 0 → 1000 * q4 r.val ≤ q29 r.val := by
  decide +kernel

private lemma q27 :
    ∀ w ∈ allWords, 2 ^ w.sum < 86 * 3 ^ w.length := by
  decide

private def q22 (z : ℕ) : ℕ :=
  let e1 := q36 z
  if 2 ≤ e1 then 1
  else
    let e2 := q36 (syr z)
    if 3 ≤ e2 then 2
    else 3

private def q14 (z : ℕ) : ℕ := syr^[q22 z] z

private lemma q28 (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc j => min acc (f j)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min init (f a))) (min_le_left _ _)

private lemma q30 (l : List ℕ) (f : ℕ → ℕ) (init x : ℕ) (hx : x ∈ l) :
    l.foldl (fun acc j => min acc (f j)) init ≤ f x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (q28 t f (min init (f x))) (min_le_right _ _)
    · exact ih (min init (f a)) ht

private lemma q31 {m' v' y : ℕ} (hdvd : m' ∣ 81) (hm' : 0 < m')
    (hmod : y % m' = v') :
    q2 m' v' ≤ q4 (y % 81) := by
  have h81 : y % 81 % m' = v' := by
    rw [Nat.mod_mod_of_dvd y hdvd, hmod]
  have hlt81 : y % 81 < 81 := Nat.mod_lt y (by decide)
  have hmul : 81 = m' * (81 / m') := (Nat.mul_div_cancel' hdvd).symm
  have hdm : m' * ((y % 81) / m') + (y % 81) % m' = y % 81 := Nat.div_add_mod (y % 81) m'
  have hj_lt : (y % 81) / m' < 81 / m' := by
    by_contra hge
    have hmul_le : m' * (81 / m') ≤ m' * ((y % 81) / m') := Nat.mul_le_mul_left m' (by omega)
    omega
  have hy_eq : y % 81 = v' + ((y % 81) / m') * m' := by
    rw [h81] at hdm
    have hcomm : m' * ((y % 81) / m') = ((y % 81) / m') * m' := mul_comm _ _
    omega
  have hmem : (y % 81) / m' ∈ List.range (81 / m') := List.mem_range.mpr hj_lt
  have hle := q30 (List.range (81 / m')) (fun k => q4 (v' + k * m')) 100 ((y % 81) / m') hmem
  rw [← hy_eq] at hle
  exact hle

private lemma q10 {e m x : ℕ} (hm3 : 3 ∣ m) (he : 1 ≤ e)
    (hx_odd : x % 2 = 1) (hx_ge : 2 ≤ x) (hmod : (2 ^ e * (x % m)) % 3 = 1) :
    3 * q1 e x + 1 = 2 ^ e * x ∧
    q1 e x % 2 = 1 ∧
    1 ≤ q1 e x ∧
    q1 e x % (m / 3) = ((2 ^ e * (x % m) - 1) / 3) % (m / 3) := by
  have h3x : (2 ^ e * x) % 3 = 1 := by
    have hxm : x % 3 = (x % m) % 3 := (Nat.mod_mod_of_dvd x hm3).symm
    calc (2 ^ e * x) % 3 = ((2 ^ e % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ _
      _ = ((2 ^ e % 3) * ((x % m) % 3)) % 3 := by rw [hxm]
      _ = (2 ^ e * (x % m)) % 3 := (Nat.mul_mod _ _ _).symm
      _ = 1 := hmod
  have h2e : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have h2ex : 4 ≤ 2 ^ e * x := by nlinarith only [h2e, hx_ge]
  have heq : 3 * q1 e x + 1 = 2 ^ e * x := by
    unfold q1
    omega
  have h2even : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hodd : q1 e x % 2 = 1 := by
    obtain ⟨t, ht⟩ := h2even
    rw [ht, mul_assoc] at heq
    omega
  have hge1 : 1 ≤ q1 e x := by omega
  have hcong : q1 e x % (m / 3) = ((2 ^ e * (x % m) - 1) / 3) % (m / 3) := by
    have hxm_pos : 1 ≤ x % m := by
      by_contra h0
      have hz : x % m = 0 := by omega
      rw [hz, mul_zero] at hmod
      omega
    have h2ev : 2 ≤ 2 ^ e * (x % m) := by nlinarith only [h2e, hxm_pos]
    have hdiv_v : 3 * ((2 ^ e * (x % m) - 1) / 3) + 1 = 2 ^ e * (x % m) := by omega
    have hdm : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hm_eq : 3 * (m / 3) = m := Nat.mul_div_cancel' hm3
    have hdiff : q1 e x = (2 ^ e * (x % m) - 1) / 3 + (m / 3) * (2 ^ e * (x / m)) := by
      have h3eq : 3 * q1 e x =
          3 * ((2 ^ e * (x % m) - 1) / 3 + (m / 3) * (2 ^ e * (x / m))) := by
        have h1 : 2 ^ e * x = 2 ^ e * (x % m) + 3 * ((m / 3) * (2 ^ e * (x / m))) := by
          calc 2 ^ e * x = 2 ^ e * (m * (x / m) + x % m) := by rw [hdm]
            _ = 2 ^ e * (x % m) + m * (2 ^ e * (x / m)) := by ring
            _ = 2 ^ e * (x % m) + 3 * ((m / 3) * (2 ^ e * (x / m))) := by
                congr 1
                rw [← mul_assoc 3 (m / 3), hm_eq]
        omega
      omega
    rw [hdiff, Nat.add_mul_mod_self_left]
  exact ⟨heq, hodd, hge1, hcong⟩

private lemma q20 :
    ∀ m : Fin 82, m.val ∣ 81 → 3 ≤ m.val → 3 ∣ m.val := by
  decide

private lemma q7 :
    ∀ (w : List ℕ) (m m' v' x : ℕ),
      m ∣ 81 → 3 ^ w.length ∣ m → x % 2 = 1 → 2 ≤ x →
      q5 w m (x % m) = some (m', v') →
      let z := q0 w x
      z % 2 = 1 ∧
      ¬ 3 ∣ z ∧
      m' = m / 3 ^ w.length ∧
      z % m' = v' ∧
      3 ^ w.length * z ≤ 2 ^ w.sum * x ∧
      syr^[w.length] z = x ∧
      q3 w.length z = w.reverse ∧
      (∃ t : ℕ, collatzStep^[t] z = x) := by
  intro w
  induction w with
  | nil =>
    intro m m' v' x hm81 _ hx_odd _ hmod
    simp only [q5] at hmod
    split_ifs at hmod with hcond
    injection hmod with hpair
    have hm' : m' = m := (Prod.mk.inj hpair).1.symm
    have hv' : v' = x % m := (Prod.mk.inj hpair).2.symm
    have hle81 : m ≤ 81 := Nat.le_of_dvd (by decide) hm81
    have h3m : 3 ∣ m := q20 ⟨m, Nat.lt_succ_of_le hle81⟩ hm81 hcond.1
    have h3x : ¬ 3 ∣ x := by
      intro hdvd
      have h0 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h1 : (x % m) % 3 = 0 := by rw [Nat.mod_mod_of_dvd x h3m]; exact h0
      exact hcond.2 h1
    exact ⟨hx_odd, h3x, by simpa using hm', by rw [hm', hv']; rfl,
      by simp [q0], by simp [q0], by simp [q3], ⟨0, rfl⟩⟩
  | cons e es ih =>
    intro m m' v' x hm81 hpowm hx_odd hx_ge hmod
    simp only [q5] at hmod
    split_ifs at hmod with hcond
    have h3m : 3 ∣ m := dvd_trans (by simp [pow_succ'] : 3 ∣ 3 ^ (es.length + 1)) hpowm
    have hstep := q10 h3m hcond.2.1 hx_odd hx_ge hcond.2.2
    obtain ⟨h3y, hy_odd, hy_ge1, hy_mod⟩ := hstep
    set y := q1 e x
    have hy_ge2 : 2 ≤ y := by
      by_contra hlt
      have hy1 : y = 1 := by omega
      rw [hy1] at h3y
      have h2e : 2 ≤ 2 ^ e := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hcond.2.1
      have : 2 ^ e * x ≥ 2 * 3 := by
        have : 3 ≤ x := by omega
        nlinarith only [h2e, this]
      omega
    have hm'_81 : m / 3 ∣ 81 := dvd_trans (Nat.div_dvd_of_dvd h3m) hm81
    have hpow_m' : 3 ^ es.length ∣ m / 3 := by
      obtain ⟨q, hq⟩ := hpowm
      refine ⟨q, ?_⟩
      rw [List.length_cons, pow_succ', mul_assoc] at hq
      rw [hq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    rw [← hy_mod] at hmod
    have hrec := ih (m / 3) m' v' y hm'_81 hpow_m' hy_odd hy_ge2 hmod
    dsimp only at hrec
    obtain ⟨hz_odd, hz3, hm'eq, hz_mod, hscale, hsyr, hlist, t2, ht2⟩ := hrec
    set z := q0 es y
    have h3m' : m' = m / 3 ^ (es.length + 1) := by
      rw [hm'eq, Nat.div_div_eq_div_mul, pow_succ']
    have hscale' : 3 ^ (es.length + 1) * z ≤ 2 ^ (e + es.sum) * x := by
      calc 3 ^ (es.length + 1) * z
          = 3 * (3 ^ es.length * z) := by rw [pow_succ', mul_assoc]
        _ ≤ 3 * (2 ^ es.sum * y) := Nat.mul_le_mul_left 3 hscale
        _ = 2 ^ es.sum * (3 * y) := by ring
        _ ≤ 2 ^ es.sum * (2 ^ e * x) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (e + es.sum) * x := by rw [pow_add]; ring
    have hsyr_y : syr y = x := by
      unfold syr
      rw [h3y]
      exact q9 e x hx_odd
    have hexp_y : q36 y = e := by
      unfold q36
      rw [h3y]
      exact q19 e x hx_odd
    have hsyr' : syr^[es.length + 1] z = x := by
      rw [Function.iterate_succ_apply', hsyr, hsyr_y]
    have hlist' : q3 (es.length + 1) z = (e :: es).reverse := by
      rw [q37 es.length 1 z, hlist, hsyr, q3, q3, hexp_y, List.reverse_cons]
    obtain ⟨t1, ht1⟩ := q25 hy_odd h3y
    have hreach' : ∃ t : ℕ, collatzStep^[t] z = x := by
      refine ⟨t1 + t2, ?_⟩
      rw [Function.iterate_add_apply, ht2, ht1]
    exact ⟨hz_odd, hz3, h3m', hz_mod, hscale', hsyr', hlist', hreach'⟩

private lemma q23 {e1 e2 e3 x m' v' : ℕ} (hx_odd : x % 2 = 1) (hx5 : 5 ≤ x)
    (hmod : q5 [e1, e2, e3] 81 (x % 81) = some (m', v')) :
    3 * q1 e1 x + 1 = 2 ^ e1 * x ∧
    3 * q1 e2 (q1 e1 x) + 1 = 2 ^ e2 * q1 e1 x ∧
    3 * q1 e3 (q1 e2 (q1 e1 x)) + 1 = 2 ^ e3 * q1 e2 (q1 e1 x) := by
  simp only [q5] at hmod
  split_ifs at hmod with h1 h2 h3 h4
  have hs1 := q10 (by decide : 3 ∣ 81) h1.2.1 hx_odd (by omega) h1.2.2
  set y1 := q1 e1 x
  have hy1_ge2 : 2 ≤ y1 := by
    have h2e : 2 ≤ 2 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h1.2.1)
    have : 10 ≤ 2 ^ e1 * x := by nlinarith only [h2e, hx5]
    omega
  rw [← hs1.2.2.2] at h2 h3
  have hs2 := q10 (by decide : 3 ∣ 81 / 3) h2.2.1 hs1.2.1 hy1_ge2 h2.2.2
  set y2 := q1 e2 y1
  have hy2_ge2 : 2 ≤ y2 := by
    by_contra hlt
    have hy21 : y2 = 1 := by omega
    have h2e : 2 ≤ 2 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h2.2.1)
    have hy1_3 : 3 ≤ y1 := by have := hs1.2.1; omega
    have : 6 ≤ 2 ^ e2 * y1 := by nlinarith only [h2e, hy1_3]
    omega
  rw [← hs2.2.2.2] at h3
  have hs3 := q10 (by decide : 3 ∣ 81 / 3 / 3) h3.2.1 hs2.2.1 hy2_ge2 h3.2.2
  exact ⟨hs1.1, hs2.1, hs3.1⟩

private def q16 : List ℕ → Bool
  | [e1] => decide (2 ≤ e1)
  | [e1, e2] => decide (3 ≤ e1 ∧ e2 = 1)
  | [e1, e2, e3] => decide (5 ≤ e1 + e2 + e3 ∧ e2 ≤ 2 ∧ e3 = 1)
  | _ => false

private lemma q17 : ∀ w ∈ allWords, q16 w = true := by
  decide

private lemma q6 {w : List ℕ} (hw : w ∈ allWords) {x : ℕ}
    (hx5 : 5 ≤ x) (hx_odd : x % 2 = 1) (hvalid : (q5 w 81 (x % 81)).isSome = true) :
    x < q0 w x := by
  rcases Option.isSome_iff_exists.mp hvalid with ⟨⟨m', v'⟩, hmod⟩
  have hb := q17 w hw
  match w with
  | [e1] =>
    simp only [q16, decide_eq_true_eq] at hb
    have h2e : 4 ≤ 2 ^ e1 := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) hb
    simp only [q0, q1]
    have : 4 * x ≤ 2 ^ e1 * x := Nat.mul_le_mul_right x h2e
    omega
  | [e1, e2] =>
    simp only [q16, decide_eq_true_eq] at hb
    obtain ⟨he1, rfl⟩ := hb
    have h2e : 8 ≤ 2 ^ e1 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    simp only [q0, q1]
    have : 8 * x ≤ 2 ^ e1 * x := Nat.mul_le_mul_right x h2e
    omega
  | [e1, e2, e3] =>
    simp only [q16, decide_eq_true_eq] at hb
    obtain ⟨hsum, he2, rfl⟩ := hb
    obtain ⟨h1, h2, h3⟩ := q23 hx_odd hx5 hmod
    have h2sum : 32 ≤ 2 ^ (e1 + e2 + 1) := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ (e1 + e2 + 1) := Nat.pow_le_pow_right (by decide) hsum
    have h2e2 : 2 ^ (e2 + 1) ≤ 8 := by
      calc 2 ^ (e2 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 8 := by decide
    have hmul_eq : 2 ^ (e1 + e2 + 1) = 2 ^ e1 * 2 ^ e2 * 2 ^ 1 := by
      rw [pow_add, pow_add]
    have h27 : 27 * q1 1 (q1 e2 (q1 e1 x)) + (9 + 3 * 2 + 2 ^ (e2 + 1)) =
        2 ^ (e1 + e2 + 1) * x := by
      have hp : 2 ^ (e2 + 1) = 2 ^ e2 * 2 := by rw [pow_succ]
      rw [hmul_eq, hp]
      calc 27 * q1 1 (q1 e2 (q1 e1 x)) + (9 + 3 * 2 + 2 ^ e2 * 2)
          = 9 * (3 * q1 1 (q1 e2 (q1 e1 x)) + 1) + 6 + 2 ^ e2 * 2 := by ring
        _ = 9 * (2 ^ 1 * q1 e2 (q1 e1 x)) + 6 + 2 ^ e2 * 2 := by rw [h3]
        _ = 6 * (3 * q1 e2 (q1 e1 x) + 1) + 2 ^ e2 * 2 := by ring
        _ = 6 * (2 ^ e2 * q1 e1 x) + 2 ^ e2 * 2 := by rw [h2]
        _ = 2 * 2 ^ e2 * (3 * q1 e1 x + 1) := by ring
        _ = 2 * 2 ^ e2 * (2 ^ e1 * x) := by rw [h1]
        _ = 2 ^ e1 * 2 ^ e2 * 2 ^ 1 * x := by ring
    have hx32 : 32 * x ≤ 2 ^ (e1 + e2 + 1) * x := Nat.mul_le_mul_right x h2sum
    simp only [q0]
    omega
  | [] => simp [q16] at hb
  | _ :: _ :: _ :: _ :: _ => simp [q16] at hb

private lemma q18 {w : List ℕ} (hw : w ∈ allWords) {z : ℕ}
    (hlist : q3 w.length z = w.reverse) :
    q22 z = w.length := by
  simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [List.length_cons, List.length_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, q3, List.cons.injEq, and_true] at hlist
    simp only [q22, List.length_cons, List.length_nil]
    try (rcases hlist with ⟨h1, h2, h3⟩; simp [h1, h2])
    try (rcases hlist with ⟨h1, h2⟩; simp [h1, h2])
    try simp [hlist]

private lemma q8 {w : List ℕ} (hw : w ∈ allWords) {x : ℕ}
    (hx5 : 5 ≤ x) (hx_odd : x % 2 = 1) (hvalid : (q5 w 81 (x % 81)).isSome = true) :
    q14 (q0 w x) = x ∧ q22 (q0 w x) = w.length := by
  rcases Option.isSome_iff_exists.mp hvalid with ⟨⟨m', v'⟩, hmod⟩
  have hpow : 3 ^ w.length ∣ 81 := by
    have hle : w.length ≤ 3 := by
      simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hspec := q7 w 81 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
  dsimp only at hspec
  have hplen := q18 hw hspec.2.2.2.2.2.2.1
  refine ⟨?_, hplen⟩
  unfold q14
  rw [hplen]
  exact hspec.2.2.2.2.2.1

private lemma q24 {w : List ℕ} (hw : w ∈ allWords) :
    ((q11 w : ℝ) / 1000) ≤ Real.sqrt ((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) := by
  have hmul_nat : (q11 w) ^ 2 * 2 ^ w.sum ≤ 1000000 * 3 ^ w.length := q40 w hw
  have hmul_r : ((q11 w : ℝ) ^ 2) * (2 ^ w.sum : ℝ) ≤ (1000000 : ℝ) * (3 ^ w.length : ℝ) := by
    exact_mod_cast hmul_nat
  have hdiv_r : ((q11 w : ℝ) / 1000) ^ 2 ≤ (3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hmul_r]
  exact Real.le_sqrt_of_sq_le hdiv_r

private lemma q32 {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma q21 (r : ℕ) :
    q29 r = ∑ w ∈ (q12 r).toFinset, q26 r w := by
  unfold q29
  rw [q32, zero_add]
  have hnd : (q12 r).Nodup := allWords_nodup.filter _
  rw [List.sum_toFinset _ hnd]

private lemma q33 (X : ℕ) :
    ∀ d x : ℕ, d = X - x → 5 ≤ x → x < X → x % 2 = 1 → ¬ 3 ∣ x →
      ∃ S : Finset ℕ,
        (∀ z ∈ S, x ≤ z ∧ z < X ∧ z % 2 = 1 ∧ ¬ 3 ∣ z ∧
          (∃ t : ℕ, collatzStep^[t] z = x) ∧
          (z ≠ x → q14 z ∈ S ∧ q14 z < z)) ∧
        ((q4 (x % 81) : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (x : ℝ)) ≤ (S.card : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hd hx5 hxX hx_odd hx3
    have hrx3 : (x % 81) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 81)]
      exact fun h => hx3 (Nat.dvd_of_mod_eq_zero h)
    have hrx_lt : x % 81 < 81 := Nat.mod_lt x (by decide)
    have hw_le100 : q4 (x % 81) ≤ 100 := q39 ⟨x % 81, hrx_lt⟩
    by_cases hsmall : X ≤ 86 * x
    · refine ⟨{x}, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        subst hz
        exact ⟨le_rfl, hxX, hx_odd, hx3, ⟨0, rfl⟩, fun h => absurd rfl h⟩
      · simp only [Finset.card_singleton, Nat.cast_one]
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
        have hdiv : (X : ℝ) / (x : ℝ) ≤ 86 := by
          rw [div_le_iff₀ hx_pos]
          exact_mod_cast hsmall
        have hsq : Real.sqrt ((X : ℝ) / (x : ℝ)) ≤ Real.sqrt 86 := Real.sqrt_le_sqrt hdiv
        have hwR : (q4 (x % 81) : ℝ) ≤ 100 := by exact_mod_cast hw_le100
        have hsqrt86 : (0 : ℝ) < Real.sqrt 86 := Real.sqrt_pos.mpr (by norm_num)
        have hstep1 : ((q4 (x % 81) : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (x : ℝ)) ≤
            ((q4 (x % 81) : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt 86 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hstep2 : ((q4 (x % 81) : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt 86 =
            (q4 (x % 81) : ℝ) / 100 := by
          field_simp
        linarith only [hstep1, hstep2, hwR]
    · have hbig : 86 * x < X := by omega
      let V := (q12 (x % 81)).toFinset
      have hchild : ∀ w : List ℕ, w ∈ V →
          ∃ S : Finset ℕ,
            (∀ z ∈ S, q0 w x ≤ z ∧ z < X ∧ z % 2 = 1 ∧ ¬ 3 ∣ z ∧
              (∃ t : ℕ, collatzStep^[t] z = q0 w x) ∧
              (z ≠ q0 w x → q14 z ∈ S ∧ q14 z < z)) ∧
            ((q4 (q0 w x % 81) : ℝ) / (100 * Real.sqrt 86)) *
              Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) ≤ (S.card : ℝ) := by
        intro w hwV
        have hw_mem : w ∈ q12 (x % 81) := List.mem_toFinset.mp hwV
        have hw_all : w ∈ allWords := (List.mem_filter.mp hw_mem).1
        have hw_some : (q5 w 81 (x % 81)).isSome = true := (List.mem_filter.mp hw_mem).2
        rcases Option.isSome_iff_exists.mp hw_some with ⟨⟨m', v'⟩, hmod⟩
        have hpow : 3 ^ w.length ∣ 81 := by
          have hle : w.length ≤ 3 := by
            simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw_all
            rcases hw_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 := by omega
          rcases this with h | h | h | h <;> rw [h] <;> decide
        have hspec := q7 w 81 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
        dsimp only at hspec
        have hgt : x < q0 w x := q6 hw_all hx5 hx_odd hw_some
        have hlt86 : q0 w x < 86 * x := by
          have hsc := q27 w hw_all
          have h3pos : 0 < 3 ^ w.length := pow_pos (by decide) _
          have hmul : 3 ^ w.length * q0 w x < 3 ^ w.length * (86 * x) := by
            calc 3 ^ w.length * q0 w x ≤ 2 ^ w.sum * x := hspec.2.2.2.2.1
              _ < (86 * 3 ^ w.length) * x := Nat.mul_lt_mul_of_pos_right hsc (by omega)
              _ = 3 ^ w.length * (86 * x) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hyX : q0 w x < X := lt_trans hlt86 hbig
        have hd' : X - q0 w x < d := by omega
        exact ih (X - q0 w x) hd' (q0 w x) rfl (by omega) hyX hspec.1 hspec.2.1
      choose Sfun hSfun using hchild
      let Sbig : Finset ℕ := V.biUnion (fun w => if h : w ∈ V then Sfun w h else ∅)
      let S : Finset ℕ := insert x Sbig
      have hdisj : Set.PairwiseDisjoint (V : Set (List ℕ)) (fun w => if h : w ∈ V then Sfun w h else ∅) := by
        intro w1 hw1 w2 hw2 hne
        have hw1V : w1 ∈ V := hw1
        have hw2V : w2 ∈ V := hw2
        simp only [Function.onFun, dif_pos hw1V, dif_pos hw2V]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hcontra : ∀ n : ℕ, ∀ u : ℕ, u = n → u ∈ Sfun w1 hw1V → u ∈ Sfun w2 hw2V → w1 = w2 := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ihn =>
            intro u hu hu1 hu2
            have h1 := (hSfun w1 hw1V).1 u hu1
            have h2 := (hSfun w2 hw2V).1 u hu2
            have hw1_all : w1 ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hw1V)).1
            have hw1_some : (q5 w1 81 (x % 81)).isSome = true :=
              (List.mem_filter.mp (List.mem_toFinset.mp hw1V)).2
            have hw2_all : w2 ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hw2V)).1
            have hw2_some : (q5 w2 81 (x % 81)).isSome = true :=
              (List.mem_filter.mp (List.mem_toFinset.mp hw2V)).2
            have hgt1 : x < q0 w1 x := q6 hw1_all hx5 hx_odd hw1_some
            have hgt2 : x < q0 w2 x := q6 hw2_all hx5 hx_odd hw2_some
            have hp1 := q8 hw1_all hx5 hx_odd hw1_some
            have hp2 := q8 hw2_all hx5 hx_odd hw2_some
            by_cases heq1 : u = q0 w1 x
            · by_cases heq2 : u = q0 w2 x
              · have hy_eq : q0 w1 x = q0 w2 x := by omega
                rcases Option.isSome_iff_exists.mp hw1_some with ⟨⟨m1, v1⟩, hmod1⟩
                rcases Option.isSome_iff_exists.mp hw2_some with ⟨⟨m2, v2⟩, hmod2⟩
                have hpow1 : 3 ^ w1.length ∣ 81 := by
                  have hle : w1.length ≤ 3 := by
                    simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw1_all
                    rcases hw1_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  have : w1.length = 0 ∨ w1.length = 1 ∨ w1.length = 2 ∨ w1.length = 3 := by omega
                  rcases this with h | h | h | h <;> rw [h] <;> decide
                have hpow2 : 3 ^ w2.length ∣ 81 := by
                  have hle : w2.length ≤ 3 := by
                    simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw2_all
                    rcases hw2_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  have : w2.length = 0 ∨ w2.length = 1 ∨ w2.length = 2 ∨ w2.length = 3 := by omega
                  rcases this with h | h | h | h <;> rw [h] <;> decide
                have hs1 := q7 w1 81 m1 v1 x dvd_rfl hpow1 hx_odd (by omega) hmod1
                have hs2 := q7 w2 81 m2 v2 x dvd_rfl hpow2 hx_odd (by omega) hmod2
                dsimp only at hs1 hs2
                have hlen_eq : w1.length = w2.length := by
                  rw [← hp1.2, hy_eq, hp2.2]
                have hrev_eq : w1.reverse = w2.reverse := by
                  rw [← hs1.2.2.2.2.2.2.1, hy_eq, hlen_eq, hs2.2.2.2.2.2.2.1]
                exact List.reverse_injective hrev_eq
              · obtain ⟨hpar_mem, _⟩ := h2.2.2.2.2.2 heq2
                have hle2 := ((hSfun w2 hw2V).1 (q14 u) hpar_mem).1
                rw [heq1, hp1.1] at hle2
                omega
            · by_cases heq2 : u = q0 w2 x
              · obtain ⟨hpar_mem, _⟩ := h1.2.2.2.2.2 heq1
                have hle1 := ((hSfun w1 hw1V).1 (q14 u) hpar_mem).1
                rw [heq2, hp2.1] at hle1
                omega
              · obtain ⟨hp1m, hp1lt⟩ := h1.2.2.2.2.2 heq1
                obtain ⟨hp2m, _⟩ := h2.2.2.2.2.2 heq2
                exact ihn (q14 u) (by omega) (q14 u) rfl hp1m hp2m
        exact hne (hcontra z z rfl hz1 hz2)
      refine ⟨S, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzbig
        · exact ⟨le_rfl, hxX, hx_odd, hx3, ⟨0, rfl⟩, fun h => absurd rfl h⟩
        · obtain ⟨w, hwV, hzw⟩ := Finset.mem_biUnion.mp hzbig
          rw [dif_pos hwV] at hzw
          have hzw_prop := (hSfun w hwV).1 z hzw
          have hw_all : w ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hwV)).1
          have hw_some : (q5 w 81 (x % 81)).isSome = true :=
            (List.mem_filter.mp (List.mem_toFinset.mp hwV)).2
          have hgt : x < q0 w x := q6 hw_all hx5 hx_odd hw_some
          have hpar := q8 hw_all hx5 hx_odd hw_some
          rcases Option.isSome_iff_exists.mp hw_some with ⟨⟨m', v'⟩, hmod⟩
          have hpow : 3 ^ w.length ∣ 81 := by
            have hle : w.length ≤ 3 := by
              simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw_all
              rcases hw_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 := by omega
            rcases this with h | h | h | h <;> rw [h] <;> decide
          have hspec := q7 w 81 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
          dsimp only at hspec
          obtain ⟨t1, ht1⟩ := hspec.2.2.2.2.2.2.2
          obtain ⟨t2, ht2⟩ := hzw_prop.2.2.2.2.1
          refine ⟨le_trans (le_of_lt hgt) hzw_prop.1, hzw_prop.2.1, hzw_prop.2.2.1, hzw_prop.2.2.2.1,
            ⟨t1 + t2, by rw [Function.iterate_add_apply, ht2, ht1]⟩, ?_⟩
          intro _
          by_cases hzy : z = q0 w x
          · rw [hzy, hpar.1]
            exact ⟨Finset.mem_insert_self x Sbig, hgt⟩
          · obtain ⟨hpm, hplt⟩ := hzw_prop.2.2.2.2.2 hzy
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hwV, ?_⟩), hplt⟩
            rw [dif_pos hwV]
            exact hpm
      · have hcard_sub : Sbig.card ≤ S.card := Finset.card_le_card (Finset.subset_insert x Sbig)
        have hcard_eq : Sbig.card = ∑ w ∈ V, (if h : w ∈ V then Sfun w h else ∅).card :=
          Finset.card_biUnion hdisj
        have hterm : ∀ w ∈ V,
            (q26 (x % 81) w : ℝ) / (1000 * 100 * Real.sqrt 86) * Real.sqrt ((X : ℝ) / (x : ℝ)) ≤
            ((if h : w ∈ V then Sfun w h else ∅).card : ℝ) := by
          intro w hwV
          rw [dif_pos hwV]
          have hw_all : w ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hwV)).1
          have hw_some : (q5 w 81 (x % 81)).isSome = true :=
            (List.mem_filter.mp (List.mem_toFinset.mp hwV)).2
          rcases Option.isSome_iff_exists.mp hw_some with ⟨⟨m', v'⟩, hmod⟩
          unfold q26
          rw [hmod]
          have hpow : 3 ^ w.length ∣ 81 := by
            have hle : w.length ≤ 3 := by
              simp only [allWords, List.mem_cons, List.not_mem_nil, or_false] at hw_all
              rcases hw_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 := by omega
            rcases this with h | h | h | h <;> rw [h] <;> decide
          have hspec := q7 w 81 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
          dsimp only at hspec
          have hm'_dvd : m' ∣ 81 := by
            rw [hspec.2.2.1]
            exact Nat.div_dvd_of_dvd hpow
          have hm'_pos : 0 < m' := by
            rw [hspec.2.2.1]
            exact Nat.div_pos (Nat.le_of_dvd (by decide) hpow) (pow_pos (by decide) _)
          have hminw : q2 m' v' ≤ q4 (q0 w x % 81) :=
            q31 hm'_dvd hm'_pos hspec.2.2.2.1
          have hminwR : (q2 m' v' : ℝ) ≤ (q4 (q0 w x % 81) : ℝ) := by
            exact_mod_cast hminw
          have hy_pos : (0 : ℝ) < (q0 w x : ℝ) := by
            have hgt := q6 hw_all hx5 hx_odd hw_some
            exact_mod_cast (by omega : 0 < q0 w x)
          have hratio : ((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) * ((X : ℝ) / (x : ℝ)) ≤
              (X : ℝ) / (q0 w x : ℝ) := by
            have hscR : (3 ^ w.length : ℝ) * (q0 w x : ℝ) ≤ (2 ^ w.sum : ℝ) * (x : ℝ) := by
              exact_mod_cast hspec.2.2.2.2.1
            have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hy_pos]
            have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
            nlinarith only [hscR, hX0]
          have hsqrt_le : Real.sqrt ((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) * Real.sqrt ((X : ℝ) / (x : ℝ)) ≤
              Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt hratio
          have hq := q24 hw_all
          have hih := (hSfun w hwV).2
          have hcomb : ((q11 w : ℝ) / 1000) * Real.sqrt ((X : ℝ) / (x : ℝ)) ≤
              Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) :=
            le_trans (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)) hsqrt_le
          have hstep :
              ((q11 w * q2 m' v' : ℕ) : ℝ) / (1000 * 100 * Real.sqrt 86) *
                Real.sqrt ((X : ℝ) / (x : ℝ)) ≤
              ((q4 (q0 w x % 81) : ℝ) / (100 * Real.sqrt 86)) *
                Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) := by
            push_cast
            have h1 : (q11 w : ℝ) * (q2 m' v' : ℝ) / (1000 * 100 * Real.sqrt 86) *
                Real.sqrt ((X : ℝ) / (x : ℝ)) =
                ((q2 m' v' : ℝ) / (100 * Real.sqrt 86)) *
                  (((q11 w : ℝ) / 1000) * Real.sqrt ((X : ℝ) / (x : ℝ))) := by ring
            rw [h1]
            have h2 : ((q2 m' v' : ℝ) / (100 * Real.sqrt 86)) *
                (((q11 w : ℝ) / 1000) * Real.sqrt ((X : ℝ) / (x : ℝ))) ≤
                ((q2 m' v' : ℝ) / (100 * Real.sqrt 86)) *
                  Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
            have h3 : ((q2 m' v' : ℝ) / (100 * Real.sqrt 86)) *
                Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) ≤
                ((q4 (q0 w x % 81) : ℝ) / (100 * Real.sqrt 86)) *
                  Real.sqrt ((X : ℝ) / (q0 w x : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hminwR (by positivity))
                (Real.sqrt_nonneg _)
            exact le_trans h2 h3
          exact le_trans hstep hih
        have hsum_le := Finset.sum_le_sum hterm
        rw [← Finset.sum_mul, ← Finset.sum_div] at hsum_le
        have hcast_sum :
            (∑ w ∈ V, (q26 (x % 81) w : ℝ)) = (q29 (x % 81) : ℝ) := by
          rw [← Nat.cast_sum, ← q21]
        rw [hcast_sum] at hsum_le
        have hcert := q43 ⟨x % 81, hrx_lt⟩ hrx3
        have hcertR : (1000 : ℝ) * (q4 (x % 81) : ℝ) ≤ (q29 (x % 81) : ℝ) := by
          exact_mod_cast hcert
        have hcardR : (∑ w ∈ V, ((if h : w ∈ V then Sfun w h else ∅).card : ℝ)) ≤ (S.card : ℝ) := by
          rw [← Nat.cast_sum, ← hcard_eq]
          exact_mod_cast hcard_sub
        have hfinal : ((q4 (x % 81) : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (x : ℝ)) ≤
            ((q29 (x % 81) : ℝ) / (1000 * 100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (x : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          have hsqrt86 : (0 : ℝ) < Real.sqrt 86 := Real.sqrt_pos.mpr (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hcertR, hsqrt86]
        exact le_trans hfinal (le_trans hsum_le hcardR)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2.H1 := by
  classical
  intro b hb5
  have hb5_ge : 5 ≤ b := by omega
  have hb_odd : b % 2 = 1 := by omega
  have hb3 : ¬ 3 ∣ b := by omega
  refine ⟨2000 * b, by omega, ?_⟩
  intro X hXb
  obtain ⟨S, hSprop, hScard⟩ := q33 X (X - b) b rfl hb5_ge hXb hb_odd hb3
  let Target := (Finset.range X).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)
  have hsub : S ⊆ Target := by
    intro z hz
    have hp := hSprop z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hcard_le : (S.card : ℝ) ≤ (Target.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hrb_lt : b % 81 < 81 := Nat.mod_lt b (by decide)
  have hrb3 : (b % 81) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd b (by decide : 3 ∣ 81)]
    omega
  have hw21 : 21 ≤ q4 (b % 81) := (q38 ⟨b % 81, hrb_lt⟩ hrb3).1
  have hw21R : (21 : ℝ) ≤ (q4 (b % 81) : ℝ) := by exact_mod_cast hw21
  have hlow : ((21 : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (b : ℝ)) ≤ (Target.card : ℝ) := by
    have h1 : ((21 : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (b : ℝ)) ≤
        ((q4 (b % 81) : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (b : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw21R (by positivity)) (Real.sqrt_nonneg _)
    exact le_trans h1 (le_trans hScard hcard_le)
  have hsq : (((21 : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (b : ℝ))) ^ 2 ≤
      (Target.card : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ ((21 : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (b : ℝ)) := by
      positivity
    nlinarith only [hlow, hnonneg]
  have hlhs : (((21 : ℝ) / (100 * Real.sqrt 86)) * Real.sqrt ((X : ℝ) / (b : ℝ))) ^ 2 =
      (441 : ℝ) / (860000 : ℝ) * ((X : ℝ) / (b : ℝ)) := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 86),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (X : ℝ) / (b : ℝ))]
    ring
  rw [hlhs] at hsq
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hXR : (X : ℝ) ≤ (2000 * b : ℝ) * (Target.card : ℝ) ^ 2 := by
    have hmul : (441 : ℝ) * (X : ℝ) ≤ (860000 : ℝ) * (b : ℝ) * (Target.card : ℝ) ^ 2 := by
      have h1 : (441 : ℝ) / (860000 : ℝ) * ((X : ℝ) / (b : ℝ)) =
          (441 * (X : ℝ)) / (860000 * (b : ℝ)) := by ring
      rw [h1, div_le_iff₀ (by positivity)] at hsq
      linarith only [hsq]
    nlinarith only [hmul, hb_pos]
  have hnat : X ≤ (2000 * b) * Target.card ^ 2 := by
    have : (X : ℝ) ≤ (((2000 * b) * Target.card ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact hXR
    exact_mod_cast this
  exact hnat
