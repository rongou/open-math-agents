import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R3.H1.R1.H2
-- Credit: @galkatz373. Frontier search engine adapted from @aroth01 and @Kay0k1 (OMA.ZW8S) without the closed-5 hypothesis.

/-!
# z = 257 with a ≥ 184 and even v_257(n): 4 ∣ v_257(n) and reduction to two 7-prime cores

In this branch (`z = 257` unique repeated odd prime, `a = v_2(n) ≥ 184`, `Even (v_257(n))`),
we first show `4 ∣ v_257(n)` (otherwise `5 ^ 2 ∣ 257 ^ 2 + 1 ∣ 257 ^ e + 1`, forcing `5 ^ 2 ∣ n`).
Then the certified Graham frontier search starting from `X = []`, `Y = [257]`, `N = 3` closes every
configuration outside the two 7-prime cores `{3, 5, 7, 19, 31, 223, 607}` and
`{3, 5, 7, 19, 31, 223, 991}` in 1456 nodes (max depth 34) via `decide +kernel`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow
  zleaf_form zleaf_bound)

/-- From the reduction `...R1.H2.R1.H1.R1.H2.R1` (not imported by this branch), copied. -/
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

section Search

/- The computable functions of the search. Each is a section variable carrying its defining equations; the step
instantiates them with explicit recursor terms (`Nat.rec`, `List.rec`) and proves the equations by `rfl`. -/

-- The products of the sublists of a list that are at most `N`.
variable {subProdsLe : {f : ℕ → List ℕ → List ℕ // (∀ N, f N [] = [1]) ∧
  ∀ N c t, f N (c :: t) = f N t ++ ((f N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))}}

-- `powMod v k b e = b ^ e % v` when `e < 256 ^ k`.
variable {powMod : {f : ℕ → ℕ → ℕ → ℕ → ℕ // (∀ v b e, f v 0 b e = 1 % v) ∧
  ∀ v k b e, f v (k + 1) b e = (f v k b (e / 256)) ^ 256 * b ^ (e % 256) % v}}

-- A certificate that `v` is not prime: a small proper factor, or a failed Fermat test to the base 2 or 3.
variable {comp : {f : ℕ → Bool // ∀ v, f v =
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod.1 v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod.1 v 8 3 (v - 1) != 1 % v))))}}

-- The open members of `X`: not 5, and dividing no `x + 1` with `x` in `X`.
variable {opens : {f : List ℕ → List ℕ // ∀ X, f X = X.filter (fun c => X.all (fun x => (x + 1) % c != 0))}}

-- The open members of `y :: X` from those of `X`.
variable {opensCons : {f : ℕ → List ℕ → List ℕ → List ℕ // ∀ y X O, f y X O =
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)}}

-- The product of the `x + 1`.
variable {succProd : {f : List ℕ → ℕ // ∀ X, f X = (X.map (fun x => x + 1)).prod}}

-- The candidates of the window `[N, 2 * N - 1)`.
variable {candsA : {f : ℕ → List ℕ → ℕ → List ℕ // ∀ z O N, f z O N =
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe.1 (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))}}

-- The candidates of the state `X`.
variable {cands : {f : ℕ → List ℕ → ℕ → List ℕ // ∀ z X N, f z X N = candsA.1 z (opens.1 X) N}}

-- Membership in a list, as a computation on numerals.
variable {memB : {f : ℕ → List ℕ → Bool // (∀ v, f v [] = false) ∧ ∀ v x t, f v (x :: t) = (Nat.beq v x || f v t)}}

-- A candidate that needs no attention: zero, certainly not prime, known, or excluded.
variable {dead : {f : List ℕ → List ℕ → ℕ → Bool // ∀ X Y v, f X Y v =
  (v == 0 || comp.1 v || memB.1 v X || memB.1 v Y)}}

-- The least member of a list, if any.
variable {minOpt : {f : List ℕ → Option ℕ // f [] = none ∧ ∀ v t, f (v :: t) =
  (match f t with
    | none => some v
    | some u => some (min v u))}}

-- The least member of `l` that is not dead, with the members of `l` above it.
variable {firstLive : {f : List ℕ → List ℕ → ℕ → List ℕ → Option (ℕ × List ℕ) //
  (∀ X Y l, f X Y 0 l = none) ∧ ∀ X Y k l, f X Y (k + 1) l =
  (match minOpt.1 l with
    | none => none
    | some v => if dead.1 X Y v then f X Y k (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v)))}}

-- The weight of `X` alone is already too large.
variable {upOkA : {f : ℕ → ℕ → Bool // ∀ Pi S, f Pi S = Nat.ble (2 * Pi) S}}

-- The weight of `X` alone is already too large.
variable {upOk : {f : List ℕ → Bool // ∀ X, f X = upOkA.1 X.prod (succProd.1 X)}}

-- The number of `j ≥ 1` with `z ^ j ≤ N`.
variable {jOf : {f : ℕ → ℕ → ℕ // ∀ z N, f z N =
  ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length}}

-- The weight of `X` together with everything that can still come above `N` is too small.
variable {lowOkA : {f : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool // ∀ z O S Pi N, f z O S Pi N =
  (Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * (z ^ 4 + 1) * S * (N + 1) ^ (O.length + (jOf.1 z N + 1)) * z ^ (jOf.1 z N + 1))
      (2 * 2 ^ 64 * z ^ 4 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf.1 z N + 1) * (z ^ (jOf.1 z N + 1) - 3)))}}

-- The weight of `X` together with everything that can still come above `N` is too small.
variable {lowOk : {f : ℕ → List ℕ → ℕ → Bool // ∀ z X N, f z X N = lowOkA.1 z (opens.1 X) (succProd.1 X) X.prod N}}

/- The search with fuel `k` from the state `X`, `Y`, `N`, as in the merged proof of `...R2.H2`, with one more way
to close a state: `X` contains every prime of the list `core` (that case is a hypothesis of the reduction). -/
variable {search : {f : ℕ → List ℕ → List ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool //
  (∀ z core1 core2 X Y N O S Pi l, f z core1 core2 0 X Y N O S Pi l = false) ∧
  ∀ z core1 core2 k X Y N O S Pi l, f z core1 core2 (k + 1) X Y N O S Pi l =
    (upOkA.1 Pi S || lowOkA.1 z O S Pi N || core1.all (fun c => memB.1 c X) || core2.all (fun c => memB.1 c X) ||
      match firstLive.1 X Y (l.length + 1) l with
      | none => f z core1 core2 k X Y (2 * N - 1) O S Pi (candsA.1 z O (2 * N - 1))
      | some (y, r) =>
        f z core1 core2 k (y :: X) Y y (opensCons.1 y X O) ((y + 1) * S) (y * Pi)
            (candsA.1 z (opensCons.1 y X O) y) &&
          f z core1 core2 k X (y :: Y) N O S Pi r)}}

-- Section 2. The setting and the state of the search.



theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X)) (hy : y ∈ P) (hyX : y ∉ X) :
    ((∀ x₁ ∈ (y :: X), x₁ ∈ P) ∧ ((y :: X)).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ (y :: X)) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X)) (hy : y ∉ P) : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ (y :: Y), y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe.1 N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd, subProdsLe.2.1]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    rw [subProdsLe.2.2]
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod.1 v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    exact powMod.2.1 v b 0
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod.2.2]
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp.1 p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  rw [comp.2]
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt.1 l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    rw [minOpt.2.2] at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt.1 l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt.2.1, minOpt.2.2] at h
  | v :: t, y, h => by
    rw [minOpt.2.2] at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB.1 v l = true ↔ v ∈ l
  | [] => by simp [memB.2.1, memB.2.2]
  | x :: t => by
    rw [memB.2.2]
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead.1 X (y :: Y) v = false) : dead.1 X Y v = false ∧ v ≠ y := by
  rw [dead.2] at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive.1 X Y f l = some (y, r) →
    y ∈ l ∧ dead.1 X Y y = false ∧ (∀ v ∈ l, dead.1 X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead.1 X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive.2.1, firstLive.2.2] at h
  | f + 1, l, y, r, h => by
    rw [firstLive.2.2] at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead.1 X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive.1 X Y f l = none →
    ∀ v ∈ l, dead.1 X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    rw [firstLive.2.2] at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens.1 X := by
  rw [opens.2]
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [List.all_eq_true, bne_iff_ne, ne_eq]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem opens_cons (y : ℕ) (X : List ℕ) : opens.1 (y :: X) = opensCons.1 y X (opens.1 X) := by
  simp only [opens.2, opensCons.2]
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd.1 X := by
  rw [succProd.2]
  exact List.prod_toFinset _ hn

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd.1 (y :: X) = (y + 1) * succProd.1 X := by
  rw [succProd.2, succProd.2, List.map_cons, List.prod_cons]

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N : ℕ} (h : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X))
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands.1 z X N ∧ dead.1 X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.2.2.1 p hp).1
  have hp2 := (C.2.2.1 p hp).2
  have hz1 : z ≠ 1 := by
    have := C.2.1
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens.1 X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.2.2.2.2.2.2.2.1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.2.2.2.2.2.2.2.2.1 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens.1 X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.2.2.2.2.2.2.2.2.2.1 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.2.1; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ subProdsLe.1 (N / z ^ j) (opens.1 X) := mem_subProdsLe _ _
    (fun c hc => (C.2.2.1 c (hXP c (List.mem_filter.mp (by rw [opens.2] at hc; exact hc)).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [cands.2, candsA.2]
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · rw [dead.2]
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N N' : ℕ}
    (h : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X)) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands.1 z X N, dead.1 X Y v = false → N' ≤ v) :
    ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N' → p₁ ∈ X) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N : ℕ}
    (h : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X)) (hchk : upOk.1 X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk.2, upOkA.2, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd.1 X := by
    rw [succProd.2]
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.2.2.2.1
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.2.2.2.2.1 C.2.2.2.2.2.1
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd.1 X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd.1 X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.2.2.2.2.2.1 (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd.1 X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd.1 X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.2.2.1 p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.2.2.2.2.1
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.2.2.2.1
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd.1 X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd.2]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [succProd.2] at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
theorem zfib {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := zfib hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

theorem final_ineq {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (z ^ 4 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ 4 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 4 + 1) / (z : ℚ) ^ 4) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 4 + 1) / (z : ℚ) ^ 4) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ 4 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ 4 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N : ℕ}
    (h : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X)) (hchk : lowOk.1 z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk.2, lowOkA.2, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.2.1
    omega
  have hz2 : z ≠ 2 := by
    have := C.2.1
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.2.2.2.2.2.2.2.1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.2.2.1 p hp).1 (C.2.2.1 p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.2.2.1 _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.2.2.1 q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.2.2.2.2.2.2.2.2.1 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.2.2.1 q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens.1 X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.2.2.2.2.2.2.2.2.1 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.2.2.1 q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens.1 X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens.1 X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.2.2.2.2.2.2.2.2.1 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf.1 z N * ((z : ℚ) ^ (1 + jOf.1 z N) / ((z : ℚ) ^ (1 + jOf.1 z N) - 3)) := by
    refine zfib hz4 hN5 (jOf.1 z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.1 hz2 (C.2.2.1 q hqP).1 (C.2.2.1 q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.1 Nat.prime_two).mp (C.1.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens.1 X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf.1 z N) := by
    have h1 : 3 < z ^ (1 + jOf.1 z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf.1 z N) / ((z : ℚ) ^ (1 + jOf.1 z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens.1 X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf.1 z N + 1) *
          ((z : ℚ) ^ (jOf.1 z N + 1) / ((z : ℚ) ^ (jOf.1 z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf.1 z N + 1) *
          ((z : ℚ) ^ (jOf.1 z N + 1) / ((z : ℚ) ^ (jOf.1 z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf.1 z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.2.2.1 x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hz4 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.2.2.2.2.2.2.2.2.2.2)
  have hSq : (0 : ℚ) ≤ (succProd.1 X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd.1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 4 + 1) / (z : ℚ) ^ 4) * ((succProd.1 X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens.1 X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf.1 z N + 1) *
          ((z : ℚ) ^ (jOf.1 z N + 1) / ((z : ℚ) ^ (jOf.1 z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 4 + 1) / (z : ℚ) ^ 4) :=
      mul_le_mul (by linarith) C.2.2.2.2.2.2.1 hKq0 (by positivity)
    have h2 : (succProd.1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd.1 X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens.1 X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf.1 z N + 1) *
            ((z : ℚ) ^ (jOf.1 z N + 1) / ((z : ℚ) ^ (jOf.1 z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd.1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 4 + 1) / (z : ℚ) ^ 4) * ((succProd.1 X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens.1 X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf.1 z N + 1) *
              ((z : ℚ) ^ (jOf.1 z N + 1) / ((z : ℚ) ^ (jOf.1 z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd.1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. Soundness of the search.


theorem sound {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) (core1 core2 : List ℕ)
    (hh1 : (∀ c ∈ core1, c ∈ P) → False) (hh2 : (∀ c ∈ core2, c ∈ P) → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens.1 X → S = succProd.1 X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands.1 z X N, dead.1 X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands.1 z X N) →
      search.1 z core1 core2 f X Y N O S Pi l = true → ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X) → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search.2.1, search.2.2] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    rw [search.2.2] at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill (upOk := ⟨fun X => upOkA.1 X.prod (succProd.1 X), fun _ => rfl⟩) C hs h
    · exact low_kill (lowOk := ⟨fun z X N => lowOkA.1 z (opens.1 X) (succProd.1 X) X.prod N, fun _ _ _ => rfl⟩)
        C hs h
    · rw [List.all_eq_true] at h
      exact hh1 fun c hc => hs.1 c ((memB_iff c X).mp (h c hc))
    · rw [List.all_eq_true] at h
      exact hh2 fun c hc => hs.1 c ((memB_iff c X).mp (h c hc))
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C core1 core2 hh1 hh2 f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega)
          (fun _ hv _ => by rw [cands.2] at hv; exact hv) (fun _ hv => by rw [cands.2]; exact hv) h (extend (cands := cands) (dead := dead) C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          rw [cands.2, candsA.2] at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        rw [dead.2] at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < y → p₁ ∈ X) := extend (cands := cands) (dead := dead) C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA.1 z (opensCons.1 y X (opens.1 X)) y = cands.1 z (y :: X) y := by
            rw [cands.2]
            rw [opens_cons]
          exact sound C core1 core2 hh1 hh2 f (y :: X) Y y _ _ _ _ (opens_cons y X).symm (succProd_cons y X).symm (List.prod_cons).symm hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C core1 core2 hh1 hh2 f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {z m K K' : ℕ} {P : Finset ℕ} (C : (z.Prime ∧ 5 ≤ z ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((z : ℕ) : ℚ) ^ 4 + 1) / ((z : ℕ) : ℚ) ^ 4 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m)) (core1 core2 : List ℕ)
    (hh1 : (∀ c ∈ core1, c ∈ P) → False) (hh2 : (∀ c ∈ core2, c ∈ P) → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search.1 z core1 core2 f X Y N (opens.1 X) (succProd.1 X) X.prod (cands.1 z X N) = true) : ((∀ x₁ ∈ X, x₁ ∈ P) ∧ (X).Nodup ∧ (∀ y₁ ∈ Y, y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < N → p₁ ∈ X) → False :=
  sound C core1 core2 hh1 hh2 f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h


end Search

private theorem four_dvd_e {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : Even (n.factorization 257)) : 4 ∣ n.factorization 257 := by
  by_contra h4
  have hmod : n.factorization 257 % (2 * 2 ^ 1) = 2 ^ 1 := by
    obtain ⟨k, hk⟩ := he
    omega
  have h25 : 25 ∣ 1 + 257 ^ n.factorization 257 :=
    R257Next.divides (p := 25) (t := 1) hmod (by decide)
  have h257p : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h257p, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hs
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) = P at hP E
  have h25rhs : 5 ^ 2 ∣ 2 ^ (n.factorization 2 + 1) * 257 ^ n.factorization 257 * ∏ p ∈ P, p := by
    rw [← E]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using h25) _) _
  have hcop : Nat.Coprime (5 ^ 2) (2 ^ (n.factorization 2 + 1) * 257 ^ n.factorization 257) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (by norm_num : Nat.Coprime 5 2).pow _ _
    · exact (by norm_num : Nat.Coprime 5 257).pow _ _
  have h5sq : 5 ^ 2 ∣ ∏ p ∈ P, p := hcop.dvd_of_dvd_mul_left h25rhs
  have h5p : Nat.Prime 5 := by norm_num
  have h5dvd : 5 ∣ ∏ p ∈ P, p := (dvd_pow_self 5 (by decide : (2 : ℕ) ≠ 0)).trans h5sq
  obtain ⟨q, hqP, h5q⟩ := (h5p.prime.dvd_finsetProd_iff (fun p => p)).mp h5dvd
  have hq5 : q = 5 := ((Nat.prime_dvd_prime_iff_eq h5p (hP q hqP).1).mp h5q).symm
  have h5mem : 5 ∈ P := hq5 ▸ hqP
  rw [← Finset.mul_prod_erase P (fun p => p) h5mem, pow_two] at h5sq
  have h5er : 5 ∣ ∏ p ∈ P.erase 5, p := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp h5sq
  obtain ⟨r, hrP, h5r⟩ := (h5p.prime.dvd_finsetProd_iff (fun p => p)).mp h5er
  have hr5 : r = 5 := ((Nat.prime_dvd_prime_iff_eq h5p (hP r (Finset.mem_of_mem_erase hrP)).1).mp h5r).symm
  exact (Finset.mem_erase.mp hrP).1 hr5

private theorem setup257 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he4 : 4 ∣ n.factorization 257) (hm : 64 ≤ padicValNat 2 n) :
    ∃ (P : Finset ℕ) (m K K' : ℕ),
      ((257 : ℕ).Prime ∧ 5 ≤ 257 ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
        ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
        0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((257 : ℕ) : ℚ) ^ 4 + 1) / ((257 : ℕ) : ℚ) ^ 4 ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m) ∧
      ((∀ x₁ ∈ ([] : List ℕ), x₁ ∈ P) ∧ ([] : List ℕ).Nodup ∧
        (∀ y₁ ∈ ([257] : List ℕ), y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < 3 → p₁ ∈ ([] : List ℕ)) ∧
      ∀ p, p ∈ P ↔ (p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 257) := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hzP : 257 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 257)
  have hPn : ∀ p, p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) ↔
      (p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 257) := fun p => by
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, hp, hd, -⟩, hz'⟩; exact ⟨hp, hd, h2, hz'⟩
    · rintro ⟨hp, hd, h2, hz'⟩; exact ⟨⟨h2, hp, hd, h.2.ne'⟩, hz'⟩
  have he4le : 4 ≤ n.factorization 257 := by
    have hpos := hz.factorization_pos_of_dvd h.2.ne' hzn
    obtain ⟨k, hk⟩ := he4
    omega
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) = P at hP E hzP hPn
  generalize padicValNat 2 n = m at E hm
  generalize n.factorization 257 = e at E he4le
  have hnz : ∀ {c : ℕ}, c ≠ 257 → c ∉ ({257} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have hpow : (257 : ℚ) ^ 4 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he4le
  have hp4 : (0 : ℚ) < (257 : ℚ) ^ 4 := by positivity
  have hpe : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
  refine ⟨P, m, 257 ^ e, 1 + 257 ^ e, ⟨hz, by norm_num, hP, E, Nat.pos_of_ne_zero (by positivity), Nat.le_add_left _ _,
    ?_, fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd,
    fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd',
    fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp, hm⟩,
    ⟨by simp, by decide, fun y hy => by rw [List.mem_singleton.mp hy]; exact hzP, fun p hp hp3 => ?_⟩, hPn⟩
  · push_cast
    rw [div_le_div_iff₀ hpe hp4]
    nlinarith [hpow]
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 0 in
private theorem close_noncore {m K K' : ℕ} {P : Finset ℕ}
    (C : ((257 : ℕ).Prime ∧ 5 ≤ 257 ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((257 : ℕ) : ℚ) ^ 4 + 1) / ((257 : ℕ) : ℚ) ^ 4 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ 64 ≤ m))
    (hh1 : (∀ c ∈ ([3, 5, 7, 19, 31, 223, 607] : List ℕ), c ∈ P) → False)
    (hh2 : (∀ c ∈ ([3, 5, 7, 19, 31, 223, 991] : List ℕ), c ∈ P) → False)
    (hSt : ((∀ x₁ ∈ ([] : List ℕ), x₁ ∈ P) ∧ ([] : List ℕ).Nodup ∧
      (∀ y₁ ∈ ([257] : List ℕ), y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < 3 → p₁ ∈ ([] : List ℕ))) : False :=
  chunk_sound
    (subProdsLe := ⟨fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l,
      fun _ => rfl, fun _ _ _ => rfl⟩)
    (powMod := ⟨fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (comp := ⟨fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v))),
      fun _ => rfl⟩)
    (opens := ⟨fun X => X.filter (fun c => X.all (fun x => (x + 1) % c != 0)),
      fun _ => rfl⟩)
    (opensCons := ⟨fun y X O => (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0),
      fun _ _ _ => rfl⟩)
    (succProd := ⟨fun X => (X.map (fun x => x + 1)).prod,
      fun _ => rfl⟩)
    (candsA := ⟨fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N)),
      fun _ _ _ => rfl⟩)
    (cands := ⟨fun z X N => (fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun X => X.filter (fun c => X.all (fun x => (x + 1) % c != 0))) X) N,
      fun _ _ _ => rfl⟩)
    (memB := ⟨fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l,
      fun _ => rfl, fun _ _ _ => rfl⟩)
    (dead := ⟨fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y,
      fun _ _ _ => rfl⟩)
    (minOpt := ⟨fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
      | none => some v
      | some u => some (min v u)) l,
      rfl, fun _ _ => rfl⟩)
    (firstLive := ⟨fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
      | none => some v
      | some u => some (min v u)) l) l with
      | none => none
      | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (upOkA := ⟨fun Pi S => Nat.ble (2 * Pi) S,
      fun _ _ => rfl⟩)
    (jOf := ⟨fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length,
      fun _ _ => rfl⟩)
    (lowOkA := ⟨fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 4 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 4 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3)),
      fun _ _ _ _ _ => rfl⟩)
    (search := ⟨fun z core1 core2 k => Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih X Y N O S Pi l => (fun Pi S => Nat.ble (2 * Pi) S) Pi S || (fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 4 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 4 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3))) z O S Pi N || core1.all (fun c => (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) c X) || core2.all (fun c => (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) c X) ||
      match (fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
      | none => some v
      | some u => some (min v u)) l) l with
      | none => none
      | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k) X Y (l.length + 1) l with
      | none => ih X Y (2 * N - 1) O S Pi ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z O (2 * N - 1))
      | some (y, r) => ih (y :: X) Y y ((fun y X O => (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) ((y + 1) * S) (y * Pi) ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun y X O => (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) y) && ih X (y :: Y) N O S Pi r) k,
      fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩)
    C [3, 5, 7, 19, 31, 223, 607] [3, 5, 7, 19, 31, 223, 991] hh1 hh2 60
    [] [257] 3 (by norm_num) (by decide +kernel) hSt

def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 184 ≤ padicValNat 2 n → 4 ∣ n.factorization 257 →
    n.factorization 257 % 262144 ≠ 131072 →
    n.factorization 257 % 524288 ≠ 262144 →
    n.factorization 257 % 2097152 ≠ 1048576 →
    n.factorization 257 % 4194304 ≠ 2097152 →
    n.factorization 257 % 33554432 ≠ 16777216 →
    (∀ r ∈ ({5,13,3,7,11,17,19,29,31,37,43,47,53,67,89,97}:Finset ℕ), ¬ r ∣ padicValNat 2 n) →
    (∀ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), q ∣ n) →
    ∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))), (p+1).factorization 257 ≤ D

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 184 ≤ padicValNat 2 n → 4 ∣ n.factorization 257 →
    n.factorization 257 % 262144 ≠ 131072 →
    n.factorization 257 % 524288 ≠ 262144 →
    n.factorization 257 % 2097152 ≠ 1048576 →
    n.factorization 257 % 4194304 ≠ 2097152 →
    n.factorization 257 % 33554432 ≠ 16777216 →
    (∀ r ∈ ({5,13,3,7,11,17,19,29,31,37,43,47,53,67,89,97}:Finset ℕ), ¬ r ∣ padicValNat 2 n) →
    (∀ q ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), q ∣ n) →
    ∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))), (p+1).factorization 257 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨D1, hD1⟩ := h1
  obtain ⟨D2, hD2⟩ := h2
  refine ⟨max D1 D2, fun n hn hS ha16 ha184 he h17 h18 h20 h21 h24 hrough p hp => ?_⟩
  have he4 : 4 ∣ n.factorization 257 := four_dvd_e hn hS he
  by_cases hc1 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), q ∣ n
  · exact (hD1 n hn hS ha16 ha184 he4 h17 h18 h20 h21 h24 hrough hc1 p hp).trans (le_max_left _ _)
  by_cases hc2 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), q ∣ n
  · exact (hD2 n hn hS ha16 ha184 he4 h17 h18 h20 h21 h24 hrough hc2 p hp).trans (le_max_right _ _)
  obtain ⟨P, m, K, K', C, hSt, hPn⟩ := setup257 hn hS he4 (by omega)
  have hh1 : (∀ c ∈ ([3, 5, 7, 19, 31, 223, 607] : List ℕ), c ∈ P) → False := fun h =>
    hc1 fun q hq => ((hPn q).mp (h q (by simpa using hq))).2.1
  have hh2 : (∀ c ∈ ([3, 5, 7, 19, 31, 223, 991] : List ℕ), c ∈ P) → False := fun h =>
    hc2 fun q hq => ((hPn q).mp (h q (by simpa using hq))).2.1
  exact False.elim (close_noncore C hh1 hh2 hSt)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1_H2_R1
