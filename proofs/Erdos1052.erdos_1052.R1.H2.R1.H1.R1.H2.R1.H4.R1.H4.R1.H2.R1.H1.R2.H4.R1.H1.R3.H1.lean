import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R3

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R1.H1.R3.H1`

Frontier search with forbidden core sets, verified in the Lean kernel (`6632` states,
`37` chunk(s), `17` kill leaves).
-/

namespace OMA.P_Frontier_82914

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` is a parameter.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- The number of `j ≥ 1` with `z ^ j ≤ N`: the fibers `2 ^ k * z ^ j - 1` that are bounded one by one. -/
def jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA z (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`, `K' = 1 + z ^ e`,
`32 ≤ e`, `m = 2 mod 4`). -/
structure Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 5 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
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

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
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

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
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

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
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
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [bne_iff_ne, ne_eq, List.all_eq_true]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && X.all (fun x => (x + 1) % c != 0)) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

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

theorem cand_mem {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands z X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C.hz5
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
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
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
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ subProdsLe (N / z ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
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
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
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
    (h : (2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ 32 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ 32 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C.hz5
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
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf z N * ((z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3)) := by
    refine zfib hz4 hN5 (jOf z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.hz hz2 (C.hP q hqP).1 (C.hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.hz Nat.prime_two).mp (C.hz.dvd_of_dvd_pow hzq)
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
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
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf z N) := by
    have h1 : 3 < z ^ (1 + jOf z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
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
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
              ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y`
the closure moves to `y`, without `y` the search goes on in the same window. -/
def search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search z holes f X Y (2 * N - 1) O S Pi (candsA z O (2 * N - 1))
      | some (y, r) =>
        search z holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA z (opensCons y X O) y) &&
          search z holes f X (y :: Y) N O S Pi r

theorem sound {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search z holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA z (opensCons y X (opens X)) y = cands z (y :: X) y := by
            unfold cands
            rw [opens_cons]
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search z holes f X Y N (opens X) (succProd X) X.prod (cands z X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

-- Section 7. The evaluations.

/-- A list of states each refuted on its own gives the holes hypothesis of `chunk_sound`. -/
theorem holes_ok {P : Finset ℕ} {L : List (List ℕ × List ℕ × ℕ)}
    (h : ∀ t ∈ L, St P t.1 t.2.1 t.2.2 → False) : ∀ X Y N, (X, Y, N) ∈ L → St P X Y N → False :=
  fun X Y N hm => h (X, Y, N) hm

theorem kg_0 {P : Finset ℕ} (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) :
    St P [67, 13, 7, 5, 3] [31, 19, 17] 67 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc0 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 13, 67] : List ℕ), x ∈ ([67, 13, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

theorem kg_1 {P : Finset ℕ} (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) :
    St P [79, 13, 7, 5, 3] [67, 31, 19, 17] 79 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc1 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 13, 79] : List ℕ), x ∈ ([79, 13, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

theorem kg_2 {P : Finset ℕ} (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) :
    St P [103, 13, 7, 5, 3] [79, 67, 31, 19, 17] 103 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc2 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 13, 103] : List ℕ), x ∈ ([103, 13, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

theorem kg_3 {P : Finset ℕ} (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) :
    St P [127, 13, 7, 5, 3] [103, 79, 67, 31, 19, 17] 127 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc3 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 13, 127] : List ℕ), x ∈ ([127, 13, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

set_option maxHeartbeats 0 in
theorem cg_0 : search 17 [] 100000 [883, 577, 541, 271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 883
    (opens [883, 577, 541, 271, 13, 7, 5, 3]) (succProd [883, 577, 541, 271, 13, 7, 5, 3]) ([883, 577, 541, 271, 13, 7, 5, 3] : List ℕ).prod (cands 17 [883, 577, 541, 271, 13, 7, 5, 3] 883) = true := by
  decide +kernel

theorem dg_0 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [883, 577, 541, 271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 883 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg_1 : search 17 [] 100000 [1087, 577, 541, 271, 13, 7, 5, 3] [1039, 883, 127, 103, 79, 67, 31, 19, 17] 1087
    (opens [1087, 577, 541, 271, 13, 7, 5, 3]) (succProd [1087, 577, 541, 271, 13, 7, 5, 3]) ([1087, 577, 541, 271, 13, 7, 5, 3] : List ℕ).prod (cands 17 [1087, 577, 541, 271, 13, 7, 5, 3] 1087) = true := by
  decide +kernel

theorem dg_1 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [1087, 577, 541, 271, 13, 7, 5, 3] [1039, 883, 127, 103, 79, 67, 31, 19, 17] 1087 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg_2 : search 17 [([883, 577, 541, 271, 13, 7, 5, 3], [127, 103, 79, 67, 31, 19, 17], 883), ([1087, 577, 541, 271, 13, 7, 5, 3], [1039, 883, 127, 103, 79, 67, 31, 19, 17], 1087)] 100000 [577, 541, 271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 577
    (opens [577, 541, 271, 13, 7, 5, 3]) (succProd [577, 541, 271, 13, 7, 5, 3]) ([577, 541, 271, 13, 7, 5, 3] : List ℕ).prod (cands 17 [577, 541, 271, 13, 7, 5, 3] 577) = true := by
  decide +kernel

theorem dg_2 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [577, 541, 271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 577 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_2
  exact List.forall_mem_cons.mpr ⟨dg_0 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, List.forall_mem_cons.mpr ⟨dg_1 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg_3 : search 17 [([577, 541, 271, 13, 7, 5, 3], [127, 103, 79, 67, 31, 19, 17], 577)] 100000 [541, 271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 541
    (opens [541, 271, 13, 7, 5, 3]) (succProd [541, 271, 13, 7, 5, 3]) ([541, 271, 13, 7, 5, 3] : List ℕ).prod (cands 17 [541, 271, 13, 7, 5, 3] 541) = true := by
  decide +kernel

theorem dg_3 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [541, 271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 541 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_3
  exact List.forall_mem_cons.mpr ⟨dg_2 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_4 : search 17 [([541, 271, 13, 7, 5, 3], [127, 103, 79, 67, 31, 19, 17], 541)] 100000 [271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 541
    (opens [271, 13, 7, 5, 3]) (succProd [271, 13, 7, 5, 3]) ([271, 13, 7, 5, 3] : List ℕ).prod (cands 17 [271, 13, 7, 5, 3] 541) = true := by
  decide +kernel

theorem dg_4 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 541 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_4
  exact List.forall_mem_cons.mpr ⟨dg_3 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_5 : search 17 [([271, 13, 7, 5, 3], [127, 103, 79, 67, 31, 19, 17], 541)] 100000 [271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 271
    (opens [271, 13, 7, 5, 3]) (succProd [271, 13, 7, 5, 3]) ([271, 13, 7, 5, 3] : List ℕ).prod (cands 17 [271, 13, 7, 5, 3] 271) = true := by
  decide +kernel

theorem dg_5 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [271, 13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 271 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_5
  exact List.forall_mem_cons.mpr ⟨dg_4 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_6 : search 17 [([271, 13, 7, 5, 3], [127, 103, 79, 67, 31, 19, 17], 271)] 100000 [13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 193
    (opens [13, 7, 5, 3]) (succProd [13, 7, 5, 3]) ([13, 7, 5, 3] : List ℕ).prod (cands 17 [13, 7, 5, 3] 193) = true := by
  decide +kernel

theorem dg_6 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 7, 5, 3] [127, 103, 79, 67, 31, 19, 17] 193 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_6
  exact List.forall_mem_cons.mpr ⟨dg_5 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_7 : search 17 [([103, 13, 7, 5, 3], [79, 67, 31, 19, 17], 103), ([127, 13, 7, 5, 3], [103, 79, 67, 31, 19, 17], 127), ([13, 7, 5, 3], [127, 103, 79, 67, 31, 19, 17], 193)] 100000 [13, 7, 5, 3] [79, 67, 31, 19, 17] 97
    (opens [13, 7, 5, 3]) (succProd [13, 7, 5, 3]) ([13, 7, 5, 3] : List ℕ).prod (cands 17 [13, 7, 5, 3] 97) = true := by
  decide +kernel

theorem dg_7 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 7, 5, 3] [79, 67, 31, 19, 17] 97 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_7
  exact List.forall_mem_cons.mpr ⟨kg_2 hc2, List.forall_mem_cons.mpr ⟨kg_3 hc3, List.forall_mem_cons.mpr ⟨dg_6 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg_8 : search 17 [([67, 13, 7, 5, 3], [31, 19, 17], 67), ([79, 13, 7, 5, 3], [67, 31, 19, 17], 79), ([13, 7, 5, 3], [79, 67, 31, 19, 17], 97)] 100000 [13, 7, 5, 3] [31, 19, 17] 49
    (opens [13, 7, 5, 3]) (succProd [13, 7, 5, 3]) ([13, 7, 5, 3] : List ℕ).prod (cands 17 [13, 7, 5, 3] 49) = true := by
  decide +kernel

theorem dg_8 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 7, 5, 3] [31, 19, 17] 49 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_8
  exact List.forall_mem_cons.mpr ⟨kg_0 hc0, List.forall_mem_cons.mpr ⟨kg_1 hc1, List.forall_mem_cons.mpr ⟨dg_7 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg_9 : search 17 [([13, 7, 5, 3], [31, 19, 17], 49)] 100000 [13, 7, 5, 3] [19, 17] 25
    (opens [13, 7, 5, 3]) (succProd [13, 7, 5, 3]) ([13, 7, 5, 3] : List ℕ).prod (cands 17 [13, 7, 5, 3] 25) = true := by
  decide +kernel

theorem dg_9 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 7, 5, 3] [19, 17] 25 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_9
  exact List.forall_mem_cons.mpr ⟨dg_8 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_10 : search 17 [([13, 7, 5, 3], [19, 17], 25)] 100000 [13, 7, 5, 3] [17] 13
    (opens [13, 7, 5, 3]) (succProd [13, 7, 5, 3]) ([13, 7, 5, 3] : List ℕ).prod (cands 17 [13, 7, 5, 3] 13) = true := by
  decide +kernel

theorem dg_10 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 7, 5, 3] [17] 13 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_10
  exact List.forall_mem_cons.mpr ⟨dg_9 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

theorem kg_4 {P : Finset ℕ} (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) :
    St P [31, 19, 7, 5, 3] [13, 17] 31 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc4 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 19, 31] : List ℕ), x ∈ ([31, 19, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

theorem kg_5 {P : Finset ℕ} (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) :
    St P [37, 19, 7, 5, 3] [31, 13, 17] 37 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc5 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 19, 37] : List ℕ), x ∈ ([37, 19, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

theorem kg_6 {P : Finset ℕ} (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) :
    St P [67, 19, 7, 5, 3] [37, 31, 13, 17] 67 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc6 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 19, 67] : List ℕ), x ∈ ([67, 19, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

set_option maxHeartbeats 0 in
theorem cg_11 : search 17 [] 100000 [127, 19, 7, 5, 3] [67, 37, 31, 13, 17] 127
    (opens [127, 19, 7, 5, 3]) (succProd [127, 19, 7, 5, 3]) ([127, 19, 7, 5, 3] : List ℕ).prod (cands 17 [127, 19, 7, 5, 3] 127) = true := by
  decide +kernel

theorem dg_11 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [127, 19, 7, 5, 3] [67, 37, 31, 13, 17] 127 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_11
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg_12 : search 17 [([127, 19, 7, 5, 3], [67, 37, 31, 13, 17], 127)] 100000 [19, 7, 5, 3] [67, 37, 31, 13, 17] 73
    (opens [19, 7, 5, 3]) (succProd [19, 7, 5, 3]) ([19, 7, 5, 3] : List ℕ).prod (cands 17 [19, 7, 5, 3] 73) = true := by
  decide +kernel

theorem dg_12 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [19, 7, 5, 3] [67, 37, 31, 13, 17] 73 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_12
  exact List.forall_mem_cons.mpr ⟨dg_11 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_13 : search 17 [([37, 19, 7, 5, 3], [31, 13, 17], 37), ([67, 19, 7, 5, 3], [37, 31, 13, 17], 67), ([19, 7, 5, 3], [67, 37, 31, 13, 17], 73)] 100000 [19, 7, 5, 3] [31, 13, 17] 37
    (opens [19, 7, 5, 3]) (succProd [19, 7, 5, 3]) ([19, 7, 5, 3] : List ℕ).prod (cands 17 [19, 7, 5, 3] 37) = true := by
  decide +kernel

theorem dg_13 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [19, 7, 5, 3] [31, 13, 17] 37 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_13
  exact List.forall_mem_cons.mpr ⟨kg_5 hc5, List.forall_mem_cons.mpr ⟨kg_6 hc6, List.forall_mem_cons.mpr ⟨dg_12 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg_14 : search 17 [([31, 19, 7, 5, 3], [13, 17], 31), ([19, 7, 5, 3], [31, 13, 17], 37)] 100000 [19, 7, 5, 3] [13, 17] 19
    (opens [19, 7, 5, 3]) (succProd [19, 7, 5, 3]) ([19, 7, 5, 3] : List ℕ).prod (cands 17 [19, 7, 5, 3] 19) = true := by
  decide +kernel

theorem dg_14 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [19, 7, 5, 3] [13, 17] 19 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_14
  exact List.forall_mem_cons.mpr ⟨kg_4 hc4, List.forall_mem_cons.mpr ⟨dg_13 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩

theorem kg_7 {P : Finset ℕ} (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) :
    St P [61, 31, 7, 5, 3] [19, 13, 17] 61 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc7 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 31, 61] : List ℕ), x ∈ ([61, 31, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

theorem kg_8 {P : Finset ℕ} (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) :
    St P [67, 31, 7, 5, 3] [61, 19, 13, 17] 67 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc8 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([5, 7, 31, 67] : List ℕ), x ∈ ([67, 31, 7, 5, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

set_option maxHeartbeats 0 in
theorem cg_15 : search 17 [] 100000 [157, 127, 79, 31, 7, 5, 3] [67, 61, 19, 13, 17] 157
    (opens [157, 127, 79, 31, 7, 5, 3]) (succProd [157, 127, 79, 31, 7, 5, 3]) ([157, 127, 79, 31, 7, 5, 3] : List ℕ).prod (cands 17 [157, 127, 79, 31, 7, 5, 3] 157) = true := by
  decide +kernel

theorem dg_15 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [157, 127, 79, 31, 7, 5, 3] [67, 61, 19, 13, 17] 157 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_15
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg_16 : search 17 [([157, 127, 79, 31, 7, 5, 3], [67, 61, 19, 13, 17], 157)] 100000 [127, 79, 31, 7, 5, 3] [67, 61, 19, 13, 17] 127
    (opens [127, 79, 31, 7, 5, 3]) (succProd [127, 79, 31, 7, 5, 3]) ([127, 79, 31, 7, 5, 3] : List ℕ).prod (cands 17 [127, 79, 31, 7, 5, 3] 127) = true := by
  decide +kernel

theorem dg_16 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [127, 79, 31, 7, 5, 3] [67, 61, 19, 13, 17] 127 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_16
  exact List.forall_mem_cons.mpr ⟨dg_15 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_17 : search 17 [([127, 79, 31, 7, 5, 3], [67, 61, 19, 13, 17], 127)] 100000 [79, 31, 7, 5, 3] [67, 61, 19, 13, 17] 79
    (opens [79, 31, 7, 5, 3]) (succProd [79, 31, 7, 5, 3]) ([79, 31, 7, 5, 3] : List ℕ).prod (cands 17 [79, 31, 7, 5, 3] 79) = true := by
  decide +kernel

theorem dg_17 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [79, 31, 7, 5, 3] [67, 61, 19, 13, 17] 79 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_17
  exact List.forall_mem_cons.mpr ⟨dg_16 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_18 : search 17 [([61, 31, 7, 5, 3], [19, 13, 17], 61), ([67, 31, 7, 5, 3], [61, 19, 13, 17], 67), ([79, 31, 7, 5, 3], [67, 61, 19, 13, 17], 79)] 100000 [31, 7, 5, 3] [19, 13, 17] 61
    (opens [31, 7, 5, 3]) (succProd [31, 7, 5, 3]) ([31, 7, 5, 3] : List ℕ).prod (cands 17 [31, 7, 5, 3] 61) = true := by
  decide +kernel

theorem dg_18 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [31, 7, 5, 3] [19, 13, 17] 61 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_18
  exact List.forall_mem_cons.mpr ⟨kg_7 hc7, List.forall_mem_cons.mpr ⟨kg_8 hc8, List.forall_mem_cons.mpr ⟨dg_17 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg_19 : search 17 [([31, 7, 5, 3], [19, 13, 17], 61)] 100000 [31, 7, 5, 3] [19, 13, 17] 31
    (opens [31, 7, 5, 3]) (succProd [31, 7, 5, 3]) ([31, 7, 5, 3] : List ℕ).prod (cands 17 [31, 7, 5, 3] 31) = true := by
  decide +kernel

theorem dg_19 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [31, 7, 5, 3] [19, 13, 17] 31 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_19
  exact List.forall_mem_cons.mpr ⟨dg_18 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_20 : search 17 [([31, 7, 5, 3], [19, 13, 17], 31)] 100000 [7, 5, 3] [19, 13, 17] 25
    (opens [7, 5, 3]) (succProd [7, 5, 3]) ([7, 5, 3] : List ℕ).prod (cands 17 [7, 5, 3] 25) = true := by
  decide +kernel

theorem dg_20 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [7, 5, 3] [19, 13, 17] 25 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_20
  exact List.forall_mem_cons.mpr ⟨dg_19 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_21 : search 17 [([13, 7, 5, 3], [17], 13), ([19, 7, 5, 3], [13, 17], 19), ([7, 5, 3], [19, 13, 17], 25)] 100000 [7, 5, 3] [17] 13
    (opens [7, 5, 3]) (succProd [7, 5, 3]) ([7, 5, 3] : List ℕ).prod (cands 17 [7, 5, 3] 13) = true := by
  decide +kernel

theorem dg_21 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [7, 5, 3] [17] 13 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_21
  exact List.forall_mem_cons.mpr ⟨dg_10 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, List.forall_mem_cons.mpr ⟨dg_14 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, List.forall_mem_cons.mpr ⟨dg_20 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg_22 : search 17 [([7, 5, 3], [17], 13)] 100000 [7, 5, 3] [17] 7
    (opens [7, 5, 3]) (succProd [7, 5, 3]) ([7, 5, 3] : List ℕ).prod (cands 17 [7, 5, 3] 7) = true := by
  decide +kernel

theorem dg_22 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [7, 5, 3] [17] 7 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_22
  exact List.forall_mem_cons.mpr ⟨dg_21 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_23 : search 17 [([7, 5, 3], [17], 7)] 100000 [5, 3] [17] 5
    (opens [5, 3]) (succProd [5, 3]) ([5, 3] : List ℕ).prod (cands 17 [5, 3] 5) = true := by
  decide +kernel

theorem dg_23 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [5, 3] [17] 5 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_23
  exact List.forall_mem_cons.mpr ⟨dg_22 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

theorem kg_9 {P : Finset ℕ} (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [43, 31, 13, 11, 7, 3] [5, 17] 43 → False := by
  rintro ⟨hX, -, -, -⟩
  exact hc9 fun c hc => hX c (by
    have hsub : ∀ x ∈ ([7, 11, 13, 31, 43] : List ℕ), x ∈ ([43, 31, 13, 11, 7, 3] : List ℕ) := by decide +kernel
    exact hsub c hc)

set_option maxHeartbeats 0 in
theorem cg_24 : search 17 [] 100000 [127, 103, 67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 253
    (opens [127, 103, 67, 61, 31, 13, 11, 7, 3]) (succProd [127, 103, 67, 61, 31, 13, 11, 7, 3]) ([127, 103, 67, 61, 31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [127, 103, 67, 61, 31, 13, 11, 7, 3] 253) = true := by
  decide +kernel

theorem dg_24 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [127, 103, 67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 253 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_24
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg_25 : search 17 [([127, 103, 67, 61, 31, 13, 11, 7, 3], [43, 5, 17], 253)] 100000 [127, 103, 67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 127
    (opens [127, 103, 67, 61, 31, 13, 11, 7, 3]) (succProd [127, 103, 67, 61, 31, 13, 11, 7, 3]) ([127, 103, 67, 61, 31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [127, 103, 67, 61, 31, 13, 11, 7, 3] 127) = true := by
  decide +kernel

theorem dg_25 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [127, 103, 67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 127 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_25
  exact List.forall_mem_cons.mpr ⟨dg_24 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_26 : search 17 [([127, 103, 67, 61, 31, 13, 11, 7, 3], [43, 5, 17], 127)] 100000 [103, 67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 103
    (opens [103, 67, 61, 31, 13, 11, 7, 3]) (succProd [103, 67, 61, 31, 13, 11, 7, 3]) ([103, 67, 61, 31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [103, 67, 61, 31, 13, 11, 7, 3] 103) = true := by
  decide +kernel

theorem dg_26 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [103, 67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 103 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_26
  exact List.forall_mem_cons.mpr ⟨dg_25 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_27 : search 17 [([103, 67, 61, 31, 13, 11, 7, 3], [43, 5, 17], 103)] 100000 [67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 67
    (opens [67, 61, 31, 13, 11, 7, 3]) (succProd [67, 61, 31, 13, 11, 7, 3]) ([67, 61, 31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [67, 61, 31, 13, 11, 7, 3] 67) = true := by
  decide +kernel

theorem dg_27 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [67, 61, 31, 13, 11, 7, 3] [43, 5, 17] 67 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_27
  exact List.forall_mem_cons.mpr ⟨dg_26 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_28 : search 17 [([67, 61, 31, 13, 11, 7, 3], [43, 5, 17], 67)] 100000 [61, 31, 13, 11, 7, 3] [43, 5, 17] 61
    (opens [61, 31, 13, 11, 7, 3]) (succProd [61, 31, 13, 11, 7, 3]) ([61, 31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [61, 31, 13, 11, 7, 3] 61) = true := by
  decide +kernel

theorem dg_28 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [61, 31, 13, 11, 7, 3] [43, 5, 17] 61 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_28
  exact List.forall_mem_cons.mpr ⟨dg_27 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_29 : search 17 [([61, 31, 13, 11, 7, 3], [43, 5, 17], 61)] 100000 [31, 13, 11, 7, 3] [43, 5, 17] 61
    (opens [31, 13, 11, 7, 3]) (succProd [31, 13, 11, 7, 3]) ([31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [31, 13, 11, 7, 3] 61) = true := by
  decide +kernel

theorem dg_29 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [31, 13, 11, 7, 3] [43, 5, 17] 61 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_29
  exact List.forall_mem_cons.mpr ⟨dg_28 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_30 : search 17 [([43, 31, 13, 11, 7, 3], [5, 17], 43), ([31, 13, 11, 7, 3], [43, 5, 17], 61)] 100000 [31, 13, 11, 7, 3] [5, 17] 31
    (opens [31, 13, 11, 7, 3]) (succProd [31, 13, 11, 7, 3]) ([31, 13, 11, 7, 3] : List ℕ).prod (cands 17 [31, 13, 11, 7, 3] 31) = true := by
  decide +kernel

theorem dg_30 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [31, 13, 11, 7, 3] [5, 17] 31 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_30
  exact List.forall_mem_cons.mpr ⟨kg_9 hc9, List.forall_mem_cons.mpr ⟨dg_29 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg_31 : search 17 [([31, 13, 11, 7, 3], [5, 17], 31)] 100000 [13, 11, 7, 3] [5, 17] 25
    (opens [13, 11, 7, 3]) (succProd [13, 11, 7, 3]) ([13, 11, 7, 3] : List ℕ).prod (cands 17 [13, 11, 7, 3] 25) = true := by
  decide +kernel

theorem dg_31 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 11, 7, 3] [5, 17] 25 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_31
  exact List.forall_mem_cons.mpr ⟨dg_30 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_32 : search 17 [([13, 11, 7, 3], [5, 17], 25)] 100000 [13, 11, 7, 3] [5, 17] 13
    (opens [13, 11, 7, 3]) (succProd [13, 11, 7, 3]) ([13, 11, 7, 3] : List ℕ).prod (cands 17 [13, 11, 7, 3] 13) = true := by
  decide +kernel

theorem dg_32 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [13, 11, 7, 3] [5, 17] 13 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_32
  exact List.forall_mem_cons.mpr ⟨dg_31 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg_33 : search 17 [([13, 11, 7, 3], [5, 17], 13)] 100000 [11, 7, 3] [5, 17] 11
    (opens [11, 7, 3]) (succProd [11, 7, 3]) ([11, 7, 3] : List ℕ).prod (cands 17 [11, 7, 3] 11) = true := by
  decide +kernel

theorem dg_33 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [11, 7, 3] [5, 17] 11 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_33
  exact List.forall_mem_cons.mpr ⟨dg_32 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩

theorem kg_10 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [31, 13, 7, 3] [47, 23, 11, 5, 17] 31 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact hY 47 (by decide +kernel) (hC3 47 (by decide +kernel))

theorem kg_11 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [13, 7, 3] [47, 31, 23, 11, 5, 17] 25 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact hY 47 (by decide +kernel) (hC3 47 (by decide +kernel))

theorem kg_12 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [61, 41, 31, 7, 3] [23, 13, 11, 5, 17] 61 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact (by decide +kernel : (47 : ℕ) ∉ ([61, 41, 31, 7, 3] : List ℕ)) (hcl 47 (hC3 47 (by decide +kernel)) (by norm_num))

theorem kg_13 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [67, 41, 31, 7, 3] [61, 23, 13, 11, 5, 17] 67 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact (by decide +kernel : (47 : ℕ) ∉ ([67, 41, 31, 7, 3] : List ℕ)) (hcl 47 (hC3 47 (by decide +kernel)) (by norm_num))

theorem kg_14 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [31, 7, 3] [47, 41, 23, 13, 11, 5, 17] 31 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact hY 47 (by decide +kernel) (hC3 47 (by decide +kernel))

theorem kg_15 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [7, 3] [47, 41, 31, 23, 13, 11, 5, 17] 25 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact hY 47 (by decide +kernel) (hC3 47 (by decide +kernel))

set_option maxHeartbeats 0 in
theorem cg_34 : search 17 [([11, 7, 3], [5, 17], 11), ([31, 13, 7, 3], [47, 23, 11, 5, 17], 31), ([13, 7, 3], [47, 31, 23, 11, 5, 17], 25), ([61, 41, 31, 7, 3], [23, 13, 11, 5, 17], 61), ([67, 41, 31, 7, 3], [61, 23, 13, 11, 5, 17], 67), ([31, 7, 3], [47, 41, 23, 13, 11, 5, 17], 31), ([7, 3], [47, 41, 31, 23, 13, 11, 5, 17], 25)] 100000 [7, 3] [5, 17] 7
    (opens [7, 3]) (succProd [7, 3]) ([7, 3] : List ℕ).prod (cands 17 [7, 3] 7) = true := by
  decide +kernel

theorem dg_34 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [7, 3] [5, 17] 7 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_34
  exact List.forall_mem_cons.mpr ⟨dg_33 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, List.forall_mem_cons.mpr ⟨kg_10 hR, List.forall_mem_cons.mpr ⟨kg_11 hR, List.forall_mem_cons.mpr ⟨kg_12 hR, List.forall_mem_cons.mpr ⟨kg_13 hR, List.forall_mem_cons.mpr ⟨kg_14 hR, List.forall_mem_cons.mpr ⟨kg_15 hR, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

theorem kg_16 {P : Finset ℕ} (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) :
    St P [31, 3] [47, 23, 11, 7, 5, 17] 31 → False := by
  rintro ⟨-, -, hY, hcl⟩
  rcases hR with hC0 | hC1 | hC2 | hC3
  · exact hY 5 (by decide +kernel) (hC0 5 (by decide +kernel))
  · exact hY 11 (by decide +kernel) (hC1 11 (by decide +kernel))
  · exact hY 23 (by decide +kernel) (hC2 23 (by decide +kernel))
  · exact hY 47 (by decide +kernel) (hC3 47 (by decide +kernel))

set_option maxHeartbeats 0 in
theorem cg_35 : search 17 [([5, 3], [17], 5), ([7, 3], [5, 17], 7), ([31, 3], [47, 23, 11, 7, 5, 17], 31)] 100000 [3] [17] 5
    (opens [3]) (succProd [3]) ([3] : List ℕ).prod (cands 17 [3] 5) = true := by
  decide +kernel

theorem dg_35 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [3] [17] 5 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_35
  exact List.forall_mem_cons.mpr ⟨dg_23 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, List.forall_mem_cons.mpr ⟨dg_34 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, List.forall_mem_cons.mpr ⟨kg_16 hR, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg_36 : search 17 [([3], [17], 5)] 100000 [3] [17] 3
    (opens [3]) (succProd [3]) ([3] : List ℕ).prod (cands 17 [3] 3) = true := by
  decide +kernel

theorem dg_36 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 17 P m K K') (hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P)) (hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P) (hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P) (hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P) (hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P) (hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P) (hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P) (hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P) (hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P) (hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P) (hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P) :
    St P [3] [17] 3 → False := by
  refine chunk_sound C _ (holes_ok ?_) _ _ _ _ (by norm_num) cg_36
  exact List.forall_mem_cons.mpr ⟨dg_35 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9, fun _ h => absurd h List.not_mem_nil⟩


theorem setupNo5 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (he32 : 32 ≤ n.factorization z)
    (hm : 64 ≤ padicValNat 2 n) (h3n : 3 ∣ n)
    (Y : List ℕ) (hY : ∀ y ∈ Y, y = z ∨ ¬ y ∣ n) :
    ∃ (P : Finset ℕ) (m K K' : ℕ), Ctx z P m K K' ∧ St P [3] Y 3 ∧ (∀ q ∈ P, q ∣ n) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n → q ∈ P := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := by omega
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self z)
  have hYP : ∀ y ∈ Y, y ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    intro y hy hmem
    rcases hY y hy with rfl | hnd
    · exact hzP hmem
    · exact hnd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1))
  have hPn : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ n :=
    fun q hq => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have hnP : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun q hq hq2 hqz hqn => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩⟩,
        fun hmem => hqz (Finset.mem_singleton.mp hmem)⟩
  have h3P := hnP 3 (by norm_num) (by norm_num) (by omega) h3n
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) = P at hP E hzP hYP hPn hnP h3P
  generalize padicValNat 2 n = m at E hm
  generalize n.factorization z = e at E he32
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have hzq : (7 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz7
  have hpow : (z : ℚ) ^ 32 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he32
  have hp32 : (0 : ℚ) < (z : ℚ) ^ 32 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  refine ⟨P, m, z ^ e, 1 + z ^ e,
    { hz := hz
      hz5 := by omega
      hP := hP
      E := E
      hK0 := Nat.pos_of_ne_zero (by positivity)
      hKK := Nat.le_add_left _ _
      hKq := by
        push_cast
        rw [div_le_div_iff₀ hpe hp32]
        nlinarith [hpow]
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp
      hm := hm },
    ⟨fun x hx => ?_, by decide, hYP, fun p hp hp3 => ?_⟩, hPn, hnP⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl; exact h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)



theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R3.H1 := by
  refine ⟨63, fun n h hS he ha hex hall => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hepos := (by norm_num : Nat.Prime 17).factorization_pos_of_dvd h.2.ne' hzn
  have he32 : 32 ≤ n.factorization 17 := by omega
  have h3n : 3 ∣ n := by
    obtain ⟨q, hqm, hqd⟩ := hex
    have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
    obtain ⟨S1, -⟩ := facts hP (prime_dvd_prime_pow (e := n.factorization 17) (by norm_num)) E
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · have hpP : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, hqd, h.2.ne'⟩⟩, by decide⟩
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (S1 3 (by norm_num) (by decide) (by decide) 5 hpP (by norm_num))).1)
    · have hpP : 11 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, hqd, h.2.ne'⟩⟩, by decide⟩
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (S1 3 (by norm_num) (by decide) (by decide) 11 hpP (by norm_num))).1)
    · have hpP : 23 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, hqd, h.2.ne'⟩⟩, by decide⟩
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (S1 3 (by norm_num) (by decide) (by decide) 23 hpP (by norm_num))).1)
    · have hpP : 47 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, hqd, h.2.ne'⟩⟩, by decide⟩
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (S1 3 (by norm_num) (by decide) (by decide) 47 hpP (by norm_num))).1)
  obtain ⟨P, m, K, K', C, hSt, hPn, hnP⟩ := setupNo5 h (by norm_num : Nat.Prime 17) (by norm_num) hS he32 hm h3n
    [17]
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl; exact Or.inl rfl)
  have hR : (∀ k ∈ ([5] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([11] : List ℕ), k ∈ P) ∨
      (∀ k ∈ ([23] : List ℕ), k ∈ P) ∨ (∀ k ∈ ([47] : List ℕ), k ∈ P) := by
    obtain ⟨q, hqm, hqd⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · left; intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl; exact hnP 5 (by norm_num) (by norm_num) (by norm_num) hqd
    · right; left; intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl; exact hnP 11 (by norm_num) (by norm_num) (by norm_num) hqd
    · right; right; left; intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl; exact hnP 23 (by norm_num) (by norm_num) (by norm_num) hqd
    · right; right; right; intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl; exact hnP 47 (by norm_num) (by norm_num) (by norm_num) hqd
  have hc0 : ¬ ∀ c ∈ ([5, 7, 13, 67] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 13, 67} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc1 : ¬ ∀ c ∈ ([5, 7, 13, 79] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 13, 79} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc2 : ¬ ∀ c ∈ ([5, 7, 13, 103] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 13, 103} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc3 : ¬ ∀ c ∈ ([5, 7, 13, 127] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 13, 127} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc4 : ¬ ∀ c ∈ ([5, 7, 19, 31] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 19, 31} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc5 : ¬ ∀ c ∈ ([5, 7, 19, 37] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 19, 37} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc6 : ¬ ∀ c ∈ ([5, 7, 19, 67] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 19, 67} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc7 : ¬ ∀ c ∈ ([5, 7, 31, 61] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 31, 61} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc8 : ¬ ∀ c ∈ ([5, 7, 31, 67] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {5, 7, 31, 67} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  have hc9 : ¬ ∀ c ∈ ([7, 11, 13, 31, 43] : List ℕ), c ∈ P := by obtain ⟨p, hp, hpn⟩ := hall {7, 11, 13, 31, 43} (by simp); exact fun hh => hpn (hPn p (hh p (by simpa using hp)))
  exact dg_36 C hR hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hSt


end OMA.P_Frontier_82914

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R3.H1 :=
  OMA.P_Frontier_82914.step_proof
