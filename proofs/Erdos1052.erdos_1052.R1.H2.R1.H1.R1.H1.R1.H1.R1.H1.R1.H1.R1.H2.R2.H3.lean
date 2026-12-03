import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.

/-! Frontier soundness adapted from @aroth01, PR 42264 (Apache-2.0). New certificate: 124681 states, 193 pieces, with 23, 367, 31 and 61 forced. -/
namespace OMA.P_Erdos1052_z3_e5_odd_part2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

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
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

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
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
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

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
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
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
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
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search holes f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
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
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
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
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
def searchAt (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  search holes 1024 X Y N (opens X) (succProd X) X.prod (cands X N)

/-- A chunk with no holes needs no closure assumptions. -/
theorem no_holes {P : Finset ℕ} :
    ∀ X Y N, (X, Y, N) ∈ ([] : List (List ℕ × List ℕ × ℕ)) → St P X Y N → False :=
  fun _ _ _ hmem => absurd hmem List.not_mem_nil

/-- Soundness of one evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).
def x1003 : List ℕ := [9343, 8191, 257, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y1003 : List ℕ := [7591, 4111, 1663, 733, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c1003 : searchAt [] x1003 y1003 9343 = true := by
  decide +kernel

theorem d1003 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1003 y1003 9343 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c1003

def x1668 : List ℕ := 11743 :: x1003.tail
def y1668 : List ℕ := 9343 :: y1003

set_option maxHeartbeats 0 in
theorem c1668 : searchAt [] x1668 y1668 11743 = true := by
  decide +kernel

theorem d1668 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1668 y1668 11743 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c1668

def x544 : List ℕ := x1003.drop 2
def y544 : List ℕ := y1003.tail

set_option maxHeartbeats 0 in
theorem c544 : searchAt [(x1003, y1003, 9343), (x1668, y1668, 11743)] x544 y544 4097 = true := by
  decide +kernel

theorem d544 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x544 y544 4097 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d1003 C | exact d1668 C) _ _ _ _ (by norm_num) c544

def x24 : List ℕ := x544
def y24 : List ℕ := y544.drop 2

set_option maxHeartbeats 0 in
theorem c24 : searchAt [(x544, y544, 4097)] x24 y24 1025 = true := by
  decide +kernel

theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 1025 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d544 C) _ _ _ _ (by norm_num) c24

def x2615 : List ℕ := [131071, 12553, 6277, 733, 383] ++ x24.tail
def y2615 : List ℕ := [98047, 76231, 8191, 1663, 1531, 1117, 311, 257] ++ y24.tail

set_option maxHeartbeats 0 in
theorem c2615 : searchAt [] x2615 y2615 524281 = true := by
  decide +kernel

theorem d2615 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2615 y2615 524281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c2615

def x3597 : List ℕ := [76231, 9343, 8191] ++ x2615.drop 3
def y3597 : List ℕ := [131071, 98047, 71551, 16381, 7591, 6277] ++ y2615.drop 3

set_option maxHeartbeats 0 in
theorem c3597 : searchAt [] x3597 y3597 152461 = true := by
  decide +kernel

theorem d3597 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3597 y3597 152461 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c3597

def x4768 : List ℕ := [16777183, 4194271, 2096893, 1048447, 524287, 131071, 98047] ++ x3597.tail
def y4768 : List ℕ := [219149407, 205695487, 134912671, 109051903, 73269247, 33554167, 12855967, 10196887, 4579327, 1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231] ++ y3597.drop 2

set_option maxHeartbeats 0 in
theorem c4768 : searchAt [] x4768 y4768 268434913 = true := by
  decide +kernel

theorem d4768 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4768 y4768 268434913 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c4768

def x4580 : List ℕ := x4768.tail
def y4580 : List ℕ := y4768.drop 6

set_option maxHeartbeats 0 in
theorem c4580 : searchAt [(x4768, y4768, 268434913)] x4580 y4580 16777081 = true := by
  decide +kernel

theorem d4580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4580 y4580 16777081 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d4768 C) _ _ _ _ (by norm_num) c4580

def x4565 : List ℕ := x4768.drop 4
def y4565 : List ℕ := y4580.drop 4

set_option maxHeartbeats 0 in
theorem c4565 : searchAt [(x4580, y4580, 16777081)] x4565 y4565 524287 = true := by
  decide +kernel

theorem d4565 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4565 y4565 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d4580 C) _ _ _ _ (by norm_num) c4565

def x4202 : List ℕ := x4565.tail
def y4202 : List ℕ := y4580.drop 8

set_option maxHeartbeats 0 in
theorem c4202 : searchAt [(x4565, y4565, 524287)] x4202 y4202 524281 = true := by
  decide +kernel

theorem d4202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4202 y4202 524281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d4565 C) _ _ _ _ (by norm_num) c4202

def x7256 : List ℕ := 131071 :: x3597.tail
def y7256 : List ℕ := [252151, 98047] ++ y4565.drop 6

set_option maxHeartbeats 0 in
theorem c7256 : searchAt [] x7256 y7256 131071 = true := by
  decide +kernel

theorem d7256 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7256 y7256 131071 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c7256

def x6973 : List ℕ := x3597.tail
def y6973 : List ℕ := y7256.tail

set_option maxHeartbeats 0 in
theorem c6973 : searchAt [(x7256, y7256, 131071)] x6973 y6973 74737 = true := by
  decide +kernel

theorem d6973 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6973 y6973 74737 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d7256 C) _ _ _ _ (by norm_num) c6973

def x3415 : List ℕ := x6973
def y3415 : List ℕ := y3597.drop 2

set_option maxHeartbeats 0 in
theorem c3415 : searchAt [(x3597, y3597, 152461), (x4202, y4202, 524281), (x6973, y6973, 74737)] x3415 y3415 74737 = true := by
  decide +kernel

theorem d3415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3415 y3415 74737 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d3597 C | exact d4202 C | exact d6973 C) _ _ _ _ (by norm_num) c3415

def x8472 : List ℕ := [25100287, 131071, 50221, 25111, 16381] ++ x6973.tail
def y8472 : List ℕ := [27257983, 20393983, 13631383, 4194271, 1568767, 524287, 98047, 76231, 9343] ++ y3597.drop 4

set_option maxHeartbeats 0 in
theorem c8472 : searchAt [] x8472 y8472 25100287 = true := by
  decide +kernel

theorem d8472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8472 y8472 25100287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c8472

def x8098 : List ℕ := x8472.tail
def y8098 : List ℕ := y8472.drop 3

set_option maxHeartbeats 0 in
theorem c8098 : searchAt [(x8472, y8472, 25100287)] x8098 y8098 8388481 = true := by
  decide +kernel

theorem d8098 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8098 y8098 8388481 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d8472 C) _ _ _ _ (by norm_num) c8098

def x10060 : List ℕ := x8472.drop 4
def y10060 : List ℕ := 25111 :: y8472.drop 8

set_option maxHeartbeats 0 in
theorem c10060 : searchAt [] x10060 y10060 16381 = true := by
  decide +kernel

theorem d10060 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10060 y10060 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c10060

def x8076 : List ℕ := x6973.tail
def y8076 : List ℕ := y8472.drop 8

set_option maxHeartbeats 0 in
theorem c8076 : searchAt [(x8098, y8098, 8388481), (x10060, y10060, 16381)] x8076 y8076 16381 = true := by
  decide +kernel

theorem d8076 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8076 y8076 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d8098 C | exact d10060 C) _ _ _ _ (by norm_num) c8076

def x11655 : List ℕ := [8191, 1663, 1531] ++ x2615.drop 4
def y11655 : List ℕ := [6277, 3061, 1117, 733] ++ y2615.drop 6

set_option maxHeartbeats 0 in
theorem c11655 : searchAt [] x11655 y11655 8191 = true := by
  decide +kernel

theorem d11655 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11655 y11655 8191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c11655

def x12411 : List ℕ := [12241, 11743, 8191, 6277, 6121, 3061] ++ x11655.drop 2
def y12411 : List ℕ := [24481, 16381, 12553, 1663] ++ y11655.drop 2

set_option maxHeartbeats 0 in
theorem c12411 : searchAt [] x12411 y12411 97921 = true := by
  decide +kernel

theorem d12411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12411 y12411 97921 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c12411

def x13522 : List ℕ := [152671, 131071, 97927, 12553, 12241] ++ x12411.drop 2
def y13522 : List ℕ := [38167, 24481, 16381, 11743] ++ y12411.drop 3

set_option maxHeartbeats 0 in
theorem c13522 : searchAt [] x13522 y13522 152671 = true := by
  decide +kernel

theorem d13522 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13522 y13522 152671 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c13522

def x13520 : List ℕ := x13522.drop 2
def y13520 : List ℕ := y13522

set_option maxHeartbeats 0 in
theorem c13520 : searchAt [(x13522, y13522, 152671)] x13520 y13520 97927 = true := by
  decide +kernel

theorem d13520 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13520 y13520 97927 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d13522 C) _ _ _ _ (by norm_num) c13520

def x14598 : List ℕ := 131071 :: x13520.tail
def y14598 : List ℕ := 97927 :: y13522

set_option maxHeartbeats 0 in
theorem c14598 : searchAt [] x14598 y14598 131071 = true := by
  decide +kernel

theorem d14598 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14598 y14598 131071 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c14598

def x13413 : List ℕ := x13522.drop 4
def y13413 : List ℕ := y13522.drop 3

set_option maxHeartbeats 0 in
theorem c13413 : searchAt [(x13520, y13520, 97927), (x14598, y14598, 131071)] x13413 y13413 12241 = true := by
  decide +kernel

theorem d13413 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13413 y13413 12241 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d13520 C | exact d14598 C) _ _ _ _ (by norm_num) c13413

def x12400 : List ℕ := x13413.tail
def y12400 : List ℕ := y13413.tail

set_option maxHeartbeats 0 in
theorem c12400 : searchAt [(x12411, y12411, 97921), (x13413, y13413, 12241)] x12400 y12400 8191 = true := by
  decide +kernel

theorem d12400 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12400 y12400 8191 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d12411 C | exact d13413 C) _ _ _ _ (by norm_num) c12400

def x16862 : List ℕ := [60727, 12241, 11743, 8191, 7591] ++ x12411.drop 4
def y16862 : List ℕ := [24481, 16381, 6277] ++ y12400

set_option maxHeartbeats 0 in
theorem c16862 : searchAt [] x16862 y16862 60727 = true := by
  decide +kernel

theorem d16862 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16862 y16862 60727 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c16862

def x16484 : List ℕ := x16862.drop 2
def y16484 : List ℕ := 6277 :: y12400

set_option maxHeartbeats 0 in
theorem c16484 : searchAt [(x16862, y16862, 60727)] x16484 y16484 11743 = true := by
  decide +kernel

theorem d16484 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16484 y16484 11743 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d16862 C) _ _ _ _ (by norm_num) c16484

def x18863 : List ℕ := [16777183, 16158367, 6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191] ++ x12411.drop 4
def y18863 : List ℕ := [12855967, 4579327, 1048573, 803497, 97927, 71551, 24481, 7591] ++ y16484

set_option maxHeartbeats 0 in
theorem c18863 : searchAt [] x18863 y18863 16777183 = true := by
  decide +kernel

theorem d18863 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18863 y18863 16777183 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c18863

def x18861 : List ℕ := x18863.drop 2
def y18861 : List ℕ := y18863

set_option maxHeartbeats 0 in
theorem c18861 : searchAt [(x18863, y18863, 16777183)] x18861 y18861 12534733 = true := by
  decide +kernel

theorem d18861 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18861 y18861 12534733 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18863 C) _ _ _ _ (by norm_num) c18861

def x18476 : List ℕ := x18861.tail
def y18476 : List ℕ := y18863.tail

set_option maxHeartbeats 0 in
theorem c18476 : searchAt [(x18861, y18861, 12534733)] x18476 y18476 4194271 = true := by
  decide +kernel

theorem d18476 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18476 y18476 4194271 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18861 C) _ _ _ _ (by norm_num) c18476

def x18379 : List ℕ := x18863.drop 5
def y18379 : List ℕ := y18863.drop 4

set_option maxHeartbeats 0 in
theorem c18379 : searchAt [(x18476, y18476, 4194271)] x18379 y18379 524287 = true := by
  decide +kernel

theorem d18379 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18379 y18379 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18476 C) _ _ _ _ (by norm_num) c18379

def x18220 : List ℕ := x18861.drop 7
def y18220 : List ℕ := 7591 :: y16484

set_option maxHeartbeats 0 in
theorem c18220 : searchAt [(x18379, y18379, 524287)] x18220 y18220 12241 = true := by
  decide +kernel

theorem d18220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18220 y18220 12241 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18379 C) _ _ _ _ (by norm_num) c18220

def x21587 : List ℕ := x18379.drop 7
def y21587 : List ℕ := 9343 :: y18220

set_option maxHeartbeats 0 in
theorem c21587 : searchAt [] x21587 y21587 8191 = true := by
  decide +kernel

theorem d21587 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21587 y21587 8191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c21587

def x16481 : List ℕ := x21587.tail
def y16481 : List ℕ := y16484

set_option maxHeartbeats 0 in
theorem c16481 : searchAt [(x16484, y16484, 11743), (x18220, y18220, 12241), (x21587, y21587, 8191)] x16481 y16481 6121 = true := by
  decide +kernel

theorem d16481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16481 y16481 6121 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d16484 C | exact d18220 C | exact d21587 C) _ _ _ _ (by norm_num) c16481

def x11277 : List ℕ := x11655.drop 2
def y11277 : List ℕ := y12400.tail

set_option maxHeartbeats 0 in
theorem c11277 : searchAt [(x11655, y11655, 8191), (x12400, y12400, 8191), (x16481, y16481, 6121)] x11277 y11277 1531 = true := by
  decide +kernel

theorem d11277 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11277 y11277 1531 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d11655 C | exact d12400 C | exact d16481 C) _ _ _ _ (by norm_num) c11277

def x2562 : List ℕ := x2615.drop 4
def y2562 : List ℕ := y2615.drop 6

set_option maxHeartbeats 0 in
theorem c2562 : searchAt [(x2615, y2615, 524281), (x3415, y3415, 74737), (x8076, y8076, 16381), (x11277, y11277, 1531)] x2562 y2562 383 = true := by
  decide +kernel

theorem d2562 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2562 y2562 383 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d2615 C | exact d3415 C | exact d8076 C | exact d11277 C) _ _ _ _ (by norm_num) c2562

def x23570 : List ℕ := [3181, 127, 103] ++ x24.drop 2
def y23570 : List ℕ := [195071, 156971, 131071, 79103, 76343, 48767, 39551, 26161, 25447, 13183, 11743, 9887, 8807, 8191, 6361, 6143, 4943, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c23570 : searchAt [] x23570 y23570 203521 = true := by
  decide +kernel

theorem d23570 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23570 y23570 203521 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c23570

def x23050 : List ℕ := x23570
def y23050 : List ℕ := [13183, 11743, 9887, 8807, 8191, 6361, 6143, 4943, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c23050 : searchAt [(x23570, y23570, 203521)] x23050 y23050 12721 = true := by
  decide +kernel

theorem d23050 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23050 y23050 12721 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d23570 C) _ _ _ _ (by norm_num) c23050

def x24196 : List ℕ := 4127 :: x23570.tail
def y24196 : List ℕ := 3181 :: y23050.drop 8

set_option maxHeartbeats 0 in
theorem c24196 : searchAt [] x24196 y24196 4127 = true := by
  decide +kernel

theorem d24196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24196 y24196 4127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c24196

def x25811 : List ℕ := [16777183, 1048447, 524287, 131071, 37591, 8191, 6143] ++ x23570.tail
def y25811 : List ℕ := [32319487, 27591793, 25161727, 4811647, 4194271, 2096893, 2019967, 1572607, 1209631, 1048573, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127] ++ y24196

set_option maxHeartbeats 0 in
theorem c25811 : searchAt [] x25811 y25811 33554365 = true := by
  decide +kernel

theorem d25811 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25811 y25811 33554365 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c25811

def x26482 : List ℕ := x25811.tail
def y26482 : List ℕ := 16777183 :: y25811.drop 3

set_option maxHeartbeats 0 in
theorem c26482 : searchAt [] x26482 y26482 16775137 = true := by
  decide +kernel

theorem d26482 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26482 y26482 16775137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c26482

def x27360 : List ℕ := [25161727, 1048573] ++ x26482.tail
def y27360 : List ℕ := [32319487, 27591793, 6749383, 4811647, 4194271, 2019967, 1572607, 1209631, 1048447] ++ y26482.drop 8

set_option maxHeartbeats 0 in
theorem c27360 : searchAt [] x27360 y27360 25161727 = true := by
  decide +kernel

theorem d27360 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27360 y27360 25161727 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c27360

def x27934 : List ℕ := x27360.tail
def y27934 : List ℕ := 25161727 :: y27360.drop 2

set_option maxHeartbeats 0 in
theorem c27934 : searchAt [] x27934 y27934 16777153 = true := by
  decide +kernel

theorem d27934 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27934 y27934 16777153 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c27934

def x28714 : List ℕ := 1209631 :: x26482.tail
def y28714 : List ℕ := [4194271, 1572607, 1048573] ++ y27360.drop 8

set_option maxHeartbeats 0 in
theorem c28714 : searchAt [] x28714 y28714 2419261 = true := by
  decide +kernel

theorem d28714 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28714 y28714 2419261 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c28714

def x29384 : List ℕ := [4194271, 1572607] ++ x26482.tail
def y29384 : List ℕ := [4811647, 2019967, 1209631] ++ y28714.drop 2

set_option maxHeartbeats 0 in
theorem c29384 : searchAt [] x29384 y29384 4194271 = true := by
  decide +kernel

theorem d29384 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29384 y29384 4194271 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c29384

def x30027 : List ℕ := x29384.tail
def y30027 : List ℕ := 4194271 :: y29384.tail

set_option maxHeartbeats 0 in
theorem c30027 : searchAt [] x30027 y30027 3145213 = true := by
  decide +kernel

theorem d30027 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30027 y30027 3145213 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c30027

def x30652 : List ℕ := 2019967 :: x26482.tail
def y30652 : List ℕ := 1572607 :: y29384.drop 2

set_option maxHeartbeats 0 in
theorem c30652 : searchAt [] x30652 y30652 4039933 = true := by
  decide +kernel

theorem d30652 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30652 y30652 4039933 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c30652

def x31864 : List ℕ := [1209631, 1048447] ++ x25811.drop 3
def y31864 : List ℕ := [566911, 524287] ++ y28714.drop 5

set_option maxHeartbeats 0 in
theorem c31864 : searchAt [] x31864 y31864 1209631 = true := by
  decide +kernel

theorem d31864 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31864 y31864 1209631 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31864

def x31605 : List ℕ := x25811.drop 3
def y31605 : List ℕ := y31864.tail

set_option maxHeartbeats 0 in
theorem c31605 : searchAt [(x31864, y31864, 1209631)] x31605 y31605 524281 = true := by
  decide +kernel

theorem d31605 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31605 y31605 524281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d31864 C) _ _ _ _ (by norm_num) c31605

def x25505 : List ℕ := x31605
def y25505 : List ℕ := y28714.drop 6

set_option maxHeartbeats 0 in
theorem c25505 : searchAt [(x25811, y25811, 33554365), (x26482, y26482, 16775137), (x27360, y27360, 25161727), (x27934, y27934, 16777153), (x28714, y28714, 2419261), (x29384, y29384, 4194271), (x30027, y30027, 3145213), (x30652, y30652, 4039933), (x31605, y31605, 524281)] x25505 y25505 262141 = true := by
  decide +kernel

theorem d25505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25505 y25505 262141 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d25811 C | exact d26482 C | exact d27360 C | exact d27934 C | exact d28714 C | exact d29384 C | exact d30027 C | exact d30652 C | exact d31605 C) _ _ _ _ (by norm_num) c25505

def x32800 : List ℕ := [262111, 210943] ++ x31605.tail
def y32800 : List ℕ := [504991, 131071] ++ y28714.drop 8

set_option maxHeartbeats 0 in
theorem c32800 : searchAt [] x32800 y32800 524221 = true := by
  decide +kernel

theorem d32800 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32800 y32800 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c32800

def x33828 : List ℕ := 262111 :: x31605.tail
def y33828 : List ℕ := 210943 :: y32800.tail

set_option maxHeartbeats 0 in
theorem c33828 : searchAt [] x33828 y33828 262111 = true := by
  decide +kernel

theorem d33828 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33828 y33828 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c33828

def x32764 : List ℕ := x31605.tail
def y32764 : List ℕ := y32800.tail

set_option maxHeartbeats 0 in
theorem c32764 : searchAt [(x32800, y32800, 524221), (x33828, y33828, 262111)] x32764 y32764 150361 = true := by
  decide +kernel

theorem d32764 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32764 y32764 150361 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d32800 C | exact d33828 C) _ _ _ _ (by norm_num) c32764

def x35677 : List ℕ := x32764.tail
def y35677 : List ℕ := [121951, 108631, 37591] ++ y31864.drop 6

set_option maxHeartbeats 0 in
theorem c35677 : searchAt [] x35677 y35677 131041 = true := by
  decide +kernel

theorem d35677 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35677 y35677 131041 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c35677

def x34794 : List ℕ := x35677
def y34794 : List ℕ := y35677.drop 2

set_option maxHeartbeats 0 in
theorem c34794 : searchAt [(x35677, y35677, 131041)] x34794 y34794 65521 = true := by
  decide +kernel

theorem d34794 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34794 y34794 65521 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d35677 C) _ _ _ _ (by norm_num) c34794

def x36643 : List ℕ := [786271, 524287, 131071, 24571, 9397] ++ x35677.tail
def y36643 : List ℕ := [566911, 504991, 210943, 49141, 18793, 13183, 11743, 8191] ++ y32764.drop 8

set_option maxHeartbeats 0 in
theorem c36643 : searchAt [] x36643 y36643 786271 = true := by
  decide +kernel

theorem d36643 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36643 y36643 786271 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c36643

def x36413 : List ℕ := x36643.drop 2
def y36413 : List ℕ := y36643.drop 2

set_option maxHeartbeats 0 in
theorem c36413 : searchAt [(x36643, y36643, 786271)] x36413 y36413 262141 = true := by
  decide +kernel

theorem d36413 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36413 y36413 262141 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d36643 C) _ _ _ _ (by norm_num) c36413

def x38231 : List ℕ := [1572511, 210943, 131071, 49141, 24571, 11743] ++ x35677.tail
def y38231 : List ℕ := [33292033, 16158367, 11184127, 4194271, 699007, 524287, 404113, 121951, 37591, 26161, 13183, 9397] ++ y36643.drop 7

set_option maxHeartbeats 0 in
theorem c38231 : searchAt [] x38231 y38231 50320321 = true := by
  decide +kernel

theorem d38231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38231 y38231 50320321 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c38231

def x39635 : List ℕ := [67108351, 50320351, 22368223, 2419057, 1572511, 1048573, 699007, 524287] ++ x38231.drop 2
def y39635 : List ℕ := [4194271, 566911, 404113, 210943] ++ y38231.drop 7

set_option maxHeartbeats 0 in
theorem c39635 : searchAt [] x39635 y39635 268433401 = true := by
  decide +kernel

theorem d39635 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39635 y39635 268433401 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c39635

def x39620 : List ℕ := x39635.drop 7
def y39620 : List ℕ := y39635.tail

set_option maxHeartbeats 0 in
theorem c39620 : searchAt [(x39635, y39635, 268433401)] x39620 y39620 524287 = true := by
  decide +kernel

theorem d39620 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39620 y39620 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d39635 C) _ _ _ _ (by norm_num) c39620

def x39130 : List ℕ := x39620.tail
def y39130 : List ℕ := y39635.drop 3

set_option maxHeartbeats 0 in
theorem c39130 : searchAt [(x39620, y39620, 524287)] x39130 y39130 262141 = true := by
  decide +kernel

theorem d39130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39130 y39130 262141 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d39620 C) _ _ _ _ (by norm_num) c39130

def x38084 : List ℕ := x39130.tail
def y38084 : List ℕ := y39130.tail

set_option maxHeartbeats 0 in
theorem c38084 : searchAt [(x38231, y38231, 50320321), (x39130, y39130, 262141)] x38084 y38084 98281 = true := by
  decide +kernel

theorem d38084 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38084 y38084 98281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d38231 C | exact d39130 C) _ _ _ _ (by norm_num) c38084

def x37789 : List ℕ := x38231.drop 5
def y37789 : List ℕ := y39635.drop 7

set_option maxHeartbeats 0 in
theorem c37789 : searchAt [(x38084, y38084, 98281)] x37789 y37789 23485 = true := by
  decide +kernel

theorem d37789 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37789 y37789 23485 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d38084 C) _ _ _ _ (by norm_num) c37789

def x41368 : List ℕ := [37591, 24571, 13183] ++ x35677.tail
def y41368 : List ℕ := [49141, 11743] ++ y37789.tail

set_option maxHeartbeats 0 in
theorem c41368 : searchAt [] x41368 y41368 75181 = true := by
  decide +kernel

theorem d41368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41368 y41368 75181 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c41368

def x41363 : List ℕ := x41368.drop 2
def y41363 : List ℕ := y41368.tail

set_option maxHeartbeats 0 in
theorem c41363 : searchAt [(x41368, y41368, 75181)] x41363 y41363 13183 = true := by
  decide +kernel

theorem d41363 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41363 y41363 13183 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d41368 C) _ _ _ _ (by norm_num) c41363

def x25171 : List ℕ := x35677.tail
def y25171 : List ℕ := y34794.drop 8

set_option maxHeartbeats 0 in
theorem c25171 : searchAt [(x25505, y25505, 262141), (x32764, y32764, 150361), (x34794, y34794, 65521), (x36413, y36413, 262141), (x37789, y37789, 23485), (x41363, y41363, 13183)] x25171 y25171 6143 = true := by
  decide +kernel

theorem d25171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25171 y25171 6143 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d25505 C | exact d32764 C | exact d34794 C | exact d36413 C | exact d37789 C | exact d41363 C) _ _ _ _ (by norm_num) c25171

def x42988 : List ℕ := [131071, 113647, 26161, 8191, 7103] ++ x23570.tail
def y42988 : List ℕ := [262111, 52321, 28411, 16381, 13183, 11743, 6143] ++ y25171

set_option maxHeartbeats 0 in
theorem c42988 : searchAt [] x42988 y42988 262141 = true := by
  decide +kernel

theorem d42988 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42988 y42988 262141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c42988

def x42733 : List ℕ := x42988.drop 2
def y42733 : List ℕ := y42988.drop 2

set_option maxHeartbeats 0 in
theorem c42733 : searchAt [(x42988, y42988, 262141)] x42733 y42733 52321 = true := by
  decide +kernel

theorem d42733 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42733 y42733 52321 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d42988 C) _ _ _ _ (by norm_num) c42733

def x45173 : List ℕ := [56821, 28411] ++ x42733.tail
def y45173 : List ℕ := [504991, 372871, 262111, 210943, 131071, 26161] ++ y42733.tail

set_option maxHeartbeats 0 in
theorem c45173 : searchAt [] x45173 y45173 454561 = true := by
  decide +kernel

theorem d45173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45173 y45173 454561 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c45173

def x44627 : List ℕ := x45173
def y44627 : List ℕ := y45173.drop 2

set_option maxHeartbeats 0 in
theorem c44627 : searchAt [(x45173, y45173, 454561)] x44627 y44627 227281 = true := by
  decide +kernel

theorem d44627 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44627 y44627 227281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d45173 C) _ _ _ _ (by norm_num) c44627

def x43927 : List ℕ := x45173
def y43927 : List ℕ := y45173.drop 4

set_option maxHeartbeats 0 in
theorem c43927 : searchAt [(x44627, y44627, 227281)] x43927 y43927 113641 = true := by
  decide +kernel

theorem d43927 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43927 y43927 113641 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d44627 C) _ _ _ _ (by norm_num) c43927

def x45750 : List ℕ := [262111, 210943, 131071] ++ x45173.tail
def y45750 : List ℕ := 56821 :: y43927.tail

set_option maxHeartbeats 0 in
theorem c45750 : searchAt [] x45750 y45750 262111 = true := by
  decide +kernel

theorem d45750 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45750 y45750 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c45750

def x46847 : List ℕ := 262111 :: x45750.drop 2
def y46847 : List ℕ := 210943 :: y45750

set_option maxHeartbeats 0 in
theorem c46847 : searchAt [] x46847 y46847 262111 = true := by
  decide +kernel

theorem d46847 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46847 y46847 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c46847

def x45748 : List ℕ := x46847.tail
def y45748 : List ℕ := y45750

set_option maxHeartbeats 0 in
theorem c45748 : searchAt [(x45750, y45750, 262111), (x46847, y46847, 262111)] x45748 y45748 131071 = true := by
  decide +kernel

theorem d45748 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45748 y45748 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d45750 C | exact d46847 C) _ _ _ _ (by norm_num) c45748

def x47966 : List ℕ := x45173.tail
def y47966 : List ℕ := 131071 :: y45750

set_option maxHeartbeats 0 in
theorem c47966 : searchAt [] x47966 y47966 113641 = true := by
  decide +kernel

theorem d47966 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47966 y47966 113641 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c47966

def x48967 : List ℕ := 11743 :: x42988.drop 4
def y48967 : List ℕ := 8191 :: y42988.drop 6

set_option maxHeartbeats 0 in
theorem c48967 : searchAt [] x48967 y48967 11743 = true := by
  decide +kernel

theorem d48967 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48967 y48967 11743 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c48967

def x49832 : List ℕ := [524287, 15241, 8191, 7621] ++ x23570.tail
def y49832 : List ℕ := [786431, 780287, 757487, 731567, 699007, 528383, 504991, 372871, 262127, 262111, 196583, 195071, 131071, 131063, 66047, 48767, 33023, 16381, 11743, 8807, 7103, 6143] ++ y25171

set_option maxHeartbeats 0 in
theorem c49832 : searchAt [] x49832 y49832 524287 = true := by
  decide +kernel

theorem d49832 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49832 y49832 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c49832

def x49686 : List ℕ := x49832.tail
def y49686 : List ℕ := y49832.drop 8

set_option maxHeartbeats 0 in
theorem c49686 : searchAt [(x49832, y49832, 524287)] x49686 y49686 243841 = true := by
  decide +kernel

theorem d49686 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49686 y49686 243841 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d49832 C) _ _ _ _ (by norm_num) c49686

def x52501 : List ℕ := [131071, 16381] ++ x49686.tail
def y52501 : List ℕ := [36070961, 33548287, 33292033, 32319487, 31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143] ++ y25171

set_option maxHeartbeats 0 in
theorem c52501 : searchAt [] x52501 y52501 33553921 = true := by
  decide +kernel

theorem d52501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52501 y52501 33553921 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c52501

def x51950 : List ℕ := x52501
def y51950 : List ℕ := y52501.drop 2

set_option maxHeartbeats 0 in
theorem c51950 : searchAt [(x52501, y52501, 33553921)] x51950 y51950 16776961 = true := by
  decide +kernel

theorem d51950 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51950 y51950 16776961 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d52501 C) _ _ _ _ (by norm_num) c51950

def x51395 : List ℕ := x52501
def y51395 : List ℕ := y52501.drop 5

set_option maxHeartbeats 0 in
theorem c51395 : searchAt [(x51950, y51950, 16776961)] x51395 y51395 16776961 = true := by
  decide +kernel

theorem d51395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51395 y51395 16776961 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d51950 C) _ _ _ _ (by norm_num) c51395

def x53974 : List ℕ := [524287, 243871] ++ x52501.tail
def y53974 : List ℕ := [699007, 528383, 504991, 487741, 393143, 372871, 262127, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143] ++ y25171

set_option maxHeartbeats 0 in
theorem c53974 : searchAt [] x53974 y53974 524287 = true := by
  decide +kernel

theorem d53974 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53974 y53974 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c53974

def x53382 : List ℕ := x53974.tail
def y53382 : List ℕ := y53974.drop 4

set_option maxHeartbeats 0 in
theorem c53382 : searchAt [(x53974, y53974, 524287)] x53382 y53382 487741 = true := by
  decide +kernel

theorem d53382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53382 y53382 487741 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d53974 C) _ _ _ _ (by norm_num) c53382

def x54763 : List ℕ := x52501.tail
def y54763 : List ℕ := [262127, 243871] ++ y53974.drop 7

set_option maxHeartbeats 0 in
theorem c54763 : searchAt [] x54763 y54763 262081 = true := by
  decide +kernel

theorem d54763 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54763 y54763 262081 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c54763

def x51191 : List ℕ := x54763
def y51191 : List ℕ := y53382.drop 5

set_option maxHeartbeats 0 in
theorem c51191 : searchAt [(x51395, y51395, 16776961), (x53382, y53382, 487741), (x54763, y54763, 262081)] x51191 y51191 131041 = true := by
  decide +kernel

theorem d51191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51191 y51191 131041 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d51395 C | exact d53382 C | exact d54763 C) _ _ _ _ (by norm_num) c51191

def x51121 : List ℕ := x49686.tail
def y51121 : List ℕ := y54763.drop 8

set_option maxHeartbeats 0 in
theorem c51121 : searchAt [(x51191, y51191, 131041)] x51121 y51121 16381 = true := by
  decide +kernel

theorem d51121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51121 y51121 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d51191 C) _ _ _ _ (by norm_num) c51121

def x56151 : List ℕ := x51121.tail
def y56151 : List ℕ := 8191 :: y51191.drop 7

set_option maxHeartbeats 0 in
theorem c56151 : searchAt [] x56151 y56151 7621 = true := by
  decide +kernel

theorem d56151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56151 y56151 7621 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c56151

def x57326 : List ℕ := [524287, 131071, 13183, 8807, 8191] ++ x23570.tail
def y57326 : List ℕ := [3348481, 1048573, 1048447, 699007, 404113, 262111, 37591, 35227, 16381, 9397, 7621] ++ y56151.tail

set_option maxHeartbeats 0 in
theorem c57326 : searchAt [] x57326 y57326 2097145 = true := by
  decide +kernel

theorem d57326 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57326 y57326 2097145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c57326

def x56788 : List ℕ := x57326
def y56788 : List ℕ := y57326.drop 3

set_option maxHeartbeats 0 in
theorem c56788 : searchAt [(x57326, y57326, 2097145)] x56788 y56788 524287 = true := by
  decide +kernel

theorem d56788 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56788 y56788 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d57326 C) _ _ _ _ (by norm_num) c56788

def x57870 : List ℕ := x57326.tail
def y57870 : List ℕ := 524287 :: y56788.tail

set_option maxHeartbeats 0 in
theorem c57870 : searchAt [] x57870 y57870 524281 = true := by
  decide +kernel

theorem d57870 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57870 y57870 524281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c57870

def x56739 : List ℕ := x57870.tail
def y56739 : List ℕ := y57326.drop 6

set_option maxHeartbeats 0 in
theorem c56739 : searchAt [(x56788, y56788, 524287), (x57870, y57870, 524281)] x56739 y56739 105457 = true := by
  decide +kernel

theorem d56739 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56739 y56739 105457 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d56788 C | exact d57870 C) _ _ _ _ (by norm_num) c56739

def x59957 : List ℕ := [1048447, 524287, 210943, 131071, 75181, 37591, 35227] ++ x56739.tail
def y59957 : List ℕ := [262111, 26161, 16381, 13183] ++ y56788.drop 6

set_option maxHeartbeats 0 in
theorem c59957 : searchAt [] x59957 y59957 1048447 = true := by
  decide +kernel

theorem d59957 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59957 y59957 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c59957

def x59580 : List ℕ := x59957.drop 2
def y59580 : List ℕ := y59957.tail

set_option maxHeartbeats 0 in
theorem c59580 : searchAt [(x59957, y59957, 1048447)] x59580 y59580 210943 = true := by
  decide +kernel

theorem d59580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59580 y59580 210943 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d59957 C) _ _ _ _ (by norm_num) c59580

def x60656 : List ℕ := [524287, 524221, 262111] ++ x59580.tail
def y60656 : List ℕ := 210943 :: y59580

set_option maxHeartbeats 0 in
theorem c60656 : searchAt [] x60656 y60656 524287 = true := by
  decide +kernel

theorem d60656 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60656 y60656 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c60656

def x60652 : List ℕ := x59580.tail
def y60652 : List ℕ := y60656

set_option maxHeartbeats 0 in
theorem c60652 : searchAt [(x60656, y60656, 524287)] x60652 y60652 131071 = true := by
  decide +kernel

theorem d60652 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60652 y60652 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d60656 C) _ _ _ _ (by norm_num) c60652

def x59574 : List ℕ := x56739.tail
def y59574 : List ℕ := y59580

set_option maxHeartbeats 0 in
theorem c59574 : searchAt [(x59580, y59580, 210943), (x60652, y60652, 131071)] x59574 y59574 35225 = true := by
  decide +kernel

theorem d59574 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59574 y59574 35225 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d59580 C | exact d60652 C) _ _ _ _ (by norm_num) c59574

def x59045 : List ℕ := x59574
def y59045 : List ℕ := y59957.drop 3

set_option maxHeartbeats 0 in
theorem c59045 : searchAt [(x59574, y59574, 35225)] x59045 y59045 8807 = true := by
  decide +kernel

theorem d59045 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59045 y59045 8807 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d59574 C) _ _ _ _ (by norm_num) c59045

def x63191 : List ℕ := [131071, 11743, 9397] ++ x59574.tail
def y63191 : List ℕ := [2419057, 1935781, 1048447, 786431, 566911, 563663, 528383, 524287, 262111, 225527, 210943, 196583, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807] ++ y56788.drop 7

set_option maxHeartbeats 0 in
theorem c63191 : searchAt [] x63191 y63191 2097121 = true := by
  decide +kernel

theorem d63191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63191 y63191 2097121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c63191

def x62556 : List ℕ := x63191
def y62556 : List ℕ := y63191.drop 2

set_option maxHeartbeats 0 in
theorem c62556 : searchAt [(x63191, y63191, 2097121)] x62556 y62556 1048561 = true := by
  decide +kernel

theorem d62556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62556 y62556 1048561 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d63191 C) _ _ _ _ (by norm_num) c62556

def x63993 : List ℕ := [524287, 210943] ++ x63191.tail
def y63993 : List ℕ := [563663, 528383, 262111, 225527, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807] ++ y56788.drop 7

set_option maxHeartbeats 0 in
theorem c63993 : searchAt [] x63993 y63993 524287 = true := by
  decide +kernel

theorem d63993 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63993 y63993 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c63993

def x65446 : List ℕ := 262111 :: x63191.tail
def y65446 : List ℕ := [524221, 225527, 210943] ++ y63993.drop 4

set_option maxHeartbeats 0 in
theorem c65446 : searchAt [] x65446 y65446 524221 = true := by
  decide +kernel

theorem d65446 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65446 y65446 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c65446

def x65969 : List ℕ := 524287 :: x63191.tail
def y65969 : List ℕ := 262111 :: y65446.tail

set_option maxHeartbeats 0 in
theorem c65969 : searchAt [] x65969 y65969 524287 = true := by
  decide +kernel

theorem d65969 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65969 y65969 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c65969

def x64954 : List ℕ := x63191.tail
def y64954 : List ℕ := y65446.tail

set_option maxHeartbeats 0 in
theorem c64954 : searchAt [(x65446, y65446, 524221), (x65969, y65969, 524287)] x64954 y64954 187873 = true := by
  decide +kernel

theorem d64954 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64954 y64954 187873 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d65446 C | exact d65969 C) _ _ _ _ (by norm_num) c64954

def x63754 : List ℕ := x64954
def y63754 : List ℕ := y63993.drop 5

set_option maxHeartbeats 0 in
theorem c63754 : searchAt [(x63993, y63993, 524287), (x64954, y64954, 187873)] x63754 y63754 187873 = true := by
  decide +kernel

theorem d63754 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63754 y63754 187873 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d63993 C | exact d64954 C) _ _ _ _ (by norm_num) c63754

def x67920 : List ℕ := [504991, 262111, 131071, 13183] ++ x64954.tail
def y67920 : List ℕ := [316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807] ++ y56788.drop 7

set_option maxHeartbeats 0 in
theorem c67920 : searchAt [] x67920 y67920 504991 = true := by
  decide +kernel

theorem d67920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67920 y67920 504991 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c67920

def x68930 : List ℕ := [524287, 524221] ++ x67920.tail
def y68930 : List ℕ := [757487, 528383, 504991] ++ y67920

set_option maxHeartbeats 0 in
theorem c68930 : searchAt [] x68930 y68930 524287 = true := by
  decide +kernel

theorem d68930 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68930 y68930 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c68930

def x68533 : List ℕ := x67920.tail
def y68533 : List ℕ := y68930.drop 2

set_option maxHeartbeats 0 in
theorem c68533 : searchAt [(x68930, y68930, 524287)] x68533 y68533 524221 = true := by
  decide +kernel

theorem d68533 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68533 y68533 524221 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d68930 C) _ _ _ _ (by norm_num) c68533

def x70164 : List ℕ := x68533.tail
def y70164 : List ℕ := 262111 :: y67920.tail

set_option maxHeartbeats 0 in
theorem c70164 : searchAt [] x70164 y70164 262141 = true := by
  decide +kernel

theorem d70164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70164 y70164 262141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c70164

def x67147 : List ℕ := x70164
def y67147 : List ℕ := y67920.drop 2

set_option maxHeartbeats 0 in
theorem c67147 : searchAt [(x67920, y67920, 504991), (x68533, y68533, 524221), (x70164, y70164, 262141)] x67147 y67147 131071 = true := by
  decide +kernel

theorem d67147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67147 y67147 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d67920 C | exact d68533 C | exact d70164 C) _ _ _ _ (by norm_num) c67147

def x70931 : List ℕ := x70164.tail
def y70931 : List ℕ := 131071 :: y67147.tail

set_option maxHeartbeats 0 in
theorem c70931 : searchAt [] x70931 y70931 105457 = true := by
  decide +kernel

theorem d70931 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70931 y70931 105457 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c70931

def x71716 : List ℕ := 16381 :: x64954.tail
def y71716 : List ℕ := [39551, 33023, 26573, 18793, 13183] ++ y67920.drop 7

set_option maxHeartbeats 0 in
theorem c71716 : searchAt [] x71716 y71716 32761 = true := by
  decide +kernel

theorem d71716 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71716 y71716 32761 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c71716

def x72382 : List ℕ := [2113471, 524287, 131071, 33023, 18793] ++ x64954.tail
def y72382 : List ℕ := [16907767, 16777183, 6749383, 4194271, 1209631, 1048573, 1048447, 262111, 210943, 150343, 26573, 16381] ++ y71716.drop 4

set_option maxHeartbeats 0 in
theorem c72382 : searchAt [] x72382 y72382 33815521 = true := by
  decide +kernel

theorem d72382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72382 y72382 33815521 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c72382

def x73901 : List ℕ := [524287, 150343] ++ x72382.drop 3
def y73901 : List ℕ := [1048573, 1048447, 262111, 210943, 131071, 26573, 16381] ++ y71716.drop 4

set_option maxHeartbeats 0 in
theorem c73901 : searchAt [] x73901 y73901 1048573 = true := by
  decide +kernel

theorem d73901 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73901 y73901 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c73901

def x73610 : List ℕ := x73901.tail
def y73610 : List ℕ := y73901.drop 2

set_option maxHeartbeats 0 in
theorem c73610 : searchAt [(x73901, y73901, 1048573)] x73610 y73610 300685 = true := by
  decide +kernel

theorem d73610 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73610 y73610 300685 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d73901 C) _ _ _ _ (by norm_num) c73610

def x72351 : List ℕ := x73610.tail
def y72351 : List ℕ := y73901.drop 5

set_option maxHeartbeats 0 in
theorem c72351 : searchAt [(x72382, y72382, 33815521), (x73610, y73610, 300685)] x72351 y72351 66045 = true := by
  decide +kernel

theorem d72351 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72351 y72351 66045 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d72382 C | exact d73610 C) _ _ _ _ (by norm_num) c72351

def x75120 : List ℕ := 39551 :: x72351.tail
def y75120 : List ℕ := 33023 :: y72351

set_option maxHeartbeats 0 in
theorem c75120 : searchAt [] x75120 y75120 79101 = true := by
  decide +kernel

theorem d75120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75120 y75120 79101 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c75120

def x76116 : List ℕ := [150343, 131071, 53147] ++ x72351.tail
def y76116 : List ℕ := [212587, 39551] ++ y75120

set_option maxHeartbeats 0 in
theorem c76116 : searchAt [] x76116 y76116 150343 = true := by
  decide +kernel

theorem d76116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76116 y76116 150343 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c76116

def x75978 : List ℕ := x76116.drop 2
def y75978 : List ℕ := y76116.tail

set_option maxHeartbeats 0 in
theorem c75978 : searchAt [(x76116, y76116, 150343)] x75978 y75978 106293 = true := by
  decide +kernel

theorem d75978 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75978 y75978 106293 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d76116 C) _ _ _ _ (by norm_num) c75978

def x77190 : List ℕ := [150343, 131071, 66047] ++ x72351.tail
def y77190 : List ℕ := 53147 :: y75978

set_option maxHeartbeats 0 in
theorem c77190 : searchAt [] x77190 y77190 150343 = true := by
  decide +kernel

theorem d77190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77190 y77190 150343 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c77190

def x78201 : List ℕ := 79103 :: x72351.tail
def y78201 : List ℕ := 66047 :: y77190

set_option maxHeartbeats 0 in
theorem c78201 : searchAt [] x78201 y78201 79103 = true := by
  decide +kernel

theorem d78201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78201 y78201 79103 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c78201

def x79034 : List ℕ := [150343, 131071] ++ x72351.tail
def y79034 : List ℕ := [196583, 112757, 79103] ++ y78201

set_option maxHeartbeats 0 in
theorem c79034 : searchAt [] x79034 y79034 150343 = true := by
  decide +kernel

theorem d79034 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79034 y79034 150343 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c79034

def x78967 : List ℕ := x72351.tail
def y78967 : List ℕ := y79034.tail

set_option maxHeartbeats 0 in
theorem c78967 : searchAt [(x79034, y79034, 150343)] x78967 y78967 75169 = true := by
  decide +kernel

theorem d78967 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78967 y78967 75169 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d79034 C) _ _ _ _ (by norm_num) c78967

def x77187 : List ℕ := x78967
def y77187 : List ℕ := y77190

set_option maxHeartbeats 0 in
theorem c77187 : searchAt [(x77190, y77190, 150343), (x78201, y78201, 79103), (x78967, y78967, 75169)] x77187 y77187 37585 = true := by
  decide +kernel

theorem d77187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77187 y77187 37585 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d77190 C | exact d78201 C | exact d78967 C) _ _ _ _ (by norm_num) c77187

def x66694 : List ℕ := x64954.tail
def y66694 : List ℕ := y67920.drop 7

set_option maxHeartbeats 0 in
theorem c66694 : searchAt [(x67147, y67147, 131071), (x70931, y70931, 105457), (x71716, y71716, 32761), (x72351, y72351, 66045), (x75120, y75120, 79101), (x75978, y75978, 106293), (x77187, y77187, 37585)] x66694 y66694 9397 = true := by
  decide +kernel

theorem d66694 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66694 y66694 9397 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d67147 C | exact d70931 C | exact d71716 C | exact d72351 C | exact d75120 C | exact d75978 C | exact d77187 C) _ _ _ _ (by norm_num) c66694

def x81154 : List ℕ := [4194271, 524287, 262111, 131071, 11743, 9887] ++ x59574.tail
def y81154 : List ℕ := [16158367, 11184127, 10124287, 1700563, 1048573, 699007, 524221, 404113, 37591, 16381, 9397] ++ y67147.drop 7

set_option maxHeartbeats 0 in
theorem c81154 : searchAt [] x81154 y81154 16777081 = true := by
  decide +kernel

theorem d81154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81154 y81154 16777081 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c81154

def x80988 : List ℕ := x81154.tail
def y80988 : List ℕ := y81154.drop 3

set_option maxHeartbeats 0 in
theorem c80988 : searchAt [(x81154, y81154, 16777081)] x80988 y80988 2097145 = true := by
  decide +kernel

theorem d80988 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80988 y80988 2097145 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d81154 C) _ _ _ _ (by norm_num) c80988

def x82276 : List ℕ := x81154.drop 3
def y82276 : List ℕ := 262111 :: y81154.drop 8

set_option maxHeartbeats 0 in
theorem c82276 : searchAt [] x82276 y82276 262141 = true := by
  decide +kernel

theorem d82276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82276 y82276 262141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c82276

def x80686 : List ℕ := x82276.tail
def y80686 : List ℕ := y82276.tail

set_option maxHeartbeats 0 in
theorem c80686 : searchAt [(x80988, y80988, 2097145), (x82276, y82276, 262141)] x80686 y80686 93937 = true := by
  decide +kernel

theorem d80686 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80686 y80686 93937 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d80988 C | exact d82276 C) _ _ _ _ (by norm_num) c80686

def x83060 : List ℕ := [524287, 131071, 37591, 16381] ++ x80686.tail
def y83060 : List ℕ := [504991, 75181, 11743] ++ y80988.drop 7

set_option maxHeartbeats 0 in
theorem c83060 : searchAt [] x83060 y83060 1048573 = true := by
  decide +kernel

theorem d83060 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83060 y83060 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c83060

def x83811 : List ℕ := [131071, 33023, 13183, 11743] ++ x59574.tail
def y83811 : List ℕ := [524287, 262111, 37591, 16381, 14207, 9887] ++ y80988.drop 7

set_option maxHeartbeats 0 in
theorem c83811 : searchAt [] x83811 y83811 524281 = true := by
  decide +kernel

theorem d83811 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83811 y83811 524281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c83811

def x84441 : List ℕ := x83811.tail
def y84441 : List ℕ := 131071 :: y83811.drop 2

set_option maxHeartbeats 0 in
theorem c84441 : searchAt [] x84441 y84441 132089 = true := by
  decide +kernel

theorem d84441 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84441 y84441 132089 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c84441

def x85850 : List ℕ := [786431, 524287, 131071, 37591] ++ x84441.tail
def y85850 : List ℕ := [563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023] ++ y83811.drop 3

set_option maxHeartbeats 0 in
theorem c85850 : searchAt [] x85850 y85850 786431 = true := by
  decide +kernel

theorem d85850 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85850 y85850 786431 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c85850

def x86395 : List ℕ := [2096893, 1048573, 1048447] ++ x85850.tail
def y86395 : List ℕ := [3401213, 786431] ++ y85850

set_option maxHeartbeats 0 in
theorem c86395 : searchAt [] x86395 y86395 4193785 = true := by
  decide +kernel

theorem d86395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86395 y86395 4193785 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c86395

def x87598 : List ℕ := x86395.drop 2
def y87598 : List ℕ := 1048573 :: y86395.tail

set_option maxHeartbeats 0 in
theorem c87598 : searchAt [] x87598 y87598 2096893 = true := by
  decide +kernel

theorem d87598 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87598 y87598 2096893 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c87598

def x86373 : List ℕ := x85850.tail
def y86373 : List ℕ := y86395.tail

set_option maxHeartbeats 0 in
theorem c86373 : searchAt [(x86395, y86395, 4193785), (x87598, y87598, 2096893)] x86373 y86373 524287 = true := by
  decide +kernel

theorem d86373 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86373 y86373 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d86395 C | exact d87598 C) _ _ _ _ (by norm_num) c86373

def x85370 : List ℕ := x86373.tail
def y85370 : List ℕ := y85850.drop 2

set_option maxHeartbeats 0 in
theorem c85370 : searchAt [(x85850, y85850, 786431), (x86373, y86373, 524287)] x85370 y85370 524281 = true := by
  decide +kernel

theorem d85370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85370 y85370 524281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d85850 C | exact d86373 C) _ _ _ _ (by norm_num) c85370

def x85004 : List ℕ := x85370.tail
def y85004 : List ℕ := y85850.drop 5

set_option maxHeartbeats 0 in
theorem c85004 : searchAt [(x85370, y85370, 524281)] x85004 y85004 75181 = true := by
  decide +kernel

theorem d85004 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85004 y85004 75181 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d85370 C) _ _ _ _ (by norm_num) c85004

def x90338 : List ℕ := x84441.tail
def y90338 : List ℕ := [131063, 76367, 70457, 66047, 48767, 38183, 37591] ++ y85850.drop 8

set_option maxHeartbeats 0 in
theorem c90338 : searchAt [] x90338 y90338 105457 = true := by
  decide +kernel

theorem d90338 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90338 y90338 105457 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c90338

def x89734 : List ℕ := x90338
def y89734 : List ℕ := y90338.drop 4

set_option maxHeartbeats 0 in
theorem c89734 : searchAt [(x90338, y90338, 105457)] x89734 y89734 52729 = true := by
  decide +kernel

theorem d89734 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89734 y89734 52729 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d90338 C) _ _ _ _ (by norm_num) c89734

def x89146 : List ℕ := x90338
def y89146 : List ℕ := y90338.drop 6

set_option maxHeartbeats 0 in
theorem c89146 : searchAt [(x89734, y89734, 52729)] x89146 y89146 26365 = true := by
  decide +kernel

theorem d89146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89146 y89146 26365 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d89734 C) _ _ _ _ (by norm_num) c89146

def x90906 : List ℕ := 14207 :: x90338.tail
def y90906 : List ℕ := [16381, 13183] ++ y83811.drop 5

set_option maxHeartbeats 0 in
theorem c90906 : searchAt [] x90906 y90906 14207 = true := by
  decide +kernel

theorem d90906 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90906 y90906 14207 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c90906

def x92583 : List ℕ := [70457, 37591, 16381] ++ x90338.tail
def y92583 : List ℕ := [75181, 66047, 53147, 39551, 33023, 26573, 26161, 14207] ++ y90906.tail

set_option maxHeartbeats 0 in
theorem c92583 : searchAt [] x92583 y92583 70457 = true := by
  decide +kernel

theorem d92583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92583 y92583 70457 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c92583

def x93393 : List ℕ := [210943, 131071, 75181] ++ x92583.tail
def y93393 : List ℕ := [786431, 563663, 528383, 524287, 393143, 79103, 70457] ++ y92583.tail

set_option maxHeartbeats 0 in
theorem c93393 : searchAt [] x93393 y93393 843769 = true := by
  decide +kernel

theorem d93393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93393 y93393 843769 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c93393

def x94116 : List ℕ := [524287, 393143] ++ x93393.tail
def y94116 : List ℕ := [566911, 210943] ++ y93393.drop 5

set_option maxHeartbeats 0 in
theorem c94116 : searchAt [] x94116 y94116 1048573 = true := by
  decide +kernel

theorem d94116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94116 y94116 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c94116

def x95537 : List ℕ := [2405791, 566911, 563663, 524287] ++ x93393.tail
def y95537 : List ℕ := [4194271, 1048573, 528383, 393143] ++ y94116.tail

set_option maxHeartbeats 0 in
theorem c95537 : searchAt [] x95537 y95537 4811581 = true := by
  decide +kernel

theorem d95537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95537 y95537 4811581 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c95537

def x96269 : List ℕ := x95537.drop 3
def y96269 : List ℕ := 563663 :: y95537.drop 2

set_option maxHeartbeats 0 in
theorem c96269 : searchAt [] x96269 y96269 524287 = true := by
  decide +kernel

theorem d96269 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96269 y96269 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c96269

def x94792 : List ℕ := x96269
def y94792 : List ℕ := y95537.drop 3

set_option maxHeartbeats 0 in
theorem c94792 : searchAt [(x95537, y95537, 4811581), (x96269, y96269, 524287)] x94792 y94792 524287 = true := by
  decide +kernel

theorem d94792 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94792 y94792 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d95537 C | exact d96269 C) _ _ _ _ (by norm_num) c94792

def x93259 : List ℕ := x93393.drop 2
def y93259 : List ℕ := y93393.drop 5

set_option maxHeartbeats 0 in
theorem c93259 : searchAt [(x93393, y93393, 843769), (x94116, y94116, 1048573), (x94792, y94792, 524287)] x93259 y93259 75181 = true := by
  decide +kernel

theorem d93259 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93259 y93259 75181 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d93393 C | exact d94116 C | exact d94792 C) _ _ _ _ (by norm_num) c93259

def x92458 : List ℕ := x92583.tail
def y92458 : List ℕ := y92583.drop 2

set_option maxHeartbeats 0 in
theorem c92458 : searchAt [(x92583, y92583, 70457), (x93259, y93259, 75181)] x92458 y92458 37591 = true := by
  decide +kernel

theorem d92458 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92458 y92458 37591 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d92583 C | exact d93259 C) _ _ _ _ (by norm_num) c92458

def x97940 : List ℕ := x92458.tail
def y97940 : List ℕ := [39551, 38183, 37591] ++ y92583.drop 4

set_option maxHeartbeats 0 in
theorem c97940 : searchAt [] x97940 y97940 32761 = true := by
  decide +kernel

theorem d97940 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97940 y97940 32761 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c97940

def x91753 : List ℕ := x97940
def y91753 : List ℕ := y92583.drop 7

set_option maxHeartbeats 0 in
theorem c91753 : searchAt [(x92458, y92458, 37591), (x97940, y97940, 32761)] x91753 y91753 16381 = true := by
  decide +kernel

theorem d91753 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91753 y91753 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d92458 C | exact d97940 C) _ _ _ _ (by norm_num) c91753

def x98868 : List ℕ := x90338.tail
def y98868 : List ℕ := [26573, 26161, 16381] ++ y91753

set_option maxHeartbeats 0 in
theorem c98868 : searchAt [] x98868 y98868 23485 = true := by
  decide +kernel

theorem d98868 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98868 y98868 23485 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c98868

def x99663 : List ℕ := [37591, 16381, 13183] ++ x59574.tail
def y99663 : List ℕ := [33023, 14207, 11743] ++ y83811.drop 5

set_option maxHeartbeats 0 in
theorem c99663 : searchAt [] x99663 y99663 37591 = true := by
  decide +kernel

theorem d99663 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99663 y99663 37591 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c99663

def x99393 : List ℕ := x99663.drop 2
def y99393 : List ℕ := y99663.drop 2

set_option maxHeartbeats 0 in
theorem c99393 : searchAt [(x99663, y99663, 37591)] x99393 y99393 13183 = true := by
  decide +kernel

theorem d99393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99393 y99393 13183 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d99663 C) _ _ _ _ (by norm_num) c99393

def x100807 : List ℕ := [909247, 524287, 131071, 52321, 26161, 16381, 14207] ++ x59574.tail
def y100807 : List ℕ := [1674271, 1048573, 504991, 56827, 13183] ++ y99393

set_option maxHeartbeats 0 in
theorem c100807 : searchAt [] x100807 y100807 1818493 = true := by
  decide +kernel

theorem d100807 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100807 y100807 1818493 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c100807

def x101553 : List ℕ := 1048573 :: x100807.tail
def y101553 : List ℕ := [2019967, 1674271, 909247] ++ y100807.drop 2

set_option maxHeartbeats 0 in
theorem c101553 : searchAt [] x101553 y101553 2097145 = true := by
  decide +kernel

theorem d101553 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101553 y101553 2097145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c101553

def x101374 : List ℕ := x100807.tail
def y101374 : List ℕ := y101553.drop 2

set_option maxHeartbeats 0 in
theorem c101374 : searchAt [(x101553, y101553, 2097145)] x101374 y101374 524287 = true := by
  decide +kernel

theorem d101374 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101374 y101374 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d101553 C) _ _ _ _ (by norm_num) c101374

def x100635 : List ℕ := x100807.drop 4
def y100635 : List ℕ := 13183 :: y99393

set_option maxHeartbeats 0 in
theorem c100635 : searchAt [(x100807, y100807, 1818493), (x101374, y101374, 524287)] x100635 y100635 52321 = true := by
  decide +kernel

theorem d100635 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100635 y100635 52321 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d100807 C | exact d101374 C) _ _ _ _ (by norm_num) c100635

def x103079 : List ℕ := x59574.tail
def y103079 : List ℕ := 14207 :: y100635

set_option maxHeartbeats 0 in
theorem c103079 : searchAt [] x103079 y103079 16381 = true := by
  decide +kernel

theorem d103079 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103079 y103079 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c103079

def x83793 : List ℕ := x103079
def y83793 : List ℕ := y99393.tail

set_option maxHeartbeats 0 in
theorem c83793 : searchAt [(x83811, y83811, 524281), (x84441, y84441, 132089), (x85004, y85004, 75181), (x89146, y89146, 26365), (x90906, y90906, 14207), (x91753, y91753, 16381), (x98868, y98868, 23485), (x99393, y99393, 13183), (x100635, y100635, 52321), (x103079, y103079, 16381)] x83793 y83793 8191 = true := by
  decide +kernel

theorem d83793 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83793 y83793 8191 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d83811 C | exact d84441 C | exact d85004 C | exact d89146 C | exact d90906 C | exact d91753 C | exact d98868 C | exact d99393 C | exact d100635 C | exact d103079 C) _ _ _ _ (by norm_num) c83793

def x103797 : List ℕ := [35227, 18793, 9397, 8807] ++ x23570.tail
def y103797 : List ℕ := [13183, 8191] ++ y56788.drop 7

set_option maxHeartbeats 0 in
theorem c103797 : searchAt [] x103797 y103797 70453 = true := by
  decide +kernel

theorem d103797 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103797 y103797 70453 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c103797

def x104515 : List ℕ := 9397 :: x23570.tail
def y104515 : List ℕ := [9887, 8807] ++ y103797.tail

set_option maxHeartbeats 0 in
theorem c104515 : searchAt [] x104515 y104515 9397 = true := by
  decide +kernel

theorem d104515 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104515 y104515 9397 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c104515

def x103768 : List ℕ := x23570.tail
def y103768 : List ℕ := y103797.tail

set_option maxHeartbeats 0 in
theorem c103768 : searchAt [(x103797, y103797, 70453), (x104515, y104515, 9397)] x103768 y103768 8065 = true := by
  decide +kernel

theorem d103768 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103768 y103768 8065 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d103797 C | exact d104515 C) _ _ _ _ (by norm_num) c103768

def x42720 : List ℕ := x103768
def y42720 : List ℕ := y48967.tail

set_option maxHeartbeats 0 in
theorem c42720 : searchAt [(x42733, y42733, 52321), (x43927, y43927, 113641), (x45748, y45748, 131071), (x47966, y47966, 113641), (x48967, y48967, 11743), (x49686, y49686, 243841), (x51121, y51121, 16381), (x56151, y56151, 7621), (x56739, y56739, 105457), (x59045, y59045, 8807), (x62556, y62556, 1048561), (x63754, y63754, 187873), (x66694, y66694, 9397), (x80686, y80686, 93937), (x83060, y83060, 1048573), (x83793, y83793, 8191), (x103768, y103768, 8065)] x42720 y42720 4033 = true := by
  decide +kernel

theorem d42720 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42720 y42720 4033 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d42733 C | exact d43927 C | exact d45748 C | exact d47966 C | exact d48967 C | exact d49686 C | exact d51121 C | exact d56151 C | exact d56739 C | exact d59045 C | exact d62556 C | exact d63754 C | exact d66694 C | exact d80686 C | exact d83060 C | exact d83793 C | exact d103768 C) _ _ _ _ (by norm_num) c42720

def x105423 : List ℕ := x42720.tail
def y105423 : List ℕ := [127, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c105423 : searchAt [] x105423 y105423 103 = true := by
  decide +kernel

theorem d105423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105423 y105423 103 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c105423

def x23001 : List ℕ := x24.drop 2
def y23001 : List ℕ := y105423.tail

set_option maxHeartbeats 0 in
theorem c23001 : searchAt [(x23050, y23050, 12721), (x24196, y24196, 4127), (x25171, y25171, 6143), (x42720, y42720, 4033), (x105423, y105423, 103)] x23001 y23001 85 = true := by
  decide +kernel

theorem d23001 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23001 y23001 85 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d23050 C | exact d24196 C | exact d25171 C | exact d42720 C | exact d105423 C) _ _ _ _ (by norm_num) c23001

def x106478 : List ℕ := [733, 127, 103, 47] ++ x24.drop 3
def y106478 : List ℕ := [1033, 823, 751, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c106478 : searchAt [] x106478 y106478 1465 = true := by
  decide +kernel

theorem d106478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106478 y106478 1465 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c106478

def x107537 : List ℕ := [210943, 131071, 8191, 6007, 1627, 751] ++ x106478.tail
def y107537 : List ℕ := [26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c107537 : searchAt [] x107537 y107537 210943 = true := by
  decide +kernel

theorem d107537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107537 y107537 210943 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c107537

def x108584 : List ℕ := 262111 :: x107537.tail
def y108584 : List ℕ := [335161, 210943] ++ y107537

set_option maxHeartbeats 0 in
theorem c108584 : searchAt [] x108584 y108584 262111 = true := by
  decide +kernel

theorem d108584 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108584 y108584 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c108584

def x108298 : List ℕ := x107537.tail
def y108298 : List ℕ := y108584.tail

set_option maxHeartbeats 0 in
theorem c108298 : searchAt [(x108584, y108584, 262111)] x108298 y108298 131071 = true := by
  decide +kernel

theorem d108298 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108298 y108298 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d108584 C) _ _ _ _ (by norm_num) c108298

def x109641 : List ℕ := x108298.tail
def y109641 : List ℕ := 131071 :: y107537

set_option maxHeartbeats 0 in
theorem c109641 : searchAt [] x109641 y109641 131041 = true := by
  decide +kernel

theorem d109641 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109641 y109641 131041 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c109641

def x107521 : List ℕ := x107537.drop 4
def y107521 : List ℕ := y107537.drop 4

set_option maxHeartbeats 0 in
theorem c107521 : searchAt [(x107537, y107537, 210943), (x108298, y108298, 131071), (x109641, y109641, 131041)] x107521 y107521 3253 = true := by
  decide +kernel

theorem d107521 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107521 y107521 3253 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d107537 C | exact d108298 C | exact d109641 C) _ _ _ _ (by norm_num) c107521

def x107076 : List ℕ := x107521.tail
def y107076 : List ℕ := y107521.tail

set_option maxHeartbeats 0 in
theorem c107076 : searchAt [(x107521, y107521, 3253)] x107076 y107076 1501 = true := by
  decide +kernel

theorem d107076 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107076 y107076 1501 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d107521 C) _ _ _ _ (by norm_num) c107076

def x106467 : List ℕ := x106478.drop 2
def y106467 : List ℕ := y106478.drop 3

set_option maxHeartbeats 0 in
theorem c106467 : searchAt [(x106478, y106478, 1465), (x107076, y107076, 1501)] x106467 y106467 103 = true := by
  decide +kernel

theorem d106467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106467 y106467 103 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d106478 C | exact d107076 C) _ _ _ _ (by norm_num) c106467

def x112556 : List ℕ := [4194271, 131071, 16381, 8191, 523, 131, 127, 103, 73] ++ x24.drop 3
def y112556 : List ℕ := [17137663, 2125471, 1723807, 1209631, 962431, 524287, 372871, 240607, 210943, 149503, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c112556 : searchAt [] x112556 y112556 16777081 = true := by
  decide +kernel

theorem d112556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112556 y112556 16777081 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c112556

def x112214 : List ℕ := x112556.tail
def y112214 : List ℕ := y112556.tail

set_option maxHeartbeats 0 in
theorem c112214 : searchAt [(x112556, y112556, 16777081)] x112214 y112214 4194241 = true := by
  decide +kernel

theorem d112214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112214 y112214 4194241 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d112556 C) _ _ _ _ (by norm_num) c112214

def x113647 : List ℕ := x112214.tail
def y113647 : List ℕ := [149503, 131071, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c113647 : searchAt [] x113647 y113647 131041 = true := by
  decide +kernel

theorem d113647 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113647 y113647 131041 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c113647

def x114351 : List ℕ := [210943, 131071, 18541] ++ x113647.tail
def y114351 : List ℕ := [262111, 66943, 16381] ++ y113647.drop 6

set_option maxHeartbeats 0 in
theorem c114351 : searchAt [] x114351 y114351 421885 = true := by
  decide +kernel

theorem d114351 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114351 y114351 421885 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c114351

def x115493 : List ℕ := [524287, 262111] ++ x114351.tail
def y115493 : List ℕ := [1048573, 524221, 210943] ++ y114351.tail

set_option maxHeartbeats 0 in
theorem c115493 : searchAt [] x115493 y115493 1048573 = true := by
  decide +kernel

theorem d115493 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115493 y115493 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c115493

def x114901 : List ℕ := x115493.tail
def y114901 : List ℕ := y115493.drop 2

set_option maxHeartbeats 0 in
theorem c114901 : searchAt [(x115493, y115493, 1048573)] x114901 y114901 524221 = true := by
  decide +kernel

theorem d114901 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114901 y114901 524221 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d115493 C) _ _ _ _ (by norm_num) c114901

def x114346 : List ℕ := x114351.drop 2
def y114346 : List ℕ := y114351.tail

set_option maxHeartbeats 0 in
theorem c114346 : searchAt [(x114351, y114351, 421885), (x114901, y114901, 524221)] x114346 y114346 74161 = true := by
  decide +kernel

theorem d114346 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114346 y114346 74161 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d114351 C | exact d114901 C) _ _ _ _ (by norm_num) c114346

def x117427 : List ℕ := [1048447, 524287, 131071, 52321, 26161] ++ x113647.tail
def y117427 : List ℕ := [1048573, 262111, 149503, 66943, 18541] ++ y114346.tail

set_option maxHeartbeats 0 in
theorem c117427 : searchAt [] x117427 y117427 1048447 = true := by
  decide +kernel

theorem d117427 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117427 y117427 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c117427

def x116929 : List ℕ := x117427.drop 2
def y116929 : List ℕ := y117427.drop 2

set_option maxHeartbeats 0 in
theorem c116929 : searchAt [(x117427, y117427, 1048447)] x116929 y116929 131071 = true := by
  decide +kernel

theorem d116929 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116929 y116929 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d117427 C) _ _ _ _ (by norm_num) c116929

def x118470 : List ℕ := x117427.drop 4
def y118470 : List ℕ := 52321 :: y117427.drop 4

set_option maxHeartbeats 0 in
theorem c118470 : searchAt [] x118470 y118470 52321 = true := by
  decide +kernel

theorem d118470 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118470 y118470 52321 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c118470

def x116920 : List ℕ := x113647.tail
def y116920 : List ℕ := y118470.tail

set_option maxHeartbeats 0 in
theorem c116920 : searchAt [(x116929, y116929, 131071), (x118470, y118470, 52321)] x116920 y116920 16381 = true := by
  decide +kernel

theorem d116920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116920 y116920 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d116929 C | exact d118470 C) _ _ _ _ (by norm_num) c116920

def x119463 : List ℕ := x116920.tail
def y119463 : List ℕ := 8191 :: y114351.drop 6

set_option maxHeartbeats 0 in
theorem c119463 : searchAt [] x119463 y119463 8353 = true := by
  decide +kernel

theorem d119463 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119463 y119463 8353 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c119463

def x112159 : List ℕ := x112556.drop 6
def y112159 : List ℕ := y114351.drop 8

set_option maxHeartbeats 0 in
theorem c112159 : searchAt [(x112214, y112214, 4194241), (x113647, y113647, 131041), (x114346, y114346, 74161), (x116920, y116920, 16381), (x119463, y119463, 8353)] x112159 y112159 127 = true := by
  decide +kernel

theorem d112159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112159 y112159 127 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d112214 C | exact d113647 C | exact d114346 C | exact d116920 C | exact d119463 C) _ _ _ _ (by norm_num) c112159

def x106299 : List ℕ := x24.drop 3
def y106299 : List ℕ := [43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c106299 : searchAt [(x106467, y106467, 103), (x112159, y112159, 127)] x106299 y106299 37 = true := by
  decide +kernel

theorem d106299 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106299 y106299 37 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d106467 C | exact d112159 C) _ _ _ _ (by norm_num) c106299

def x121251 : List ℕ := [8191, 6007, 823, 751, 733, 607, 127, 103, 47, 43] ++ x24.drop 4
def y121251 : List ℕ := [1213, 151, 37, 5503, 3]

set_option maxHeartbeats 0 in
theorem c121251 : searchAt [] x121251 y121251 16381 = true := by
  decide +kernel

theorem d121251 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121251 y121251 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c121251

def x121234 : List ℕ := x121251.drop 8
def y121234 : List ℕ := [37, 5503, 3]

set_option maxHeartbeats 0 in
theorem c121234 : searchAt [(x121251, y121251, 16381)] x121234 y121234 93 = true := by
  decide +kernel

theorem d121234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121234 y121234 93 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d121251 C) _ _ _ _ (by norm_num) c121234

def x121231 : List ℕ := x24.drop 4
def y121231 : List ℕ := y121234

set_option maxHeartbeats 0 in
theorem c121231 : searchAt [(x121234, y121234, 93)] x121231 y121231 37 = true := by
  decide +kernel

theorem d121231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121231 y121231 37 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d121234 C) _ _ _ _ (by norm_num) c121231

def x5 : List ℕ := x24.drop 5
def y5 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c5 : searchAt [(x24, y24, 1025), (x2562, y2562, 383), (x23001, y23001, 85), (x106299, y106299, 37), (x121231, y121231, 37)] x5 y5 13 = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 13 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d24 C | exact d2562 C | exact d23001 C | exact d106299 C | exact d121231 C) _ _ _ _ (by norm_num) c5

def x3 : List ℕ := x5.drop 2
def y3 : List ℕ := y5

set_option maxHeartbeats 0 in
theorem c3 : searchAt [(x5, y5, 13)] x3 y3 7 = true := by
  decide +kernel

theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 7 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d5 C) _ _ _ _ (by norm_num) c3

def x0 : List ℕ := [23, 367, 31, 61]
def y0 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c0 : searchAt [(x3, y3, 7)] x0 y0 3 = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d3 C) _ _ _ _ (by norm_num) c0

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨63, fun n h hS he hodd c367 c5503 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h367P : 367 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, c367, hn0⟩⟩, by simp⟩
  have h5503P : 5503 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c5503 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h367P h5503P
  generalize padicValNat 2 n = m at E hm hodd
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hodd
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 367 h367P (by norm_num)
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 * 3 ^ 5 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 3 ^ 5) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h3m hd).mul_right _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (3 ^ 5) 3]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hm := hm }
  refine d0 C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [y0, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_odd_part2


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos1052_z3_e5_odd_part2.step_proof

private theorem reconstruct_upn {a e z : ℕ} {R : Finset ℕ}
    (ha : 1 ≤ a) (he : 2 ≤ e) (hzp : z.Prime) (hz2 : z ≠ 2)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (hbal : (1 + 2 ^ a) * (1 + z ^ e) * ∏ p ∈ R, (1 + p) = 2 * (2 ^ a * z ^ e * ∏ p ∈ R, p)) :
    let n := 2 ^ a * z ^ e * ∏ p ∈ R, p
    Erdos1052.IsUnitaryPerfect n ∧
    padicValNat 2 n = a ∧
    n.factorization z = e ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    (∀ p : ℕ, p.Prime → (p ∣ n ↔ p = 2 ∨ p = z ∨ p ∈ R)) := by
  classical
  set n := 2 ^ a * z ^ e * ∏ p ∈ R, p
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hze0 : z ^ e ≠ 0 := pow_ne_zero e hzp.ne_zero
  have hR0 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
  have hn0 : n ≠ 0 := mul_ne_zero (mul_ne_zero h2a0 hze0) hR0
  have n_fac : ∀ q : ℕ, n.factorization q =
      if q = 2 then a else if q = z then e else if q ∈ R then 1 else 0 := by
    intro q
    dsimp [n]
    rw [Nat.factorization_mul (mul_ne_zero h2a0 hze0) hR0,
        Nat.factorization_mul h2a0 hze0,
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hzp,
        Nat.factorization_prod (fun p hp => (hR p hp).1.ne_zero),
        Finsupp.finsetSum_apply]
    have hsum : ∑ p ∈ R, p.factorization q = if q ∈ R then 1 else 0 := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(hR p hp).1.factorization, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' R q (fun _ => 1)
    rw [hsum, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hq2 : q = 2
    · subst hq2
      have h2R : (2 : ℕ) ∉ R := fun h => (hR 2 h).2.1 rfl
      simp [hz2, h2R]
    · by_cases hqz : q = z
      · subst hqz
        have hqR : q ∉ R := fun h => (hR q h).2.2 rfl
        simp [hq2, Ne.symm hq2, hqR]
      · simp [hq2, hqz, Ne.symm hq2, Ne.symm hqz]
  have n_pf : n.primeFactors = insert 2 (insert z R) := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, n_fac]
    by_cases hq2 : q = 2
    · subst hq2; simp; omega
    · by_cases hqz : q = z
      · subst hqz; simp [hq2]; omega
      · by_cases hqR : q ∈ R <;> simp [hq2, hqz, hqR]
  have h2_notin : (2 : ℕ) ∉ insert z R := by
    simp only [Finset.mem_insert]
    rintro (h | h)
    · exact hz2 h.symm
    · exact (hR 2 h).2.1 rfl
  have hz_notin : z ∉ R := fun h => (hR z h).2.2 rfl
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ a) * (1 + z ^ e) * ∏ p ∈ R, (1 + p) := by
    rw [n_pf, Finset.prod_insert h2_notin, Finset.prod_insert hz_notin]
    have e2 : n.factorization 2 = a := by rw [n_fac]; simp
    have ez : n.factorization z = e := by rw [n_fac]; simp [hz2]
    have eR : ∏ p ∈ R, (1 + p ^ n.factorization p) = ∏ p ∈ R, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ep : n.factorization p = 1 := by
        rw [n_fac]; simp [(hR p hp).2.1, (hR p hp).2.2, hp]
      rw [ep, pow_one]
    rw [e2, ez, eR, mul_assoc]
  have hupn : Erdos1052.IsUnitaryPerfect n := by
    have hs1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn0
    have hs2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0
    rw [hs2, hprod_eq] at hs1
    refine ⟨?_, Nat.pos_of_ne_zero hn0⟩
    omega
  have hpad : padicValNat 2 n = a := by
    rw [← Nat.factorization_def n Nat.prime_two, n_fac]; simp
  have hfz : n.factorization z = e := by
    rw [n_fac]; simp [hz2]
  have honly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z := by
    intro p
    constructor
    · rintro ⟨hpp, hp2, hp2n⟩
      have hle2 := (hpp.pow_dvd_iff_le_factorization hn0).mp hp2n
      rw [n_fac] at hle2
      by_cases hpz : p = z
      · exact hpz
      · by_cases hpR : p ∈ R <;> simp [hp2, hpz, hpR] at hle2
    · rintro rfl
      refine ⟨hzp, hz2, (hzp.pow_dvd_iff_le_factorization hn0).mpr ?_⟩
      rw [hfz]; exact he
  have hdvd_iff : ∀ p : ℕ, p.Prime → (p ∣ n ↔ p = 2 ∨ p = z ∨ p ∈ R) := by
    intro p hpp
    have : p ∣ n ↔ p ∈ n.primeFactors := by
      simp [Nat.mem_primeFactors, hpp, hn0]
    rw [this, n_pf, Finset.mem_insert, Finset.mem_insert]
  exact ⟨hupn, hpad, hfz, honly, hdvd_iff⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem f2825_ok :
    let F : Finset ℕ := {5, 7, 11, 13, 19, 23, 31, 61, 367}
    (∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
    (∏ p ∈ F, (1 + p)) = 2826059120640 ∧
    (∏ p ∈ F, p) = 1517899828445 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H3 := by
  classical
  obtain ⟨A, hA⟩ := anc_solved
  refine ⟨A, ?_⟩
  intro b U _ hconj 
  obtain ⟨hU, _, hb2, _, hE⟩ := hconj
  let F : Finset ℕ := {5, 7, 11, 13, 19, 23, 31, 61, 367}
  let R : Finset ℕ := U ∪ F
  obtain ⟨hF, hp1, hp0⟩ := f2825_ok
  have hdisj : Disjoint U F := Finset.disjoint_left.mpr fun q hqU hqF => by
    have hnot := (hU q hqU).2
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hqF hnot
    rcases hqF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnot
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpU | hpF
    · obtain ⟨hpp, hnot⟩ := hU p hpU
      exact ⟨hpp, fun e => hnot (by subst e; simp), fun e => hnot (by subst e; simp)⟩
    · exact hF p hpF
  have hbal : (1 + 2 ^ (23 + b)) * (1 + 3 ^ 5) * ∏ p ∈ R, (1 + p) =
      2 * (2 ^ (23 + b) * 3 ^ 5 * ∏ p ∈ R, p) := by
    rw [Finset.prod_union hdisj, Finset.prod_union hdisj, hp1, hp0]
    have hc : ∏ p ∈ U, (1 + p) = ∏ q ∈ U, (q + 1) := Finset.prod_congr rfl fun q _ => Nat.add_comm 1 q
    rw [hc]
    have hm := congrArg (· * 41100885) hE
    change ((2 ^ (23 + b) + 1) * ∏ q ∈ U, (q + 1)) * 41100885 =
      (2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q) * 41100885 at hm
    rw [pow_add 2 23 b] at hm ⊢
    linarith
  obtain ⟨hupn, hpad, hfz, honly, hdvd⟩ :=
    reconstruct_upn (a := 23 + b) (e := 5) (z := 3) (R := R)
      (by omega) (by decide) Nat.prime_three (by decide) hR hbal
  have h367 : 367 ∣ 2 ^ (23 + b) * 3 ^ 5 * ∏ p ∈ R, p :=
    (hdvd 367 (by norm_num)).mpr (Or.inr (Or.inr (Finset.mem_union_right U (by decide))))
  have hno5503 : ¬ 5503 ∣ 2 ^ (23 + b) * 3 ^ 5 * ∏ p ∈ R, p := by
    rw [hdvd 5503 (by norm_num)]
    rintro (h | h | h)
    · norm_num at h
    · norm_num at h
    · rcases Finset.mem_union.mp h with hU5 | hF5
      · exact (hU 5503 hU5).2 (by simp)
      · revert hF5; decide
  have hle := hA _ hupn honly hfz (by rw [hpad]; omega) h367 hno5503
  rw [hpad] at hle
  omega
