import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1

Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1`: unitary perfect numbers
`n = 2 ^ a * 3 ^ 5 * (simple odd primes)` with `a` odd, `367 ∣ n` and `5503 ∣ n`, have `a ≤ 63`.

Credit: @aroth01. The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...)
are those of reduction `...R1.H2.R1.H1.R1`.

Setting. `P` is the set of simple odd primes (3 is not one of them). `61 ∣ 1 + 3 ^ 5` is a simple prime that
divides no `p + 1`, and `31` divides only `61 + 1`. Every simple prime `p` has `p + 1 = 2 ^ i * 3 ^ j * d` with `d` a
product of distinct simple primes, each dividing only this `p + 1`. Ledger: `3 ∣ 2 ^ a + 1` because `a` is odd, so
`3 ^ 5` does not divide the product of the `p + 1`. Balance: the product of the `1 + 1 / p` times
`(1 + 1 / 2 ^ a) * (244 / 243)` is `2`.

Proof. A search over statements `St P X Y N`: the members of the list `X` are simple primes, those of `Y` are
not, and every simple prime below `N` is in `X`.
* `cand_mem` / `extend`: a simple prime `p` of the window `[N, 2 * N - 1)` outside `X` has all the odd prime factors
  of `p + 1` below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of the finitely
  many candidates `2 ^ i * 3 ^ j * d - 1`; and it is not `dead` (a candidate is dead when it is in `X` or `Y` or
  fails a small-factor or Fermat test, which a prime passes).
* `up_kill`: the weight of `X` alone is at least `2`.
* `low_kill`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `3 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (opens + ledger) * (N + 1) / (N - 3)`, which is too small.
* `search` runs this as a program: it splits on the least live candidate `y` (with `y` the closure moves to `y`,
  without it the search stays in the window), and `sound` proves that `search ... = true` refutes the state.
The kernel evaluates the search (`decide +kernel`). To keep each evaluation small the search is cut into 66
pieces (Section 7): a piece stops at the states (`holes`) where other pieces start. The cut was computed by a
script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3_e5_odd_part1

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
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).

private def tail29 : List ℕ := [91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 1523, 887, 823, 761, 733, 617, 443, 383, 191, 73, 47, 3]

def x62434 : List ℕ := [155383, 131071, 19423, 8191, 823, 751, 733, 607, 127, 103, 47, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y62434 : List ℕ := [16381, 6007, 1213, 151, 37, 3]

set_option maxHeartbeats 0 in
theorem c62434 : search []
    100000 x62434 y62434 155383 (opens x62434) (succProd x62434) x62434.prod (cands x62434 155383) = true := by
  decide +kernel

theorem d62434 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62434 y62434 155383 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c62434

def x62098 : List ℕ := [8191, 823, 751, 733, 607, 127, 103, 47, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y62098 : List ℕ := [6007, 1213, 151, 37, 3]

set_option maxHeartbeats 0 in
theorem c62098 : search [(x62434, y62434, 155383)]
    100000 x62098 y62098 16381 (opens x62098) (succProd x62098) x62098.prod (cands x62098 16381) = true := by
  decide +kernel

theorem d62098 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62098 y62098 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d62434 C) _ _ _ _ (by norm_num) c62098

def x62044 : List ℕ := [19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y62044 : List ℕ := [37, 3]

set_option maxHeartbeats 0 in
theorem c62044 : search [(x62098, y62098, 16381)]
    100000 x62044 y62044 37 (opens x62044) (succProd x62044) x62044.prod (cands x62044 37) = true := by
  decide +kernel

theorem d62044 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62044 y62044 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d62098 C) _ _ _ _ (by norm_num) c62044

def x59146 : List ℕ := [131071, 75181, 37591, 11743, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y59146 : List ℕ := [132071, 79103, 70457, 39551, 26161, 14207, 13183, 9887, 9397, 8807, 8191, 7621, 7103,
    6143, 4943, 1523, 887, 823, 761, 733, 617, 443, 383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c59146 : search []
    100000 x59146 y59146 131071 (opens x59146) (succProd x59146) x59146.prod (cands x59146 131071) = true := by
  decide +kernel

theorem d59146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59146 y59146 131071 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c59146

def x58478 : List ℕ := [37591, 11743, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y58478 : List ℕ := [39551, 26161, 14207, 13183, 9887, 9397, 8807, 8191, 7621, 7103, 6143, 4943, 1523,
    887, 823, 761, 733, 617, 443, 383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c58478 : search [(x59146, y59146, 131071)]
    100000 x58478 y58478 37591 (opens x58478) (succProd x58478) x58478.prod (cands x58478 37591) = true := by
  decide +kernel

theorem d58478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58478 y58478 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d59146 C) _ _ _ _ (by norm_num) c58478

def x58098 : List ℕ := [127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y58098 : List ℕ := [9887, 9397, 8807, 8191, 7621, 7103, 6143, 4943, 1523, 887, 823, 761, 733, 617, 443,
    383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c58098 : search [(x58478, y58478, 37591)]
    100000 x58098 y58098 8065 (opens x58098) (succProd x58098) x58098.prod (cands x58098 8065) = true := by
  decide +kernel

theorem d58098 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58098 y58098 8065 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d58478 C) _ _ _ _ (by norm_num) c58098

def x56308 : List ℕ := [8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y56308 : List ℕ := [210943, 196583, 195071, 182927, 162947, 156971, 132071, 131071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c56308 : search []
    100000 x56308 y56308 262081 (opens x56308) (succProd x56308) x56308.prod (cands x56308 262081) = true := by
  decide +kernel

theorem d56308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56308 y56308 262081 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c56308

def x54656 : List ℕ := [262111, 210943, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y54656 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 131071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c54656 : search []
    100000 x54656 y54656 262111 (opens x54656) (succProd x54656) x54656.prod (cands x54656 262111) = true := by
  decide +kernel

theorem d54656 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54656 y54656 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c54656

def x54354 : List ℕ := [8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y54354 : List ℕ := [195071, 182927, 162947, 156971, 132071, 131071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c54354 : search [(x54656, y54656, 262111), (x56308, y56308, 262081)]
    100000 x54354 y54354 131041 (opens x54354) (succProd x54354) x54354.prod (cands x54354 131041) = true := by
  decide +kernel

theorem d54354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54354 y54354 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d54656 C
    · exact d56308 C) _ _ _ _ (by norm_num) c54354

def x53446 : List ℕ := [8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y53446 : List ℕ := [156971, 132071, 131071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c53446 : search [(x54354, y54354, 131041)]
    100000 x53446 y53446 131041 (opens x53446) (succProd x53446) x53446.prod (cands x53446 131041) = true := by
  decide +kernel

theorem d53446 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53446 y53446 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d54354 C) _ _ _ _ (by norm_num) c53446

def x51689 : List ℕ := [524287, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y51689 : List ℕ := [451103, 407221, 372871, 262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c51689 : search []
    100000 x51689 y51689 524287 (opens x51689) (succProd x51689) x51689.prod (cands x51689 524287) = true := by
  decide +kernel

theorem d51689 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51689 y51689 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c51689

def x50264 : List ℕ := [372871, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y50264 : List ℕ := [407221, 262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c50264 : search []
    100000 x50264 y50264 372871 (opens x50264) (succProd x50264) x50264.prod (cands x50264 372871) = true := by
  decide +kernel

theorem d50264 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50264 y50264 372871 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c50264

def x48511 : List ℕ := [745741, 524287, 407221, 372871, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y48511 : List ℕ := [262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c48511 : search []
    100000 x48511 y48511 745741 (opens x48511) (succProd x48511) x48511.prod (cands x48511 745741) = true := by
  decide +kernel

theorem d48511 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48511 y48511 745741 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c48511

def x48507 : List ℕ := [131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y48507 : List ℕ := [262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c48507 : search [(x48511, y48511, 745741), (x50264, y50264, 372871), (x51689, y51689, 524287)]
    100000 x48507 y48507 262141 (opens x48507) (succProd x48507) x48507.prod (cands x48507 262141) = true := by
  decide +kernel

theorem d48507 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48507 y48507 262141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d48511 C
    · exact d50264 C
    · exact d51689 C) _ _ _ _ (by norm_num) c48507

def x47455 : List ℕ := [524287, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y47455 : List ℕ := [780287, 731711, 524221, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c47455 : search []
    100000 x47455 y47455 524287 (opens x47455) (succProd x47455) x47455.prod (cands x47455 524287) = true := by
  decide +kernel

theorem d47455 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47455 y47455 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c47455

def x44834 : List ℕ := [2795521, 1397761, 1209631, 1048573, 524287, 524221, 262111, 131071, 8191, 127, 103,
    37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y44834 : List ℕ := [6291437, 5591041, 4194271, 907223, 786431, 780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c44834 : search []
    100000 x44834 y44834 5591041 (opens x44834) (succProd x44834) x44834.prod (cands x44834 5591041) = true := by
  decide +kernel

theorem d44834 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44834 y44834 5591041 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c44834

def x44822 : List ℕ := [524287, 524221, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43,
    11, 31, 61]
def y44822 : List ℕ := [907223, 786431, 780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c44822 : search [(x44834, y44834, 5591041)]
    100000 x44822 y44822 1048573 (opens x44822) (succProd x44822) x44822.prod (cands x44822 1048573) = true := by
  decide +kernel

theorem d44822 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44822 y44822 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d44834 C) _ _ _ _ (by norm_num) c44822

def x43542 : List ℕ := [786431, 524287, 524221, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y43542 : List ℕ := [780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c43542 : search []
    100000 x43542 y43542 786431 (opens x43542) (succProd x43542) x43542.prod (cands x43542 786431) = true := by
  decide +kernel

theorem d43542 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43542 y43542 786431 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c43542

def x43121 : List ℕ := [524221, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y43121 : List ℕ := [451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c43121 : search [(x43542, y43542, 786431), (x44822, y44822, 1048573)]
    100000 x43121 y43121 524221 (opens x43121) (succProd x43121) x43121.prod (cands x43121 524221) = true := by
  decide +kernel

theorem d43121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43121 y43121 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d43542 C
    · exact d44822 C) _ _ _ _ (by norm_num) c43121

def x41826 : List ℕ := [524287, 407221, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43,
    11, 31, 61]
def y41826 : List ℕ := [524221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c41826 : search []
    100000 x41826 y41826 524287 (opens x41826) (succProd x41826) x41826.prod (cands x41826 524287) = true := by
  decide +kernel

theorem d41826 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41826 y41826 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c41826

def x41124 : List ℕ := [262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y41124 : List ℕ := [372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c41124 : search [(x41826, y41826, 524287), (x43121, y43121, 524221), (x47455, y47455, 524287)]
    100000 x41124 y41124 262111 (opens x41124) (succProd x41124) x41124.prod (cands x41124 262111) = true := by
  decide +kernel

theorem d41124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41124 y41124 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d41826 C
    · exact d43121 C
    · exact d47455 C) _ _ _ _ (by norm_num) c41124

def x39957 : List ℕ := [524287, 372871, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43,
    11, 31, 61]
def y39957 : List ℕ := [731711, 524221, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c39957 : search []
    100000 x39957 y39957 524287 (opens x39957) (succProd x39957) x39957.prod (cands x39957 524287) = true := by
  decide +kernel

theorem d39957 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39957 y39957 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c39957

def x38681 : List ℕ := [4534471, 524287, 524221, 372871, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5,
    367, 23, 5503, 43, 11, 31, 61]
def y38681 : List ℕ := [4194271, 3145721, 1048573, 786431, 745741, 731711, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c38681 : search []
    100000 x38681 y38681 9068941 (opens x38681) (succProd x38681) x38681.prod (cands x38681 9068941) = true := by
  decide +kernel

theorem d38681 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38681 y38681 9068941 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c38681

def x37894 : List ℕ := [524287, 524221, 372871, 262111, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y37894 : List ℕ := [3145721, 1048573, 786431, 745741, 731711, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c37894 : search [(x38681, y38681, 9068941)]
    100000 x37894 y37894 2097145 (opens x37894) (succProd x37894) x37894.prod (cands x37894 2097145) = true := by
  decide +kernel

theorem d37894 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37894 y37894 2097145 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d38681 C) _ _ _ _ (by norm_num) c37894

def x35151 : List ℕ := [1048573, 1048447, 524287, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y35151 : List ℕ := [786431, 780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c35151 : search []
    100000 x35151 y35151 1048573 (opens x35151) (succProd x35151) x35151.prod (cands x35151 1048573) = true := by
  decide +kernel

theorem d35151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35151 y35151 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c35151

def x34222 : List ℕ := [1048447, 786431, 524287, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y34222 : List ℕ := [780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c34222 : search []
    100000 x34222 y34222 1048447 (opens x34222) (succProd x34222) x34222.prod (cands x34222 1048447) = true := by
  decide +kernel

theorem d34222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34222 y34222 1048447 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c34222

def x34220 : List ℕ := [524287, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y34220 : List ℕ := [780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c34220 : search [(x34222, y34222, 1048447), (x35151, y35151, 1048573)]
    100000 x34220 y34220 524287 (opens x34220) (succProd x34220) x34220.prod (cands x34220 524287) = true := by
  decide +kernel

theorem d34220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34220 y34220 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d34222 C
    · exact d35151 C) _ _ _ _ (by norm_num) c34220

def x32196 : List ℕ := [2096893, 1048447, 524287, 407221, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5,
    367, 23, 5503, 43, 11, 31, 61]
def y32196 : List ℕ := [9773303, 4194271, 3145721, 1265657, 1048573, 786431, 780287, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c32196 : search []
    100000 x32196 y32196 8387569 (opens x32196) (succProd x32196) x32196.prod (cands x32196 8387569) = true := by
  decide +kernel

theorem d32196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32196 y32196 8387569 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c32196

def x31961 : List ℕ := [524287, 407221, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43,
    11, 31, 61]
def y31961 : List ℕ := [372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c31961 : search [(x32196, y32196, 8387569)]
    100000 x31961 y31961 524287 (opens x31961) (succProd x31961) x31961.prod (cands x31961 524287) = true := by
  decide +kernel

theorem d31961 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31961 y31961 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d32196 C) _ _ _ _ (by norm_num) c31961

def x31959 : List ℕ := [210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y31959 : List ℕ := [372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c31959 : search [(x31961, y31961, 524287), (x34220, y34220, 524287)]
    100000 x31959 y31959 210943 (opens x31959) (succProd x31959) x31959.prod (cands x31959 210943) = true := by
  decide +kernel

theorem d31959 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31959 y31959 210943 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d31961 C
    · exact d34220 C) _ _ _ _ (by norm_num) c31959

def x29982 : List ℕ := [16777183, 4194271, 1048447, 524287, 372871, 210943, 131071, 8191, 127, 103, 37, 19,
    13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y29982 : List ℕ := [17897807, 6290681, 4886663, 3145721, 2096893, 1265657, 1048573, 786431, 745741, 407221, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c29982 : search []
    100000 x29982 y29982 16777183 (opens x29982) (succProd x29982) x29982.prod (cands x29982 16777183) = true := by
  decide +kernel

theorem d29982 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29982 y29982 16777183 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c29982

def x29666 : List ℕ := [524287, 372871, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43,
    11, 31, 61]
def y29666 : List ℕ := [786431, 745741, 407221, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c29666 : search [(x29982, y29982, 16777183)]
    100000 x29666 y29666 524287 (opens x29666) (succProd x29666) x29666.prod (cands x29666 524287) = true := by
  decide +kernel

theorem d29666 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29666 y29666 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d29982 C) _ _ _ _ (by norm_num) c29666

def x29364 : List ℕ := [372871, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y29364 : List ℕ := [262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c29364 : search [(x29666, y29666, 524287)]
    100000 x29364 y29364 372871 (opens x29364) (succProd x29364) x29364.prod (cands x29364 372871) = true := by
  decide +kernel

theorem d29364 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29364 y29364 372871 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d29666 C) _ _ _ _ (by norm_num) c29364

def x27302 : List ℕ := [16777183, 524287, 262111, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23,
    5503, 43, 11, 31, 61]
def y27302 : List ℕ := [14435327, 8386571, 4886663, 4194271, 3145721, 2607167, 1397761, 1265657, 1048573, 786431, 780287, 524221, 451103, 407221, 372871, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c27302 : search []
    100000 x27302 y27302 16777183 (opens x27302) (succProd x27302) x27302.prod (cands x27302 16777183) = true := by
  decide +kernel

theorem d27302 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27302 y27302 16777183 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c27302

def x26911 : List ℕ := [262111, 210943, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y26911 : List ℕ := [524221, 451103, 407221, 372871, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c26911 : search [(x27302, y27302, 16777183)]
    100000 x26911 y26911 524221 (opens x26911) (succProd x26911) x26911.prod (cands x26911 524221) = true := by
  decide +kernel

theorem d26911 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26911 y26911 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d27302 C) _ _ _ _ (by norm_num) c26911

def x26517 : List ℕ := [131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y26517 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c26517 : search [(x26911, y26911, 524221), (x29364, y29364, 372871), (x31959, y31959, 210943),
    (x37894, y37894, 2097145), (x39957, y39957, 524287), (x41124, y41124, 262111), (x48507, y48507, 262141)]
    100000 x26517 y26517 131071 (opens x26517) (succProd x26517) x26517.prod (cands x26517 131071) = true := by
  decide +kernel

theorem d26517 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26517 y26517 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d26911 C
    · exact d29364 C
    · exact d31959 C
    · exact d37894 C
    · exact d39957 C
    · exact d41124 C
    · exact d48507 C) _ _ _ _ (by norm_num) c26517

def x25032 : List ℕ := [3145327, 2795521, 1397761, 1209631, 1048573, 524287, 196583, 131071, 8191, 127, 103,
    37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y25032 : List ℕ := [407221, 372871, 210943, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c25032 : search []
    100000 x25032 y25032 3145327 (opens x25032) (succProd x25032) x25032.prod (cands x25032 3145327) = true := by
  decide +kernel

theorem d25032 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25032 y25032 3145327 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c25032

def x24263 : List ℕ := [196583, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y24263 : List ℕ := [372871, 210943, 195071, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c24263 : search [(x25032, y25032, 3145327)]
    100000 x24263 y24263 393165 (opens x24263) (succProd x24263) x24263.prod (cands x24263 393165) = true := by
  decide +kernel

theorem d24263 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24263 y24263 393165 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d25032 C) _ _ _ _ (by norm_num) c24263

def x22872 : List ℕ := [524287, 195071, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y22872 : List ℕ := [407221, 262111, 210943, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c22872 : search []
    100000 x22872 y22872 524287 (opens x22872) (succProd x22872) x22872.prod (cands x22872 524287) = true := by
  decide +kernel

theorem d22872 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22872 y22872 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c22872

def x22080 : List ℕ := [195071, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y22080 : List ℕ := [262111, 210943, 182927, 162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c22080 : search [(x22872, y22872, 524287)]
    100000 x22080 y22080 390141 (opens x22080) (succProd x22080) x22080.prod (cands x22080 390141) = true := by
  decide +kernel

theorem d22080 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22080 y22080 390141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d22872 C) _ _ _ _ (by norm_num) c22080

def x21358 : List ℕ := [131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y21358 : List ℕ := [162947, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c21358 : search [(x22080, y22080, 390141), (x24263, y24263, 393165), (x26517, y26517, 131071)]
    100000 x21358 y21358 131071 (opens x21358) (succProd x21358) x21358.prod (cands x21358 131071) = true := by
  decide +kernel

theorem d21358 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21358 y21358 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d22080 C
    · exact d24263 C
    · exact d26517 C) _ _ _ _ (by norm_num) c21358

def x20543 : List ℕ := [162947, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y20543 : List ℕ := [262111, 210943, 156971, 132071, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c20543 : search []
    100000 x20543 y20543 325893 (opens x20543) (succProd x20543) x20543.prod (cands x20543 325893) = true := by
  decide +kernel

theorem d20543 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20543 y20543 325893 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c20543

def x18913 : List ℕ := [524287, 132071, 131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y18913 : List ℕ := [1048447, 372871, 262111, 210943, 121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c18913 : search []
    100000 x18913 y18913 1048573 (opens x18913) (succProd x18913) x18913.prod (cands x18913 1048573) = true := by
  decide +kernel

theorem d18913 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18913 y18913 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c18913

def x18680 : List ℕ := [131071, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y18680 : List ℕ := [121951, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c18680 : search [(x18913, y18913, 1048573), (x20543, y20543, 325893), (x21358, y21358, 131071)]
    100000 x18680 y18680 131071 (opens x18680) (succProd x18680) x18680.prod (cands x18680 131071) = true := by
  decide +kernel

theorem d18680 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18680 y18680 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d18913 C
    · exact d20543 C
    · exact d21358 C) _ _ _ _ (by norm_num) c18680

def x17416 : List ℕ := [121951, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y17416 : List ℕ := [196583, 195071, 132071, 131071, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c17416 : search []
    100000 x17416 y17416 243901 (opens x17416) (succProd x17416) x17416.prod (cands x17416 243901) = true := by
  decide +kernel

theorem d17416 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17416 y17416 243901 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c17416

def x16104 : List ℕ := [1397761, 1048447, 131071, 121951, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503,
    43, 11, 31, 61]
def y16104 : List ℕ := [786431, 780287, 524287, 372871, 262111, 196583, 195071, 132071, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c16104 : search []
    100000 x16104 y16104 1397761 (opens x16104) (succProd x16104) x16104.prod (cands x16104 1397761) = true := by
  decide +kernel

theorem d16104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16104 y16104 1397761 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c16104

def x15069 : List ℕ := [524287, 131071, 121951, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y15069 : List ℕ := [1397761, 1048573, 1048447, 786431, 780287, 372871, 262111, 196583, 195071, 132071, 108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c15069 : search []
    100000 x15069 y15069 2097145 (opens x15069) (succProd x15069) x15069.prod (cands x15069 2097145) = true := by
  decide +kernel

theorem d15069 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15069 y15069 2097145 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c15069

def x15042 : List ℕ := [8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y15042 : List ℕ := [108631] ++ tail29

set_option maxHeartbeats 0 in
theorem c15042 : search [(x15069, y15069, 2097145), (x16104, y16104, 1397761), (x17416, y17416, 243901),
    (x18680, y18680, 131071), (x53446, y53446, 131041)]
    100000 x15042 y15042 65521 (opens x15042) (succProd x15042) x15042.prod (cands x15042 65521) = true := by
  decide +kernel

theorem d15042 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15042 y15042 65521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d15069 C
    · exact d16104 C
    · exact d17416 C
    · exact d18680 C
    · exact d53446 C) _ _ _ _ (by norm_num) c15042

def x14084 : List ℕ := [108631, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y14084 : List ℕ := [210943, 196583, 195071, 156971, 132071, 131071] ++ tail29

set_option maxHeartbeats 0 in
theorem c14084 : search []
    100000 x14084 y14084 217261 (opens x14084) (succProd x14084) x14084.prod (cands x14084 217261) = true := by
  decide +kernel

theorem d14084 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14084 y14084 217261 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c14084

def x13225 : List ℕ := [210943, 108631, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y13225 : List ℕ := [262111, 196583, 195071, 156971, 132071, 131071] ++ tail29

set_option maxHeartbeats 0 in
theorem c13225 : search []
    100000 x13225 y13225 421885 (opens x13225) (succProd x13225) x13225.prod (cands x13225 421885) = true := by
  decide +kernel

theorem d13225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13225 y13225 421885 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c13225

def x11549 : List ℕ := [131071, 108631, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y11549 : List ℕ := [786431, 780287, 524287, 262111, 210943, 196583, 195071, 156971, 132071] ++ tail29

set_option maxHeartbeats 0 in
theorem c11549 : search []
    100000 x11549 y11549 524281 (opens x11549) (succProd x11549) x11549.prod (cands x11549 524281) = true := by
  decide +kernel

theorem d11549 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11549 y11549 524281 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c11549

def x11425 : List ℕ := [108631, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y11425 : List ℕ := tail29

set_option maxHeartbeats 0 in
theorem c11425 : search [(x11549, y11549, 524281), (x13225, y13225, 421885), (x14084, y14084, 217261)]
    100000 x11425 y11425 108631 (opens x11425) (succProd x11425) x11425.prod (cands x11425 108631) = true := by
  decide +kernel

theorem d11425 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11425 y11425 108631 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d11549 C
    · exact d13225 C
    · exact d14084 C) _ _ _ _ (by norm_num) c11425

def x9820 : List ℕ := [79103, 8191, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y9820 : List ℕ := [131071, 108631, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397,
    8807, 7621, 7103, 6143, 4943, 1523, 887, 823, 761, 733, 617, 443, 383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c9820 : search []
    100000 x9820 y9820 158205 (opens x9820) (succProd x9820) x9820.prod (cands x9820 158205) = true := by
  decide +kernel

theorem d9820 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9820 y9820 158205 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c9820

def x9788 : List ℕ := [127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y9788 : List ℕ := [7621, 7103, 6143, 4943, 1523, 887, 823, 761, 733, 617, 443, 383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c9788 : search [(x9820, y9820, 158205), (x11425, y11425, 108631), (x15042, y15042, 65521), (x58098,
    y58098, 8065)]
    100000 x9788 y9788 8065 (opens x9788) (succProd x9788) x9788.prod (cands x9788 8065) = true := by
  decide +kernel

theorem d9788 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9788 y9788 8065 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d9820 C
    · exact d11425 C
    · exact d15042 C
    · exact d58098 C) _ _ _ _ (by norm_num) c9788

def x8547 : List ℕ := [7621, 127, 103, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y8547 : List ℕ := [48767, 15241, 11743, 8807, 8191, 7103, 6143, 4943, 1523, 887, 823, 761, 733, 617, 443,
    383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c8547 : search []
    100000 x8547 y8547 121921 (opens x8547) (succProd x8547) x8547.prod (cands x8547 121921) = true := by
  decide +kernel

theorem d8547 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8547 y8547 121921 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c8547

def x6696 : List ℕ := [391711, 131071, 12241, 11743, 9343, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367,
    23, 5503, 43, 11, 31, 61]
def y6696 : List ℕ := [97927, 24481, 8191, 7591, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c6696 : search []
    100000 x6696 y6696 391711 (opens x6696) (succProd x6696) x6696.prod (cands x6696 391711) = true := by
  decide +kernel

theorem d6696 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6696 y6696 391711 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c6696

def x4440 : List ℕ := [30367, 24481, 12241, 8191, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503,
    43, 11, 31, 61]
def y4440 : List ℕ := [60733, 16381, 11743, 9343, 7591, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c4440 : search []
    100000 x4440 y4440 121465 (opens x4440) (succProd x4440) x4440.prod (cands x4440 121465) = true := by
  decide +kernel

theorem d4440 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4440 y4440 121465 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c4440

def x4434 : List ℕ := [12241, 8191, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y4434 : List ℕ := [16381, 11743, 9343, 7591, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c4434 : search [(x4440, y4440, 121465)]
    100000 x4434 y4434 24481 (opens x4434) (succProd x4434) x4434.prod (cands x4434 24481) = true := by
  decide +kernel

theorem d4434 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4434 y4434 24481 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d4440 C) _ _ _ _ (by norm_num) c4434

def x3525 : List ℕ := [16381, 12241, 8191, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43,
    11, 31, 61]
def y3525 : List ℕ := [97927, 38167, 30367, 24481, 11743, 9343, 7591, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c3525 : search []
    100000 x3525 y3525 131041 (opens x3525) (succProd x3525) x3525.prod (cands x3525 131041) = true := by
  decide +kernel

theorem d3525 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3525 y3525 131041 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c3525

def x2758 : List ℕ := [8191, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y2758 : List ℕ := [11743, 9343, 7591, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c2758 : search [(x3525, y3525, 131041), (x4434, y4434, 24481)]
    100000 x2758 y2758 8191 (opens x2758) (succProd x2758) x2758.prod (cands x2758 8191) = true := by
  decide +kernel

theorem d2758 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2758 y2758 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3525 C
    · exact d4434 C) _ _ _ _ (by norm_num) c2758

def x1812 : List ℕ := [8191, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y1812 : List ℕ := [7591, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c1812 : search [(x2758, y2758, 8191)]
    100000 x1812 y1812 8191 (opens x1812) (succProd x1812) x1812.prod (cands x1812 8191) = true := by
  decide +kernel

theorem d1812 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1812 y1812 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2758 C) _ _ _ _ (by norm_num) c1812

def x672 : List ℕ := [8191, 7591, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31,
    61]
def y672 : List ℕ := [16381, 12241, 11743, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c672 : search []
    100000 x672 y672 32761 (opens x672) (succProd x672) x672.prod (cands x672 32761) = true := by
  decide +kernel

theorem d672 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x672 y672 32761 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c672

def x662 : List ℕ := [6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y662 : List ℕ := [1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c662 : search [(x672, y672, 32761), (x1812, y1812, 8191), (x6696, y6696, 391711)]
    100000 x662 y662 6121 (opens x662) (succProd x662) x662.prod (cands x662 6121) = true := by
  decide +kernel

theorem d662 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x662 y662 6121 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d672 C
    · exact d1812 C
    · exact d6696 C) _ _ _ _ (by norm_num) c662

def x67 : List ℕ := [383, 73, 37, 19, 13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y67 : List ℕ := [311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c67 : search [(x662, y662, 6121)]
    100000 x67 y67 383 (opens x67) (succProd x67) x67.prod (cands x67 383) = true := by
  decide +kernel

theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67 y67 383 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d662 C) _ _ _ _ (by norm_num) c67

def x5 : List ℕ := [13, 7, 5, 367, 23, 5503, 43, 11, 31, 61]
def y5 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem c5 : search [(x67, y67, 383), (x8547, y8547, 121921), (x9788, y9788, 8065), (x62044, y62044, 37)]
    100000 x5 y5 13 (opens x5) (succProd x5) x5.prod (cands x5 13) = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 13 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d67 C
    · exact d8547 C
    · exact d9788 C
    · exact d62044 C) _ _ _ _ (by norm_num) c5

def x0 : List ℕ := [367, 23, 5503, 43, 11, 31, 61]
def y0 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem c0 : search [(x5, y5, 13)]
    100000 x0 y0 3 (opens x0) (succProd x0) x0.prod (cands x0 3) = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5 C) _ _ _ _ (by norm_num) c0

-- Section 8. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have h367P : 367 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c367, h.2.ne'⟩⟩, by decide⟩
  have h5503P : 5503 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c5503, h.2.ne'⟩⟩, by decide⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h367P h5503P
  generalize padicValNat 2 n = m at E hm hodd
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hodd
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 367 h367P (by norm_num)
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 5503 h5503P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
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
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [y0, List.mem_singleton] at hy
    rw [hy]
    exact h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_odd_part1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos1052_z3_e5_odd_part1.step_proof
