import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4

Hypothesis H4 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1`: unitary perfect numbers
`n = 2 ^ a * 3 ^ 5 * (simple odd primes)` with `a` odd, not `367 ∣ n` and not `5503 ∣ n`, have `a ≤ 63`.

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
The kernel evaluates the search (`decide +kernel`). To keep each evaluation small the search is cut into 70
pieces (Section 7): a piece stops at the states (`holes`) where other pieces start. The cut was computed by a
script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3_e5_odd_part4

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

private theorem noHoles (P : Finset ℕ) : ∀ (X Y : List ℕ) (N : ℕ), (X, Y, N) ∈ ([] : List (List ℕ × List ℕ × ℕ)) → St P X Y N → False :=
  fun _ _ _ h => absurd h List.not_mem_nil

section Pieces
variable {P : Finset ℕ} {m : ℕ}
-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).

def x67334  := [7, 5, 31, 61]
def y67334  := [11, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d67334 (C : Ctx P m) : St P x67334 y67334 13 → False :=
  chunk_sound C [] (noHoles P) 100000 x67334 y67334 13 (by norm_num) (by decide +kernel)

def x66481  := [11, 7, 5, 31, 61]
def y66481  := [17, 13, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d66481 (C : Ctx P m) : St P x66481 y66481 11 → False :=
  chunk_sound C [] (noHoles P) 100000 x66481 y66481 11 (by norm_num) (by decide +kernel)

def x63877  := [37, 19, 13, 11, 7, 5, 31, 61]
def y63877  := [23, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d63877 (C : Ctx P m) : St P x63877 y63877 37 → False :=
  chunk_sound C [] (noHoles P) 100000 x63877 y63877 37 (by norm_num) (by decide +kernel)

def x61667  := [69151, 8191, 4831, 2161, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y61667  := [16381, 9661, 1471, 751, 37, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d61667 (C : Ctx P m) : St P x61667 y61667 69151 → False :=
  chunk_sound C [] (noHoles P) 100000 x61667 y61667 69151 (by norm_num) (by decide +kernel)

def x60068  := [28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y60068  := [131071, 56773, 16381, 4831, 751, 37, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d60068 (C : Ctx P m) : St P x60068 y60068 227089 → False :=
  chunk_sound C [] (noHoles P) 100000 x60068 y60068 227089 (by norm_num) (by decide +kernel)

def x60050  := [151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y60050  := [751, 37, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d60050 (C : Ctx P m) : St P x60050 y60050 601 → False :=
  chunk_sound C [(x60068, y60068, 227089), (x61667, y61667, 69151)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d60068 C
    · exact d61667 C) 100000 x60050 y60050 601 (by norm_num) (by decide +kernel)

def x58053  := [9661, 8191, 6007, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y58053  := [13183, 1471, 823, 37, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d58053 (C : Ctx P m) : St P x58053 y58053 9661 → False :=
  chunk_sound C [] (noHoles P) 100000 x58053 y58053 9661 (by norm_num) (by decide +kernel)

def x57974  := [4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y57974  := [1471, 823, 37, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d57974 (C : Ctx P m) : St P x57974 y57974 4831 → False :=
  chunk_sound C [(x58053, y58053, 9661)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d58053 C) 100000 x57974 y57974 4831 (by norm_num) (by decide +kernel)

def x57394  := [127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y57394  := [37, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d57394 (C : Ctx P m) : St P x57394 y57394 127 → False :=
  chunk_sound C [(x57974, y57974, 4831), (x60050, y60050, 601)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d57974 C
    · exact d60050 C) 100000 x57394 y57394 127 (by norm_num) (by decide +kernel)

def x53820  := [9343, 8191, 3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y53820  := [16381, 2287, 1663, 1471, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d53820 (C : Ctx P m) : St P x53820 y53820 18685 → False :=
  chunk_sound C [] (noHoles P) 100000 x53820 y53820 18685 (by norm_num) (by decide +kernel)

def x53813  := [2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y53813  := [2287, 1663, 1471, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d53813 (C : Ctx P m) : St P x53813 y53813 2161 → False :=
  chunk_sound C [(x53820, y53820, 18685)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d53820 C) 100000 x53813 y53813 2161 (by norm_num) (by decide +kernel)

def x52761  := [8191, 2287, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y52761  := [74167, 69151, 18541, 16381, 9343, 1663, 1471, 1033, 751, 571, 103, 43, 17, 367, 5503,
    3]

set_option maxHeartbeats 0 in
theorem d52761 (C : Ctx P m) : St P x52761 y52761 131041 → False :=
  chunk_sound C [] (noHoles P) 100000 x52761 y52761 131041 (by norm_num) (by decide +kernel)

def x52720  := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y52720  := [1663, 1471, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d52720 (C : Ctx P m) : St P x52720 y52720 2017 → False :=
  chunk_sound C [(x52761, y52761, 131041), (x53813, y53813, 2161)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d52761 C
    · exact d53813 C) 100000 x52720 y52720 2017 (by norm_num) (by decide +kernel)

def x49213  := [4194271, 1048573, 770047, 524287, 262111, 131071, 18541, 18301, 9151, 8191, 1471,
    127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y49213  := [2373247, 524221, 146407, 16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571,
    103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d49213 (C : Ctx P m) : St P x49213 y49213 8388541 → False :=
  chunk_sound C [] (noHoles P) 100000 x49213 y49213 8388541 (by norm_num) (by decide +kernel)

def x48343  := [524221, 262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13,
    11, 7, 5, 31, 61]
def y48343  := [146407, 16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367,
    5503, 3]

set_option maxHeartbeats 0 in
theorem d48343 (C : Ctx P m) : St P x48343 y48343 524221 → False :=
  chunk_sound C [] (noHoles P) 100000 x48343 y48343 524221 (by norm_num) (by decide +kernel)

def x47742  := [131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31,
    61]
def y47742  := [16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367, 5503,
    3]

set_option maxHeartbeats 0 in
theorem d47742 (C : Ctx P m) : St P x47742 y47742 131071 → False :=
  chunk_sound C [(x48343, y48343, 524221), (x49213, y49213, 8388541)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d48343 C
    · exact d49213 C) 100000 x47742 y47742 131071 (by norm_num) (by decide +kernel)

def x46119  := [524287, 131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7,
    5, 31, 61]
def y46119  := [16777183, 12050431, 9492991, 6881551, 4424767, 4194271, 3079627, 2373247, 1048573,
    770047, 18301, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d46119 (C : Ctx P m) : St P x46119 y46119 16777153 → False :=
  chunk_sound C [] (noHoles P) 100000 x46119 y46119 16777153 (by norm_num) (by decide +kernel)

def x45245  := [18301, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y45245  := [74167, 18541, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367,
    5503, 3]

set_option maxHeartbeats 0 in
theorem d45245 (C : Ctx P m) : St P x45245 y45245 73201 → False :=
  chunk_sound C [] (noHoles P) 100000 x45245 y45245 73201 (by norm_num) (by decide +kernel)

def x45237  := [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y45237  := [13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d45237 (C : Ctx P m) : St P x45237 y45237 9151 → False :=
  chunk_sound C [(x45245, y45245, 73201), (x46119, y46119, 16777153), (x47742, y47742, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d45245 C
    · exact d46119 C
    · exact d47742 C) 100000 x45237 y45237 9151 (by norm_num) (by decide +kernel)

def x43583  := [524287, 524221, 262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13,
    11, 7, 5, 31, 61]
def y43583  := [18301, 16381, 7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d43583 (C : Ctx P m) : St P x43583 y43583 524287 → False :=
  chunk_sound C [] (noHoles P) 100000 x43583 y43583 524287 (by norm_num) (by decide +kernel)

def x43569  := [8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y43569  := [7591, 3301, 2287, 1663, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d43569 (C : Ctx P m) : St P x43569 y43569 8191 → False :=
  chunk_sound C [(x43583, y43583, 524287), (x45237, y45237, 9151)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d43583 C
    · exact d45237 C) 100000 x43569 y43569 8191 (by norm_num) (by decide +kernel)

def x42468  := [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y42468  := [2287, 1663, 1033, 751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d42468 (C : Ctx P m) : St P x42468 y42468 2941 → False :=
  chunk_sound C [(x43569, y43569, 8191)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d43569 C) 100000 x42468 y42468 2941 (by norm_num) (by decide +kernel)

def x41706  := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y41706  := [751, 571, 103, 43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d41706 (C : Ctx P m) : St P x41706 y41706 1009 → False :=
  chunk_sound C [(x42468, y42468, 2941), (x52720, y52720, 2017)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d42468 C
    · exact d52720 C) 100000 x41706 y41706 1009 (by norm_num) (by decide +kernel)

def x41694  := [37, 23, 19, 13, 11, 7, 5, 31, 61]
def y41694  := [43, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d41694 (C : Ctx P m) : St P x41694 y41694 37 → False :=
  chunk_sound C [(x41706, y41706, 1009)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d41706 C) 100000 x41694 y41694 37 (by norm_num) (by decide +kernel)

def x38889  := [8191, 3181, 1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y38889  := [6361, 6091, 1103, 1031, 887, 761, 617, 443, 383, 257, 191, 137, 73, 47, 17, 367,
    5503, 3]

set_option maxHeartbeats 0 in
theorem d38889 (C : Ctx P m) : St P x38889 y38889 8191 → False :=
  chunk_sound C [] (noHoles P) 100000 x38889 y38889 8191 (by norm_num) (by decide +kernel)

def x38654  := [823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y38654  := [1103, 1031, 887, 761, 617, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d38654 (C : Ctx P m) : St P x38654 y38654 823 → False :=
  chunk_sound C [(x38889, y38889, 8191)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d38889 C) 100000 x38654 y38654 823 (by norm_num) (by decide +kernel)

def x36996  := [262111, 131071, 75181, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13,
    11, 7, 5, 31, 61]
def y36996  := [65983, 16381, 9397, 887, 761, 617, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503,
    3]

set_option maxHeartbeats 0 in
theorem d36996 (C : Ctx P m) : St P x36996 y36996 524221 → False :=
  chunk_sound C [] (noHoles P) 100000 x36996 y36996 524221 (by norm_num) (by decide +kernel)

def x36140  := [65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y36140  := [75181, 16381, 9397, 887, 761, 617, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503,
    3]

set_option maxHeartbeats 0 in
theorem d36140 (C : Ctx P m) : St P x36140 y36140 65983 → False :=
  chunk_sound C [] (noHoles P) 100000 x36140 y36140 65983 (by norm_num) (by decide +kernel)

def x35545  := [37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y35545  := [16381, 9397, 887, 761, 617, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d35545 (C : Ctx P m) : St P x35545 y35545 37591 → False :=
  chunk_sound C [(x36140, y36140, 65983), (x36996, y36996, 524221)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d36140 C
    · exact d36996 C) 100000 x35545 y35545 37591 (by norm_num) (by decide +kernel)

def x34860  := [823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y34860  := [761, 617, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d34860 (C : Ctx P m) : St P x34860 y34860 823 → False :=
  chunk_sound C [(x35545, y35545, 37591), (x38654, y38654, 823)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d35545 C
    · exact d38654 C) 100000 x34860 y34860 823 (by norm_num) (by decide +kernel)

def x33909  := [761, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y33909  := [617, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d33909 (C : Ctx P m) : St P x33909 y33909 761 → False :=
  chunk_sound C [] (noHoles P) 100000 x33909 y33909 761 (by norm_num) (by decide +kernel)

def x32077  := [4194271, 1048573, 524287, 131071, 16381, 12721, 8191, 6361, 3181, 1471, 617, 127,
    103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y32077  := [5978143, 157951, 9871, 2467, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d32077 (C : Ctx P m) : St P x32077 y32077 8388541 → False :=
  chunk_sound C [] (noHoles P) 100000 x32077 y32077 8388541 (by norm_num) (by decide +kernel)

def x30371  := [524287, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5,
    31, 61]
def y30371  := [404113, 262111, 37591, 16381, 9397, 3181, 443, 383, 257, 191, 137, 73, 47, 17, 367,
    5503, 3]

set_option maxHeartbeats 0 in
theorem d30371 (C : Ctx P m) : St P x30371 y30371 524287 → False :=
  chunk_sound C [] (noHoles P) 100000 x30371 y30371 524287 (by norm_num) (by decide +kernel)

def x27664  := [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23,
    19, 13, 11, 7, 5, 31, 61]
def y27664  := [8096383, 5978143, 5840671, 5011927, 1696951, 1460167, 1048573, 699007, 524221,
    404113, 37591, 16381, 9397, 3181, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d27664 (C : Ctx P m) : St P x27664 y27664 8388541 → False :=
  chunk_sound C [] (noHoles P) 100000 x27664 y27664 8388541 (by norm_num) (by decide +kernel)

def x26882  := [524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13,
    11, 7, 5, 31, 61]
def y26882  := [1696951, 1460167, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 3181, 443,
    383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d26882 (C : Ctx P m) : St P x26882 y26882 2097145 → False :=
  chunk_sound C [(x27664, y27664, 8388541)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d27664 C) 100000 x26882 y26882 2097145 (by norm_num) (by decide +kernel)

def x26172  := [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5,
    31, 61]
def y26172  := [524221, 404113, 37591, 16381, 9397, 3181, 443, 383, 257, 191, 137, 73, 47, 17, 367,
    5503, 3]

set_option maxHeartbeats 0 in
theorem d26172 (C : Ctx P m) : St P x26172 y26172 524221 → False :=
  chunk_sound C [(x26882, y26882, 2097145)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d26882 C) 100000 x26172 y26172 524221 (by norm_num) (by decide +kernel)

def x25267  := [524221, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13,
    11, 7, 5, 31, 61]
def y25267  := [1460167, 699007, 524287, 404113, 37591, 16381, 9397, 3181, 443, 383, 257, 191, 137,
    73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d25267 (C : Ctx P m) : St P x25267 y25267 1048441 → False :=
  chunk_sound C [] (noHoles P) 100000 x25267 y25267 1048441 (by norm_num) (by decide +kernel)

def x25093  := [8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y25093  := [37591, 16381, 9397, 3181, 443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d25093 (C : Ctx P m) : St P x25093 y25093 131041 → False :=
  chunk_sound C [(x25267, y25267, 1048441), (x26172, y26172, 524221), (x30371, y30371, 524287)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d25267 C
    · exact d26172 C
    · exact d30371 C) 100000 x25093 y25093 131041 (by norm_num) (by decide +kernel)

def x25013  := [1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y25013  := [443, 383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d25013 (C : Ctx P m) : St P x25013 y25013 1471 → False :=
  chunk_sound C [(x25093, y25093, 131041), (x32077, y32077, 8388541)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d25093 C
    · exact d32077 C) 100000 x25013 y25013 1471 (by norm_num) (by decide +kernel)

def x24727  := [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y24727  := [383, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d24727 (C : Ctx P m) : St P x24727 y24727 253 → False :=
  chunk_sound C [(x25013, y25013, 1471), (x33909, y33909, 761), (x34860, y34860, 823)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d25013 C
    · exact d33909 C
    · exact d34860 C) 100000 x24727 y24727 253 (by norm_num) (by decide +kernel)

def x22939  := [126583, 18793, 16381, 15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5,
    31, 61]
def y22939  := [98047, 13183, 7621, 3181, 1531, 1471, 823, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d22939 (C : Ctx P m) : St P x22939 y22939 126583 → False :=
  chunk_sound C [] (noHoles P) 100000 x22939 y22939 126583 (by norm_num) (by decide +kernel)

def x22273  := [16381, 15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y22273  := [13183, 7621, 3181, 1531, 1471, 823, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d22273 (C : Ctx P m) : St P x22273 y22273 16381 → False :=
  chunk_sound C [(x22939, y22939, 126583)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d22939 C) 100000 x22273 y22273 16381 (by norm_num) (by decide +kernel)

def x20618  := [524287, 150343, 131071, 18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23,
    19, 13, 11, 7, 5, 31, 61]
def y20618  := [1202743, 1048573, 281887, 263503, 98047, 94207, 15823, 7621, 3181, 1531, 1471, 823,
    257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d20618 (C : Ctx P m) : St P x20618 y20618 1048573 → False :=
  chunk_sound C [] (noHoles P) 100000 x20618 y20618 1048573 (by norm_num) (by decide +kernel)

def x20458  := [13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y20458  := [15823, 7621, 3181, 1531, 1471, 823, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d20458 (C : Ctx P m) : St P x20458 y20458 13183 → False :=
  chunk_sound C [(x20618, y20618, 1048573)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d20618 C) 100000 x20458 y20458 13183 (by norm_num) (by decide +kernel)

def x19448  := [18793, 15823, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31,
    61]
def y19448  := [98047, 16381, 7621, 3181, 1531, 1471, 823, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d19448 (C : Ctx P m) : St P x19448 y19448 75169 → False :=
  chunk_sound C [] (noHoles P) 100000 x19448 y19448 75169 (by norm_num) (by decide +kernel)

def x19329  := [8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y19329  := [7621, 3181, 1531, 1471, 823, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d19329 (C : Ctx P m) : St P x19329 y19329 8191 → False :=
  chunk_sound C [(x19448, y19448, 75169), (x20458, y20458, 13183), (x22273, y22273, 16381)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d19448 C
    · exact d20458 C
    · exact d22273 C) 100000 x19329 y19329 8191 (by norm_num) (by decide +kernel)

def x18064  := [3181, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y18064  := [13183, 8191, 6361, 1531, 1471, 823, 257, 191, 137, 73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d18064 (C : Ctx P m) : St P x18064 y18064 25441 → False :=
  chunk_sound C [] (noHoles P) 100000 x18064 y18064 25441 (by norm_num) (by decide +kernel)

def x17811  := [103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y17811  := [73, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d17811 (C : Ctx P m) : St P x17811 y17811 103 → False :=
  chunk_sound C [(x18064, y18064, 25441), (x19329, y19329, 8191), (x24727, y24727, 253)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d18064 C
    · exact d19329 C
    · exact d24727 C) 100000 x17811 y17811 103 (by norm_num) (by decide +kernel)

def x15773  := [131071, 8191, 1471, 1117, 191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y15773  := [16381, 9343, 137, 127, 103, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d15773 (C : Ctx P m) : St P x15773 y15773 131071 → False :=
  chunk_sound C [] (noHoles P) 100000 x15773 y15773 131071 (by norm_num) (by decide +kernel)

def x15756  := [73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y15756  := [137, 127, 103, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d15756 (C : Ctx P m) : St P x15756 y15756 145 → False :=
  chunk_sound C [(x15773, y15773, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d15773 C) 100000 x15756 y15756 145 (by norm_num) (by decide +kernel)

def x15744  := [23, 19, 13, 11, 7, 5, 31, 61]
def y15744  := [17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d15744 (C : Ctx P m) : St P x15744 y15744 23 → False :=
  chunk_sound C [(x15756, y15756, 145), (x17811, y17811, 103), (x41694, y41694, 37), (x57394, y57394,
    127)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d15756 C
    · exact d17811 C
    · exact d41694 C
    · exact d57394 C) 100000 x15744 y15744 23 (by norm_num) (by decide +kernel)

def x15742  := [13, 11, 7, 5, 31, 61]
def y15742  := [17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d15742 (C : Ctx P m) : St P x15742 y15742 13 → False :=
  chunk_sound C [(x15744, y15744, 23), (x63877, y63877, 37)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d15744 C
    · exact d63877 C) 100000 x15742 y15742 13 (by norm_num) (by decide +kernel)

def x13033  := [274423, 34303, 16381, 13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y13033  := [207517, 131071, 2143, 823, 607, 151, 37, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d13033 (C : Ctx P m) : St P x13033 y13033 274423 → False :=
  chunk_sound C [] (noHoles P) 100000 x13033 y13033 274423 (by norm_num) (by decide +kernel)

def x12584  := [13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y12584  := [2143, 823, 607, 151, 37, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d12584 (C : Ctx P m) : St P x12584 y12584 13183 → False :=
  chunk_sound C [(x13033, y13033, 274423)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d13033 C) 100000 x12584 y12584 13183 (by norm_num) (by decide +kernel)

def x12566  := [67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y12566  := [37, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d12566 (C : Ctx P m) : St P x12566 y12566 67 → False :=
  chunk_sound C [(x12584, y12584, 13183)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d12584 C) 100000 x12566 y12566 67 (by norm_num) (by decide +kernel)

def x10620  := [262111, 131071, 69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5,
    31, 61]
def y10620  := [138493, 16381, 9343, 4567, 4327, 103, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d10620 (C : Ctx P m) : St P x10620 y10620 262111 → False :=
  chunk_sound C [] (noHoles P) 100000 x10620 y10620 262111 (by norm_num) (by decide +kernel)

def x10101  := [69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y10101  := [16381, 9343, 4567, 4327, 103, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d10101 (C : Ctx P m) : St P x10101 y10101 69247 → False :=
  chunk_sound C [(x10620, y10620, 262111)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d10620 C) 100000 x10101 y10101 69247 (by norm_num) (by decide +kernel)

def x9011  := [16381, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y9011  := [18541, 9343, 4567, 4327, 103, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d9011 (C : Ctx P m) : St P x9011 y9011 65521 → False :=
  chunk_sound C [] (noHoles P) 100000 x9011 y9011 65521 (by norm_num) (by decide +kernel)

def x6872  := [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y6872  := [240607, 210943, 149503, 69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 367,
    5503, 3]

set_option maxHeartbeats 0 in
theorem d6872 (C : Ctx P m) : St P x6872 y6872 131071 → False :=
  chunk_sound C [] (noHoles P) 100000 x6872 y6872 131071 (by norm_num) (by decide +kernel)

def x5205  := [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17,
    13, 11, 7, 5, 31, 61]
def y5205  := [30797677, 9281491, 4194271, 3289087, 1737691, 524221, 149503, 69247, 18127, 16381,
    13183, 9343, 4327, 823, 127, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d5205 (C : Ctx P m) : St P x5205 y5205 35454961 → False :=
  chunk_sound C [] (noHoles P) 100000 x5205 y5205 35454961 (by norm_num) (by decide +kernel)

def x4061  := [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73,
    37, 19, 17, 13, 11, 7, 5, 31, 61]
def y4061  := [612366631, 492762847, 111212287, 52625407, 46137211, 38273023, 37125967, 30797677,
    27803071, 9281491, 4431871, 3289087, 1737691, 524221, 149503, 69247, 18127, 16381, 13183, 9343, 4327,
    823, 127, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d4061 (C : Ctx P m) : St P x4061 y4061 536866657 → False :=
  chunk_sound C [] (noHoles P) 100000 x4061 y4061 536866657 (by norm_num) (by decide +kernel)

def x3849  := [210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y3849  := [149503, 69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d3849 (C : Ctx P m) : St P x3849 y3849 210943 → False :=
  chunk_sound C [(x4061, y4061, 536866657), (x5205, y5205, 35454961)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d4061 C
    · exact d5205 C) 100000 x3849 y3849 210943 (by norm_num) (by decide +kernel)

def x3046  := [149503, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y3046  := [69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d3046 (C : Ctx P m) : St P x3046 y3046 149503 → False :=
  chunk_sound C [] (noHoles P) 100000 x3046 y3046 149503 (by norm_num) (by decide +kernel)

def x3044  := [8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y3044  := [69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d3044 (C : Ctx P m) : St P x3044 y3044 131041 → False :=
  chunk_sound C [(x3046, y3046, 149503), (x3849, y3849, 210943), (x6872, y6872, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3046 C
    · exact d3849 C
    · exact d6872 C) 100000 x3044 y3044 131041 (by norm_num) (by decide +kernel)

def x2221  := [69247, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y2221  := [210943, 149503, 138493, 131071, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43,
    367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d2221 (C : Ctx P m) : St P x2221 y2221 138493 → False :=
  chunk_sound C [] (noHoles P) 100000 x2221 y2221 138493 (by norm_num) (by decide +kernel)

def x2116  := [73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y2116  := [67, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d2116 (C : Ctx P m) : St P x2116 y2116 73 → False :=
  chunk_sound C [(x2221, y2221, 138493), (x3044, y3044, 131041), (x9011, y9011, 65521), (x10101,
    y10101, 69247)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2221 C
    · exact d3044 C
    · exact d9011 C
    · exact d10101 C) 100000 x2116 y2116 73 (by norm_num) (by decide +kernel)

def x1086  := [73, 67, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y1086  := [1741, 1663, 571, 127, 103, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d1086 (C : Ctx P m) : St P x1086 y1086 1153 → False :=
  chunk_sound C [] (noHoles P) 100000 x1086 y1086 1153 (by norm_num) (by decide +kernel)

def x136  := [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y136  := [3181, 1663, 1117, 127, 103, 73, 67, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d136 (C : Ctx P m) : St P x136 y136 2161 → False :=
  chunk_sound C [] (noHoles P) 100000 x136 y136 2161 (by norm_num) (by decide +kernel)

def x8  := [19, 17, 13, 11, 7, 5, 31, 61]
def y8  := [367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d8 (C : Ctx P m) : St P x8 y8 37 → False :=
  chunk_sound C [(x136, y136, 2161), (x1086, y1086, 1153), (x2116, y2116, 73), (x12566, y12566, 67)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d136 C
    · exact d1086 C
    · exact d2116 C
    · exact d12566 C) 100000 x8 y8 37 (by norm_num) (by decide +kernel)

def x0  := [31, 61]
def y0  := [367, 5503, 3]

set_option maxHeartbeats 0 in
theorem d0 (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C [(x8, y8, 37), (x15742, y15742, 13), (x66481, y66481, 11), (x67334, y67334, 13)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d8 C
    · exact d15742 C
    · exact d66481 C
    · exact d67334 C) 100000 x0 y0 3 (by norm_num) (by decide +kernel)

end Pieces

-- Section 8. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have h367P : 367 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c367 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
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
    rcases hx with rfl | rfl <;> assumption
  · simp only [y0, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_odd_part4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.P_Erdos1052_z3_e5_odd_part4.step_proof

