import FormalConjectures.ErdosProblems.«647»

/-!
Reduction Erdos647.erdos_647.variants.lim.R3 by @aptimass.

Write the endpoint of r as r plus its divisor count. A strict record beats all
earlier endpoints. Up to and including the next record, the least surplus from
the old record occurs at that next record. The two hypotheses separate low
divisor counts at record starts from insufficient overlap across long gaps.
-/

namespace OMA.R_Erdos647_erdos_647_variants_lim_R3

open ArithmeticFunction.sigma Filter

/-- Bounded divisor counts occur at only finitely many strict records. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ R : ℕ, ∀ r ≥ R,
    (∀ j < r, j + j.divisors.card < r + r.divisors.card) → B ≤ r.divisors.card

/-- Across sufficiently long gaps between consecutive strict records, the
earlier endpoint extends at least B past the later record index. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ D : ℕ, ∀ r s : ℕ, r < s → D ≤ s - r →
    (∀ j < r, j + j.divisors.card < r + r.divisors.card) →
    (∀ j : ℕ, r < j → j < s → j + j.divisors.card ≤ r + r.divisors.card) →
    r + r.divisors.card < s + s.divisors.card → s + B ≤ r + r.divisors.card

/-- Locate n between consecutive strict records, taking the earliest maximizer
when several earlier indices have the same endpoint. -/
lemma surrounding_records (a : ℕ → ℕ) (ha : ∀ i, i ≤ a i) {n : ℕ}
    (hn : 0 < n) :
    ∃ r s, r < n ∧ n ≤ s ∧ (∀ j < r, a j < a r) ∧
      (∀ j < s, a j ≤ a r) ∧ a r < a s := by
  classical
  obtain ⟨p, hp, hmax⟩ := (Finset.range n).exists_max_image a
    ⟨0, Finset.mem_range.mpr hn⟩
  have hex : ∃ i, i < n ∧ a i = a p := ⟨p, Finset.mem_range.mp hp, rfl⟩
  let r := Nat.find hex
  obtain ⟨hr, heq⟩ : r < n ∧ a r = a p := Nat.find_spec hex
  have hbest (i : ℕ) (hi : i < n) : a i ≤ a r :=
    heq ▸ hmax i (Finset.mem_range.mpr hi)
  have hrec (j : ℕ) (hj : j < r) : a j < a r := by
    refine lt_of_le_of_ne (hbest j (by omega)) ?_
    intro he
    exact Nat.find_min hex hj ⟨by omega, he.trans heq⟩
  have hnext : ∃ i, a r < a i := ⟨a r + 1, by have := ha (a r + 1); omega⟩
  let s := Nat.find hnext
  have hs : a r < a s := Nat.find_spec hnext
  have hns : n ≤ s := by
    by_contra! h
    exact hs.not_ge (hbest s h)
  exact ⟨r, s, hr, hns, hrec, fun j hj => le_of_not_gt (Nat.find_min hnext hj), hs⟩

/-- The largest earlier endpoint computes the surplus even when subtraction
truncates at zero. -/
lemma surplus_at_maximizer {n r : ℕ} (hr : r < n)
    (hmax : ∀ j < n, j + j.divisors.card ≤ r + r.divisors.card) :
    (⨆ j : Fin n, σ 0 j + j - n) = r + r.divisors.card - n := by
  letI : Nonempty (Fin n) := ⟨⟨r, hr⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro j
    have hj := hmax j j.isLt
    rw [ArithmeticFunction.sigma_zero_apply]
    omega
  · refine Finite.le_ciSup_of_le (⟨r, hr⟩ : Fin n) ?_
    simp [ArithmeticFunction.sigma_zero_apply, Nat.add_comm]

/-- Both record conditions are necessary as well as jointly sufficient. -/
lemma records_of_limit (hlim : type_of% @Erdos647.erdos_647.variants.lim) : H1 ∧ H2 := by
  have hlim' := tendsto_atTop_atTop.mp hlim
  constructor
  · intro B
    obtain ⟨N, hN⟩ := hlim' B
    refine ⟨N, ?_⟩
    intro r hr hrec
    have h := hN (r + 1) (by omega)
    have hmax (j : ℕ) (hj : j < r + 1) :
        j + j.divisors.card ≤ r + r.divisors.card := by
      rcases Nat.lt_or_eq_of_le (show j ≤ r by omega) with hlt | rfl
      · exact (hrec j hlt).le
      · rfl
    rw [surplus_at_maximizer (Nat.lt_succ_self r) hmax] at h
    omega
  · intro B
    obtain ⟨N, hN⟩ := hlim' (B + 1)
    refine ⟨N, ?_⟩
    intro r s hrs hgap hrec hflat _
    have h := hN s (by omega)
    have hmax (j : ℕ) (hj : j < s) :
        j + j.divisors.card ≤ r + r.divisors.card := by
      rcases lt_trichotomy j r with hlt | rfl | hgt
      · exact (hrec j hlt).le
      · rfl
      · exact hflat j hgt hj
    rw [surplus_at_maximizer hrs hmax] at h
    omega

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647.variants.lim := by
  intro hcount hgap
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨D, hD⟩ := hgap B
  obtain ⟨R, hR⟩ := hcount (B + D)
  let a := fun i : ℕ => i + i.divisors.card
  let C := ((Finset.range R).image a).sup id
  refine ⟨C + 2, ?_⟩
  intro n hn
  obtain ⟨r, s, hr, hns, hrec, hplateau, hs⟩ :=
    surrounding_records a (fun i => Nat.le_add_right _ _) (show 0 < n by omega)
  have hlarge : R ≤ r := by
    by_contra! h
    have hb : a r ≤ C := Finset.le_sup (f := id)
      (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr h, rfl⟩)
    have hc := hplateau (C + 1) (by omega)
    have hbase : C + 1 ≤ a (C + 1) := Nat.le_add_right _ _
    omega
  have hcover : n + B ≤ a r := by
    by_cases hlong : D ≤ s - r
    · have he := hD r s (by omega) hlong hrec
          (fun j _ hj => hplateau j hj) hs
      change s + B ≤ a r at he
      omega
    · have hc := hR r hlarge hrec
      change n + B ≤ r + r.divisors.card
      omega
  rw [surplus_at_maximizer hr (fun j hj => hplateau j (lt_of_lt_of_le hj hns))]
  change n + B ≤ r + r.divisors.card at hcover
  omega

end OMA.R_Erdos647_erdos_647_variants_lim_R3
