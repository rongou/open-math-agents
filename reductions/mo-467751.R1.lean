import OMAStatements.S_mo_467751

-- Credit: @bigdegenenergy

namespace OMA.R_mo_467751_R1

open scoped Pointwise
open OMA.S_mo_467751 (solutions)

/-- Explicit solution sets witnessing the five frequencies from zero to four. -/
def H1 : Prop :=
  solutions 18 = ∅ ∧
  solutions 4 = {36} ∧
  solutions 1 = {1, 2} ∧
  solutions 3 = {9, 18, 24} ∧
  solutions 11264 = {360448, 585728, 630784, 1115136}

/-- The larger frequencies, with no restriction on the positive witness. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ c : ℕ, 0 < c ∧ (solutions c).ncard = k

lemma card_divisors_le_twice_sqrt (n : ℕ) :
    n.divisors.card ≤ 2 * n.sqrt := by
  let s := Finset.Icc 1 n.sqrt
  have hsub : n.divisors ⊆ s ∪ s.image (fun a => n / a) := by
    intro a ha
    obtain ⟨ha', hn⟩ := Nat.mem_divisors.mp ha
    obtain ⟨b, hab⟩ := ha'
    have hapos : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hab
      exact hn hab
    have hbpos : 0 < b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hab
      exact hn hab
    rcases Nat.le_sqrt_of_eq_mul hab with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hapos, h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨hbpos, h⟩, by
        rw [hab, Nat.mul_div_cancel _ hbpos]⟩
  have hs : s.card = n.sqrt := by simp [s, Nat.card_Icc]
  calc
    n.divisors.card ≤ (s ∪ s.image (fun a => n / a)).card := Finset.card_le_card hsub
    _ ≤ s.card + (s.image (fun a => n / a)).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * n.sqrt := by rw [hs, two_mul]

-- In n = c*d, the equation requires d = τ(c*d). Submultiplicativity and
-- the divisor-pair bound give d ≤ 2*τ(c)*√d, hence d ≤ (2*τ(c))².
private theorem quotient_bound {c d : ℕ} (h : d = (c * d).divisors.card) :
    d ≤ (2 * c.divisors.card)^2 := by
  have hmul : (c * d).divisors.card ≤ c.divisors.card * d.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  let a := 2 * c.divisors.card
  have hd : d ≤ a * d.sqrt := calc
    d = (c * d).divisors.card := h
    _ ≤ c.divisors.card * d.divisors.card := hmul
    _ ≤ c.divisors.card * (2 * d.sqrt) :=
      Nat.mul_le_mul_left _ (card_divisors_le_twice_sqrt d)
    _ = a * d.sqrt := by dsimp [a]; ac_rfl
  have hs : d.sqrt ≤ a := by
    by_contra! hlt
    have hpos : 0 < d.sqrt := Nat.zero_le a |>.trans_lt hlt
    exact (not_lt_of_ge ((Nat.sqrt_le d).trans hd)) (mul_lt_mul_of_pos_right hlt hpos)
  exact hd.trans (by simpa only [pow_two] using Nat.mul_le_mul_left a hs)

-- Compute τ from a list of prime factors, in any order.
private theorem card_from_factors {n : ℕ} (hn : n ≠ 0) {l : List ℕ}
    (h : n.primeFactorsList.Perm l) :
    n.divisors.card = (l.dedup.map (fun p => l.count p + 1)).prod := by
  have hset : n.primeFactorsList.toFinset = l.dedup.toFinset := by
    ext p
    simpa only [List.mem_toFinset, List.mem_dedup] using h.mem_iff
  rw [Nat.card_divisors hn, ← Nat.toFinset_factors, hset,
    List.prod_toFinset _ (List.nodup_dedup _)]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [← Nat.primeFactorsList_count_eq, h.count_eq p]

private theorem card_from_append {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    (c * d).divisors.card =
      ((c.primeFactorsList ++ d.primeFactorsList).dedup.map
        (fun p => (c.primeFactorsList ++ d.primeFactorsList).count p + 1)).prod :=
  card_from_factors (Nat.mul_pos hc hd).ne'
    (Nat.perm_primeFactorsList_mul hc.ne' hd.ne')

-- The certificate enumerates every possible positive quotient, then maps it to n.
private theorem solutions_eq_list {c B : ℕ} {s : List ℕ} (hc : 0 < c)
    (hB : (2 * c.divisors.card)^2 ≤ B)
    (hcert : ((List.range (B + 1)).filter (fun d =>
      let l := c.primeFactorsList ++ d.primeFactorsList
      decide (0 < d ∧ d = (l.dedup.map (fun p => l.count p + 1)).prod))).map
        (fun d => c * d) = s) :
    solutions c = (s.toFinset : Set ℕ) := by
  rw [← hcert]
  ext n
  change (0 < n ∧ n = c * n.divisors.card) ↔ _
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, he⟩
    let d := n.divisors.card
    have he' : n = c * d := he
    have hd : 0 < d := by
      by_contra! h
      have : d = 0 := by omega
      simp [this] at he'
      omega
    have h : d = (c * d).divisors.card := congrArg (fun m : ℕ => m.divisors.card) he'
    exact ⟨d, ⟨Nat.lt_succ_of_le ((quotient_bound h).trans hB), hd,
      h.trans (card_from_append hc hd)⟩, he'.symm⟩
  · rintro ⟨d, ⟨_, hd, he⟩, rfl⟩
    exact ⟨Nat.mul_pos hc hd, congrArg (c * ·) (he.trans (card_from_append hc hd).symm)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma bounded_frequencies : H1 := by
  have h18 := solutions_eq_list (c := 18) (B := 144) (s := []) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h4 := solutions_eq_list (c := 4) (B := 36) (s := [36]) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h1 := solutions_eq_list (c := 1) (B := 4) (s := [1, 2]) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h3 := solutions_eq_list (c := 3) (B := 16) (s := [9, 18, 24]) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h11264 := solutions_eq_list (c := 11264) (B := 1936)
    (s := [360448, 585728, 630784, 1115136]) (by decide)
    (by rw [card_from_factors (l := (11264 : ℕ).primeFactorsList) (by decide)
      (List.Perm.refl _)]; decide +kernel) (by decide +kernel)
  exact ⟨by simpa using h18, by simpa using h4, by simpa using h1,
    by simpa using h3, by simpa using h11264⟩

-- Split the requested frequency at five. Below five the exact sets give the counts.
theorem main : H1 → H2 → type_of% @OMA.S_mo_467751.main := by
  intro hsmall hlarge k
  by_cases hk : 5 ≤ k
  · exact hlarge k hk
  · rcases hsmall with ⟨h0, h1, h2, h3, h4⟩
    interval_cases k
    · exact ⟨18, by decide, by simp [h0]⟩
    · exact ⟨4, by decide, by simp [h1]⟩
    · exact ⟨1, by decide, by
        rw [h2]
        norm_num [Set.ncard_insert_of_notMem]⟩
    · exact ⟨3, by decide, by
        rw [h3]
        norm_num [Set.ncard_insert_of_notMem]⟩
    · exact ⟨11264, by decide, by
        rw [h4]
        norm_num [Set.ncard_insert_of_notMem]⟩

end OMA.R_mo_467751_R1
