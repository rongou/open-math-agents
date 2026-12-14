import OMAStatements.S_mo_121961

open Finset Filter

namespace OMA.R_mo_121961_R1

open OMA.S_mo_121961

private theorem minimum_exists (n : ℕ) : ∃ c, IsMinimumCoverSize n c := by
  classical
  let Q := (univ : Finset (Fin n)).powersetCard (n / 2)
  have hQ : IsCover n Q := by
    constructor
    · intro B hB
      exact (mem_powersetCard.mp hB).2
    · intro A hA
      obtain ⟨B, hAB, hBU, hB⟩ := exists_subsuperset_card_eq
        (subset_univ A) (n := n / 2) (by omega) (by simp; omega)
      exact ⟨B, mem_powersetCard.mpr ⟨hBU, hB⟩, hAB⟩
  let p : ℕ → Prop := fun c => ∃ C, IsCover n C ∧ C.card = c
  have hp : ∃ c, p c := ⟨Q.card, Q, hQ, rfl⟩
  refine ⟨Nat.find hp, Nat.find_spec hp, ?_⟩
  exact fun C hC => Nat.find_min' hp ⟨C, hC, rfl⟩

/-- Count the covered cards by summing the number of cards within each block. -/
private theorem cover_lower {n : ℕ} (hn : 2 ≤ n) {C : Finset (Finset (Fin n))} (h : IsCover n C) :
    n.choose (n / 2 - 1) ≤ C.card * (n / 2) := by
  calc
    n.choose (n / 2 - 1) = ((univ : Finset (Fin n)).powersetCard (n / 2 - 1)).card := by
      simp
    _ ≤ (C.biUnion fun B => B.powersetCard (n / 2 - 1)).card := by
      apply card_le_card
      intro A hA
      obtain ⟨B, hB, hAB⟩ := h.2 A (mem_powersetCard.mp hA).2
      exact mem_biUnion.mpr ⟨B, hB, mem_powersetCard.mpr ⟨hAB, (mem_powersetCard.mp hA).2⟩⟩
    _ ≤ ∑ B ∈ C, (B.powersetCard (n / 2 - 1)).card := card_biUnion_le
    _ ≤ C.card * (n / 2) := by
      rw [← sum_const_nat (fun _ _ => rfl)]
      apply sum_le_sum
      intro B hB
      rw [card_powersetCard, h.1 B hB]
      rw [← Nat.choose_symm (show n / 2 - 1 ≤ n / 2 by omega),
        show n / 2 - (n / 2 - 1) = 1 by omega, Nat.choose_one_right]

/-- Take the point derivation at a point of minimum degree, as in Schönheim's
covering bound (https://doi.org/10.2140/pjm.1964.14.1405). -/
private theorem odd_link (k : ℕ) (hk : 1 ≤ k)
    {C : Finset (Finset (Fin (2 * k + 2)))} (hC : IsCover (2 * k + 2) C) :
    ∃ D : Finset (Finset (Fin (2 * k + 1))), IsCover (2 * k + 1) D ∧ 2 * D.card ≤ C.card := by
  classical
  let d (x : Fin (2 * k + 2)) := (C.filter fun B => x ∈ B).card
  have hdegrees : ∑ x : Fin (2 * k + 2), d x = C.card * (k + 1) := by
    have hd (x : Fin (2 * k + 2)) :
        d x = ∑ B ∈ C, (if x ∈ B then 1 else 0) := by
      simp [d, sum_boole]
    simp only [hd]
    rw [sum_comm]
    rw [← sum_const_nat (fun _ _ => rfl)]
    apply sum_congr rfl
    intro B hB
    rw [sum_boole]
    have heq : (univ.filter fun x => x ∈ B) = B := by ext x; simp
    rw [heq, hC.1 B hB]
    simp only [Nat.cast_id]
    omega
  have hsum : (∑ x : Fin (2 * k + 2), 2 * d x) ≤ ∑ _x : Fin (2 * k + 2), C.card := by
    rw [← mul_sum, hdegrees, sum_const_nat (fun _ _ => rfl)]
    simp only [card_univ, Fintype.card_fin]
    ring_nf
    exact le_rfl
  obtain ⟨x, -, hx⟩ := exists_le_of_sum_le univ_nonempty hsum
  let e : Fin (2 * k + 1) ↪ Fin (2 * k + 2) := ⟨x.succAbove, Fin.succAbove_right_injective⟩
  let restrict (B : Finset (Fin (2 * k + 2))) := B.preimage e e.injective.injOn
  let D := (C.filter fun B => x ∈ B).image restrict
  refine ⟨D, ⟨?_, ?_⟩, le_trans (Nat.mul_le_mul_left 2 card_image_le) hx⟩
  · intro T hT
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
    obtain ⟨hBC, hxB⟩ := mem_filter.mp hB
    have hrestrict : (restrict B).card = (B.erase x).card := by
      unfold restrict
      rw [card_preimage]
      congr 1
      ext a
      simp [e, Fin.range_succAbove, and_comm]
    rw [hrestrict, card_erase_of_mem hxB, hC.1 B hBC]
    omega
  · intro A hA
    have hn : x ∉ A.map e := by
      intro hxA
      obtain ⟨a, _, ha⟩ := mem_map.mp hxA
      exact x.succAbove_ne a ha
    have hcard : (insert x (A.map e)).card = (2 * k + 2) / 2 - 1 := by
      rw [card_insert_of_notMem hn, card_map, hA]
      omega
    obtain ⟨B, hBC, hAB⟩ := hC.2 _ hcard
    refine ⟨restrict B, mem_image.mpr ⟨B, mem_filter.mpr ⟨hBC, hAB (mem_insert_self _ _)⟩, rfl⟩, ?_⟩
    exact map_subset_iff_subset_preimage.mp
      (subset_trans (subset_insert _ _) hAB)

private theorem normalized_lower {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Finset (Fin n))} (hC : IsCover n C) :
    (n / 2 : ℕ) / ((n / 2 : ℕ) + 2 : ℝ) ≤
      (C.card : ℝ) * ((n / 2 : ℕ) : ℝ) / (n.choose (n / 2) : ℝ) := by
  let k := n / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hnk : n - (k - 1) ≤ k + 2 := by dsimp [k] at *; omega
  have hpos : 0 < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ n by dsimp [k]; omega)
  have hchoose := Nat.choose_succ_right_eq n (k - 1)
  rw [show k - 1 + 1 = k by omega] at hchoose
  have hbound : n.choose k * k ≤ C.card * k * (k + 2) := by
    rw [hchoose]
    exact mul_le_mul' (cover_lower hn hC) hnk
  change (k : ℝ) / ((k : ℝ) + 2) ≤ (C.card : ℝ) * (k : ℝ) / (n.choose k : ℝ)
  apply (div_le_div_iff₀ (by positivity) hpos).mpr
  rw [mul_comm (k : ℝ) (n.choose k : ℝ)]
  exact_mod_cast hbound

private theorem normalized_odd_le (k a b : ℕ) (h : 2 * a ≤ b) :
    (a : ℝ) * (k : ℝ) / ((2 * k + 1).choose k : ℝ) ≤
      (b : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 2).choose (k + 1) : ℝ) := by
  have hpos : 0 < ((2 * k + 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ 2 * k + 1 by omega)
  have hchoose : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega,
      Nat.choose_succ_succ', Nat.choose_symm_half]
    omega
  rw [hchoose, Nat.cast_mul, Nat.cast_ofNat]
  have ha : (2 : ℝ) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  have hab := mul_le_mul ha (show (k : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.le_succ k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hpos (by positivity)]
  calc
    (a : ℝ) * (k : ℝ) * (2 * ((2 * k + 1).choose k : ℝ)) =
        (2 * (a : ℝ) * (k : ℝ)) * ((2 * k + 1).choose k : ℝ) := by ring
    _ ≤ (b : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 * k + 1).choose k : ℝ) :=
      mul_le_mul_of_nonneg_right hab hpos.le

/-- Upper bounds in dimensions divisible by four. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ C : Finset (Finset (Fin (4 * m))), IsCover (4 * m) C ∧
      (C.card : ℝ) * ((2 * m : ℕ) : ℝ) / ((4 * m).choose (2 * m) : ℝ) < 1 + ε

/-- Upper bounds in the remaining even dimensions. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ C : Finset (Finset (Fin (4 * m + 2))), IsCover (4 * m + 2) C ∧
      (C.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / ((4 * m + 2).choose (2 * m + 1) : ℝ) < 1 + ε

theorem even_upper (h1 : H1) (h2 : H2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∃ C : Finset (Finset (Fin (2 * k))), IsCover (2 * k) C ∧
        (C.card : ℝ) * (k : ℝ) / ((2 * k).choose k : ℝ) < 1 + ε := by
  obtain ⟨N₁, hN₁⟩ := h1 ε hε
  obtain ⟨N₂, hN₂⟩ := h2 ε hε
  refine ⟨2 * max N₁ N₂, fun k hk => ?_⟩
  have h₁ : N₁ ≤ k / 2 := le_trans (le_max_left N₁ N₂) (by omega)
  have h₂ : N₂ ≤ k / 2 := le_trans (le_max_right N₁ N₂) (by omega)
  by_cases hp : k % 2 = 0
  · have heq : k = 2 * (k / 2) := by omega
    rw [heq, show 2 * (2 * (k / 2)) = 4 * (k / 2) by omega]
    exact hN₁ (k / 2) h₁
  · have heq : k = 2 * (k / 2) + 1 := by omega
    rw [heq, show 2 * (2 * (k / 2) + 1) = 4 * (k / 2) + 2 by omega]
    exact hN₂ (k / 2) h₂

theorem main : H1 → H2 → type_of% @OMA.S_mo_121961.main := by
  intro h1 h2
  let κ : ℕ → ℕ := fun n => Classical.choose (minimum_exists n)
  have hκ (n : ℕ) : IsMinimumCoverSize n (κ n) := Classical.choose_spec (minimum_exists n)
  refine ⟨κ, fun n _ => hκ n, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := even_upper h1 h2 hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨2 * (max N K + 1), fun n hn => ?_⟩
  let k := n / 2
  have hkn : N ≤ k := le_trans (le_max_left N K) (by dsimp [k]; omega)
  have hkk : K ≤ k := le_trans (le_max_right N K) (by dsimp [k]; omega)
  have hk : 1 ≤ k := by dsimp [k]; omega
  let f : ℝ := (κ n : ℝ) * (k : ℝ) / (n.choose k : ℝ)
  change dist f 1 < ε
  rw [Real.dist_eq, abs_lt]
  have hlower : (k : ℝ) / ((k : ℝ) + 2) ≤ f := by
    obtain ⟨C, hC, hcard⟩ := (hκ n).1
    simpa only [f, k, ← hcard] using normalized_lower (show 2 ≤ n by omega) hC
  have hlow : 1 - ε < f := by
    have hK' : 2 / ε < (k : ℝ) :=
      hK.trans_le (by exact_mod_cast hkk)
    have hprod : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hK'
    apply lt_of_lt_of_le _ hlower
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  have hupper : f < 1 + ε := by
    by_cases hp : n % 2 = 0
    · have heq : n = 2 * k := by dsimp [k]; omega
      obtain ⟨C, hC, hbound⟩ := hN k hkn
      have hmin : κ (2 * k) ≤ C.card := (hκ _).2 C hC
      have hle : f ≤ (C.card : ℝ) * (k : ℝ) / ((2 * k).choose k : ℝ) := by
        unfold f
        rw [heq]
        gcongr
      exact hle.trans_lt hbound
    · have heq : n = 2 * k + 1 := by dsimp [k]; omega
      have hcand := hN (k + 1) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hcand
      obtain ⟨C, hC, hbound⟩ := hcand
      obtain ⟨D, hD, hDC⟩ := odd_link k hk hC
      have hmin : κ (2 * k + 1) ≤ D.card := (hκ _).2 _ hD
      have hle := normalized_odd_le k (κ (2 * k + 1)) C.card
        ((Nat.mul_le_mul_left 2 hmin).trans hDC)
      exact (show f ≤ _ by simpa only [f, heq] using hle).trans_lt hbound
  constructor <;> linarith

end OMA.R_mo_121961_R1
