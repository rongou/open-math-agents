import OMAReductions.R_Green40_green_40_variants_arbitrary_subsets_R1

-- Reduction Green40.green_40.variants.arbitrary_subsets.R1.H1.R1 of step Green40.green_40.variants.arbitrary_subsets.R1.H1
-- Credit: @Ho2ru

/-!
The exact Hamming shell of an even radius may be used in place of the ball.
Appending all r-coordinate pads to each center turns a radius-r ball cover
into an exact radius-r shell cover. The padded shell has at most twice the
original ball volume once the dimension is sufficiently large for that r.
-/

namespace OMA.R_Green40_green_40_variants_arbitrary_subsets_R1_H1_R1

open Green40 Filter Topology
open scoped Pointwise BigOperators ENNReal

-- The exact weight-r level is in bijection with the r-subsets of the coordinate set.
-- This adapts the support-cardinality argument in the existing R2 reduction by @Pixelstorm44.
private theorem weight_count (n r : ℕ) :
    (Finset.univ.filter (fun x : 𝔽₂ n => hammingNorm x = r)).card = n.choose r := by
  classical
  let supp (x : 𝔽₂ n) := Finset.univ.filter (fun i => x i ≠ 0)
  have hc : ((Finset.univ : Finset (Fin n)).powersetCard r).card = n.choose r := by
    simp [Finset.card_powersetCard]
  rw [← hc]
  apply Finset.card_bij (fun x _ => supp x)
  · intro x hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy he
    funext i
    have hm : i ∈ supp x ↔ i ∈ supp y := he ▸ Iff.rfl
    have hb : x i ≠ 0 ↔ y i ≠ 0 := by simpa [supp] using hm
    exact (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ hb
  · intro t ht
    let x : 𝔽₂ n := fun i => if i ∈ t then 1 else 0
    have he : supp x = t := by ext i; simp [supp, x]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    change (supp x).card = r
    rw [he, (Finset.mem_powersetCard.mp ht).2]

private theorem choose_le_ball (n r : ℕ) :
    n.choose r ≤ Nat.card (Green40.hammingBall n r) := by
  classical
  have he : Green40.hammingBall n r = ↑(Green40.hammingBallFinset n r) := by
    ext x
    simp [Green40.hammingBall, Green40.hammingBallFinset]
  rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset, ← weight_count]
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩

private theorem minDensity_ge (n r K : ℕ)
    (hK : ∀ C : Finset (𝔽₂ n), Green40.IsCoveringFinset n r C →
      K * 2 ^ n ≤ C.card * Nat.card (Green40.hammingBall n r)) :
    (K : ℝ≥0∞) ≤ Green40.minDensityFinset n r := by
  refine le_iInf₂ fun C hc => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
  exact_mod_cast hK C hc

private def appendEquiv (n r : ℕ) : (𝔽₂ n × 𝔽₂ r) ≃ 𝔽₂ (n+r) where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun i => x (Fin.castAdd r i), fun j => x (Fin.natAdd n j))
  left_inv := by
    rintro ⟨x, y⟩
    simp only [Fin.append_left, Fin.append_right]
  right_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ j
    · exact Fin.append_right _ _ j

private theorem append_weight {n r : ℕ} (x : 𝔽₂ n) (y : 𝔽₂ r) :
    hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  have h : (∑ i : Fin (n+r), if Fin.append x y i ≠ 0 then 1 else 0 : ℕ) =
      (∑ i : Fin n, if x i ≠ 0 then 1 else 0 : ℕ) +
      (∑ i : Fin r, if y i ≠ 0 then 1 else 0 : ℕ) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  simpa only [Finset.sum_boole, hammingNorm, Nat.cast_id] using h

private theorem exists_weight {r k : ℕ} (h : k ≤ r) :
    ∃ x : 𝔽₂ r, hammingNorm x = k := by
  let s := (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb h)
  let x : 𝔽₂ r := fun i => if i ∈ s then 1 else 0
  have he : Finset.univ.filter (fun i => x i ≠ 0) = s := by
    ext i
    simp [x]
  refine ⟨x, ?_⟩
  rw [hammingNorm, he]
  simp [s]

/-- Appending every possible pad to each center supplies the missing distance to the shell. -/
theorem exists_exact_shell_cover (n r : ℕ) (C : Finset (𝔽₂ n))
    (hC : IsCoveringFinset n r C) :
    ∃ D : Finset (𝔽₂ (n+r)), D.card = C.card * 2^r ∧
      D + Finset.univ.filter (fun x : 𝔽₂ (n+r) => hammingNorm x = r) = Finset.univ := by
  let E := appendEquiv n r
  let D := (C ×ˢ (Finset.univ : Finset (𝔽₂ r))).map E.toEmbedding
  refine ⟨D, ?_, ?_⟩
  · change ((C ×ˢ (Finset.univ : Finset (𝔽₂ r))).map E.toEmbedding).card = C.card * 2^r
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_pi_const, ZMod.card]
  · apply Finset.eq_univ_of_forall
    intro x
    let a := (E.symm x).1
    let b := (E.symm x).2
    have hx : Fin.append a b = x := E.apply_symm_apply x
    have ha : a ∈ C + hammingBallFinset n r := hC ▸ Finset.mem_univ a
    obtain ⟨c, hc, v, hv, hcv⟩ := Finset.mem_add.mp ha
    have hweight : hammingNorm v ≤ r := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hw⟩ := exists_weight (Nat.sub_le r (hammingNorm v))
    let c' := Fin.append c (b-w)
    let v' := Fin.append v w
    have hc' : c' ∈ D :=
      Finset.mem_map.mpr ⟨(c,b-w), Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩
    have hv' : v' ∈ Finset.univ.filter (fun y : 𝔽₂ (n+r) => hammingNorm y = r) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change hammingNorm (Fin.append v w) = r
      rw [append_weight, hw]
      omega
    refine Finset.mem_add.mpr ⟨c', hc', v', hv', ?_⟩
    rw [← hx]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [c', v', Pi.add_apply, Fin.append_left] using congrFun hcv j
    · simp only [c', v', Pi.add_apply, Fin.append_right, Pi.sub_apply, sub_add_cancel]

/-- Padding by r coordinates at most doubles the size of the radius-r shell in sufficiently large dimension. -/
private theorem choose_padding_le {n r : ℕ} (h : 4 * r * r + r ≤ n) :
    (n + r).choose r ≤ 2 * n.choose r := by
  by_cases hr : r = 0
  · simp [hr]
  let b : ℤ := (n : ℤ) + r
  have hrn : r ≤ n := by omega
  have hrn' : (r : ℤ) ≤ (n : ℤ) := by exact_mod_cast hrn
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hbBound : 4 * (r : ℤ) * r ≤ b := by
    have h' : 4 * r * r ≤ n + r := by omega
    dsimp [b]
    exact_mod_cast h'
  have hscaled := mul_le_mul_of_nonneg_right hbBound (pow_nonneg hb (r - 1))
  have hpow : b ^ (r - 1) * b = b ^ r := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  have hbernoulli := pow_add_mul_le_add_pow (b := -(2 * (r : ℤ))) hb
    (by dsimp [b]; omega : 0 ≤ 2 * b + -(2 * (r : ℤ))) r
  have hpowBound : b ^ r ≤ 2 * (b + -(2 * (r : ℤ))) ^ r := by
    nlinarith only [hscaled, hpow, hbernoulli]
  have hbase : b + -(2 * (r : ℤ)) ≤ ((n + 1 - r : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : r ≤ n + 1), Nat.cast_add, Nat.cast_one]
    dsimp [b]
    omega
  have hbase0 : 0 ≤ b + -(2 * (r : ℤ)) := by dsimp [b]; omega
  have hcast : ((n + r : ℕ) : ℤ) ^ r ≤ 2 * (((n + 1 - r : ℕ) : ℤ) ^ r) := by
    rw [Nat.cast_add]
    exact hpowBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase r) (by decide))
  have hnat : (n + r) ^ r ≤ 2 * (n + 1 - r) ^ r := by exact_mod_cast hcast
  have hdesc := ((n + r).descFactorial_le_pow r).trans
    (hnat.trans (Nat.mul_le_mul_left 2 (n.pow_sub_le_descFactorial r)))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_left_comm 2 r.factorial] at hdesc
  exact le_of_mul_le_mul_left hdesc (Nat.factorial_pos r)

/-- An eventually uniform density lower bound for exact even shells. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ C : Finset (𝔽₂ m),
      C + Finset.univ.filter (fun x : 𝔽₂ m => hammingNorm x = 2 * j) = Finset.univ →
      K * 2 ^ m ≤ C.card * m.choose (2 * j)

/-- A uniform factor-two bound on the effect of padding. -/
def H2 : Prop :=
  ∀ r n : ℕ, 4 * r * r + r ≤ n → (n + r).choose r ≤ 2 * n.choose r

theorem padded_volume_bound : H2 := fun _ _ hn => choose_padding_le hn

theorem main : H1 → H2 → OMA.R_Green40_green_40_variants_arbitrary_subsets_R1.H1 := by
  intro hshell hvolume
  change Tendsto (fun j : ℕ => Green40.f_tilde (2 * j)) atTop (𝓝 ⊤)
  refine ENNReal.tendsto_nhds_top_iff_nat.mpr fun k => ?_
  let K := k + 1
  filter_upwards [hshell (2 * K)] with j hj
  let r := 2 * j
  obtain ⟨N, hN⟩ := eventually_atTop.mp hj
  have hdens : ∀ᶠ n : ℕ in atTop, (K : ℝ≥0∞) ≤ Green40.minDensityFinset n r := by
    apply eventually_atTop.mpr
    refine ⟨max N (4 * r * r + r), fun n hn => minDensity_ge n r K fun C hC => ?_⟩
    obtain ⟨D, hd, hcover⟩ := exists_exact_shell_cover n r C hC
    have hlarge := hN (n + r)
      ((le_max_left N (4 * r * r + r)).trans (hn.trans (Nat.le_add_right n r))) D hcover
    change 2 * K * 2 ^ (n + r) ≤ D.card * (n + r).choose r at hlarge
    rw [hd, pow_add] at hlarge
    have hcost : 2 * K * 2 ^ n ≤ C.card * (n + r).choose r := by
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ r)
      calc
        (2 * K * 2 ^ n) * 2 ^ r = 2 * K * (2 ^ n * 2 ^ r) := by ring
        _ ≤ (C.card * 2 ^ r) * (n + r).choose r := hlarge
        _ = (C.card * (n + r).choose r) * 2 ^ r := by ring
    have hv := hvolume r n ((le_max_right N (4 * r * r + r)).trans hn)
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
    calc
      2 * (K * 2 ^ n) = 2 * K * 2 ^ n := by ring
      _ ≤ C.card * (n + r).choose r := hcost
      _ ≤ C.card * (2 * n.choose r) := Nat.mul_le_mul_left _ hv
      _ = 2 * (C.card * n.choose r) := by ring
      _ ≤ 2 * (C.card * Nat.card (Green40.hammingBall n r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_ball n r))
  have hk : (k : ℝ≥0∞) < (K : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self k
  exact hk.trans_le (le_liminf_of_le (by isBoundedDefault) hdens)

end OMA.R_Green40_green_40_variants_arbitrary_subsets_R1_H1_R1
