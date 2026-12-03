import OMAStatements.S_oeis_a349295

-- Reduction oeis-a349295.R1 of A349295: a(n) is the number of ordered 6-tuples (a1,a2,a3,a4,a5,a6) having all terms in {1,...,n} such that there exists a tetrahedron ABCD
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a349295_R1

open OMA.S_oeis_a349295

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder

private theorem sylvester_three (a b c u v w : ℝ) :
    (!![a, u, v; u, b, w; v, w, c] : Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      0 < a ∧ 0 < a * b - u ^ 2 ∧
        0 < a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a, u, v; u, b, w; v, w, c]
  change M.PosDef ↔ _
  have hq (x : Fin 3 → ℝ) :
      star x ⬝ᵥ (M *ᵥ x) =
        a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2 +
          2 * u * x 0 * x 1 + 2 * v * x 0 * x 2 + 2 * w * x 1 * x 2 := by
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  constructor
  · intro hm
    have ha : 0 < a := by
      have hp := hm.dotProduct_mulVec_pos (x := ![1, 0, 0]) (by
        intro he
        have := congrFun he 0
        norm_num at this)
      rw [hq] at hp
      simpa using hp
    have hb : 0 < a * b - u ^ 2 := by
      have hp := hm.dotProduct_mulVec_pos (x := ![-u / a, 1, 0]) (by
        intro he
        have := congrFun he 1
        norm_num at this)
      rw [hq] at hp
      change 0 < a * (-u / a)^2 + b * (1 : ℝ)^2 + c * (0 : ℝ)^2 +
        2*u*(-u/a)*1 + 2*v*(-u/a)*0 + 2*w*1*0 at hp
      have he : (a * (-u / a)^2 + b * (1 : ℝ)^2 + c * (0 : ℝ)^2 +
          2*u*(-u/a)*1 + 2*v*(-u/a)*0 + 2*w*1*0) = (a * b - u^2) / a := by
        field_simp
        ring
      rw [he] at hp
      exact (div_pos_iff_of_pos_right ha).mp hp
    have hc := hm.det_pos
    change 0 < M.det at hc
    rw [Matrix.det_fin_three] at hc
    simp [M] at hc
    exact ⟨ha, hb, by linear_combination hc⟩
  · rintro ⟨ha, hb, hc⟩
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · change Mᴴ = M
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    · intro x hx
      rw [hq]
      let l₁ := x 0 + u / a * x 1 + v / a * x 2
      let l₂ := x 1 + (a * w - u * v) / (a * b - u ^ 2) * x 2
      let d := a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2
      let e := a * b - u ^ 2
      have he : 0 < e := hb
      have hd : 0 < d := hc
      have hr : a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2 +
          2 * u * x 0 * x 1 + 2 * v * x 0 * x 2 + 2 * w * x 1 * x 2 =
          a * l₁^2 + (e/a) * l₂^2 + (d/e) * (x 2)^2 := by
        dsimp [l₁, l₂, d, e]
        field_simp [ha.ne', hb.ne']
        ring
      rw [hr]
      have h₁ : 0 ≤ a * l₁^2 := by positivity
      have h₂ : 0 ≤ (e/a) * l₂^2 := by positivity
      have h₃ : 0 ≤ (d/e) * (x 2)^2 := by positivity
      by_cases hz : x 2 = 0
      · by_cases hy : x 1 = 0
        · have hx' : x 0 ≠ 0 := by
            intro h
            apply hx
            ext i
            fin_cases i <;> assumption
          have hpos : 0 < a * l₁^2 := by
            simpa [l₁, hz, hy] using mul_pos ha (sq_pos_of_ne_zero hx')
          linarith
        · have hpos : 0 < (e/a) * l₂^2 := by
            simpa [l₂, hz] using mul_pos (div_pos he ha) (sq_pos_of_ne_zero hy)
          linarith
      · have hpos := mul_pos (div_pos hd he) (sq_pos_of_ne_zero hz)
        linarith

private theorem affineIndependent_iff_differences (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ (fun i : Fin 3 ↦ v i.succ - v 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  symm
  refine linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 4)) ?_
  funext i
  simp [finSuccAboveEquiv_apply]

private theorem distanceGram_posDef_iff (d : Fin 4 → Fin 4 → ℝ)
    (hdiag : ∀ i, d i i = 0) (hsymm : ∀ i j, d i j = d j i)
    (hnonneg : ∀ i j, 0 ≤ d i j) :
    (let G : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
     G.PosDef) ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧ ∀ i j, dist (v i) (v j) = d i j := by
  classical
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
  change G.PosDef ↔ _
  constructor
  · intro h
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
    have hgram : Matrix.gram ℝ w = G := by
      rw [hB]
      ext i j
      simp only [w, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.star_eq_conjTranspose,
        Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hw : LinearIndependent ℝ w :=
      Matrix.linearIndependent_of_posDef_gram (hgram.symm ▸ h)
    let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 w
    have hv0 : v 0 = 0 := rfl
    have hvs (i : Fin 3) : v i.succ = w i := rfl
    refine ⟨v, (affineIndependent_iff_differences v).2 ?_, ?_⟩
    · simpa only [hv0, hvs, sub_zero] using hw
    have hinner (i j : Fin 3) :
        ⟪w i, w j⟫_ℝ = (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2 :=
      congr_fun (congr_fun hgram i) j
    have hnorm (i : Fin 3) : ‖w i‖ ^ 2 = d 0 i.succ ^ 2 := by
      have hself := hinner i i
      rw [real_inner_self_eq_norm_sq, hdiag, zero_pow (by decide : 2 ≠ 0), sub_zero] at hself
      linarith
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [hdiag]
    · rw [hv0, hvs, dist_zero_left]
      exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1 (hnorm j)
    · rw [hvs, hv0, dist_zero_right, hsymm i.succ 0]
      exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1 (hnorm i)
    · rw [hvs, hvs, dist_eq_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1
      rw [norm_sub_sq_real, hnorm, hnorm, hinner]
      ring
  · rintro ⟨v, hv, hd⟩
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ v i.succ - v 0
    have hw : LinearIndependent ℝ w := (affineIndependent_iff_differences v).1 hv
    have hgram : Matrix.gram ℝ w = G := by
      ext i j
      have hnorm (k : Fin 3) : ‖w k‖ = d 0 k.succ := by
        change ‖v k.succ - v 0‖ = d 0 k.succ
        rw [← dist_eq_norm, dist_comm, hd]
      have hdiff : ‖w i - w j‖ = d i.succ j.succ := by
        change ‖v i.succ - v 0 - (v j.succ - v 0)‖ = d i.succ j.succ
        rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hd]
      have h := norm_sub_sq_real (w i) (w j)
      rw [hnorm, hnorm, hdiff] at h
      simp only [Matrix.gram_apply, G]
      linarith
    rw [← hgram]
    exact Matrix.posDef_gram_of_linearIndependent hw

private theorem edge_criterion (l : Fin 6 → ℝ) (hl : ∀ k, 0 ≤ l k) :
    (!![2 * l 0 ^ 2, l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2;
        l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, 2 * l 1 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2;
        l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2, 2 * l 5 ^ 2] :
      Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧
        dist (v 0) (v 1) = l 0 ∧ dist (v 0) (v 2) = l 1 ∧ dist (v 1) (v 2) = l 2 ∧
        dist (v 2) (v 3) = l 3 ∧ dist (v 1) (v 3) = l 4 ∧ dist (v 0) (v 3) = l 5 := by
  let d : Fin 4 → Fin 4 → ℝ :=
    ![![0, l 0, l 1, l 5], ![l 0, 0, l 2, l 4], ![l 1, l 2, 0, l 3], ![l 5, l 4, l 3, 0]]
  have hdiag : ∀ i, d i i = 0 := by
    intro i
    fin_cases i <;> rfl
  have hsymm : ∀ i j, d i j = d j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hnonneg : ∀ i j, 0 ≤ d i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [d, hl]
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
  have hG : (2 : ℝ) • G =
      !![2 * l 0 ^ 2, l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2;
        l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, 2 * l 1 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2;
        l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2, 2 * l 5 ^ 2] := by
    ext i j
    change (2 : ℝ) * G i j = _
    fin_cases i <;> fin_cases j <;> norm_num [G, d] <;> ring
  have hscale : ((2 : ℝ) • G).PosDef ↔ G.PosDef := by
    constructor
    · intro h
      have h' := h.smul (show 0 < (2 : ℝ)⁻¹ by norm_num)
      simpa [smul_smul] using h'
    · intro h
      exact h.smul (by norm_num)
  have hdist : G.PosDef ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
        AffineIndependent ℝ v ∧ ∀ i j, dist (v i) (v j) = d i j :=
    distanceGram_posDef_iff d hdiag hsymm hnonneg
  rw [← hG, hscale, hdist]
  constructor
  · rintro ⟨v, hv, hd⟩
    exact ⟨v, hv, hd 0 1, hd 0 2, hd 1 2, hd 2 3, hd 1 3, hd 0 3⟩
  · rintro ⟨v, hv, h01, h02, h12, h23, h13, h03⟩
    refine ⟨v, hv, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | assumption | (rw [dist_comm]; assumption) | simp [hdiag]

private theorem arithmeticCriterion {n : ℕ} (length : Fin 6 → Fin n) :
    IsRealizable length ↔
      let a : ℤ := (length 0).val + 1
      let b : ℤ := (length 1).val + 1
      let c : ℤ := (length 2).val + 1
      let d : ℤ := (length 3).val + 1
      let e : ℤ := (length 4).val + 1
      let f : ℤ := (length 5).val + 1
      let r := 2 * a ^ 2
      let s := 2 * b ^ 2
      let t := 2 * f ^ 2
      let u := a ^ 2 + b ^ 2 - c ^ 2
      let v := a ^ 2 + f ^ 2 - e ^ 2
      let w := b ^ 2 + f ^ 2 - d ^ 2
      0 < r * s - u ^ 2 ∧
        0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2 := by
  unfold IsRealizable
  rw [← edge_criterion (fun i ↦ ((length i).val : ℝ) + 1) (by intro i; positivity)]
  rw [sylvester_three]
  dsimp only
  constructor
  · rintro ⟨_, hminor, hdet⟩
    exact ⟨by exact_mod_cast hminor, by exact_mod_cast hdet⟩
  · rintro ⟨hminor, hdet⟩
    exact ⟨by positivity, by exact_mod_cast hminor, by exact_mod_cast hdet⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem small_counts :
    let count (n : ℕ) := Nat.card {length : Fin 6 → Fin n //
      let a : ℤ := (length 0).val + 1
      let b : ℤ := (length 1).val + 1
      let c : ℤ := (length 2).val + 1
      let d : ℤ := (length 3).val + 1
      let e : ℤ := (length 4).val + 1
      let f : ℤ := (length 5).val + 1
      let r := 2 * a ^ 2
      let s := 2 * b ^ 2
      let t := 2 * f ^ 2
      let u := a ^ 2 + b ^ 2 - c ^ 2
      let v := a ^ 2 + f ^ 2 - e ^ 2
      let w := b ^ 2 + f ^ 2 - d ^ 2
      0 < r * s - u ^ 2 ∧
        0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2}
    count 1 = 1 ∧ count 2 = 15 ∧ count 3 = 124 ∧ count 4 = 603 := by
  dsimp only
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- Strict inequalities from the end of the certified initial segment through
order 1000. The test uses only integer arithmetic. -/
def H1 : Prop :=
  let count (n : ℕ) := Nat.card {length : Fin 6 → Fin n //
    let a : ℤ := (length 0).val + 1
    let b : ℤ := (length 1).val + 1
    let c : ℤ := (length 2).val + 1
    let d : ℤ := (length 3).val + 1
    let e : ℤ := (length 4).val + 1
    let f : ℤ := (length 5).val + 1
    let r := 2 * a ^ 2
    let s := 2 * b ^ 2
    let t := 2 * f ^ 2
    let u := a ^ 2 + b ^ 2 - c ^ 2
    let v := a ^ 2 + f ^ 2 - e ^ 2
    let w := b ^ 2 + f ^ 2 - d ^ 2
    0 < r * s - u ^ 2 ∧
      0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2}
  ∀ n : ℕ, 4 ≤ n → n < 1000 → count (n + 1) * n ^ 6 < count n * (n + 1) ^ 6

/-- The strict inequalities from order 1000 onward. -/
def H2 : Prop :=
  let count (n : ℕ) := Nat.card {length : Fin 6 → Fin n //
    let a : ℤ := (length 0).val + 1
    let b : ℤ := (length 1).val + 1
    let c : ℤ := (length 2).val + 1
    let d : ℤ := (length 3).val + 1
    let e : ℤ := (length 4).val + 1
    let f : ℤ := (length 5).val + 1
    let r := 2 * a ^ 2
    let s := 2 * b ^ 2
    let t := 2 * f ^ 2
    let u := a ^ 2 + b ^ 2 - c ^ 2
    let v := a ^ 2 + f ^ 2 - e ^ 2
    let w := b ^ 2 + f ^ 2 - d ^ 2
    0 < r * s - u ^ 2 ∧
      0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2}
  ∀ n : ℕ, 1000 ≤ n → count (n + 1) * n ^ 6 < count n * (n + 1) ^ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349295.main := by
  intro hfinite htail
  let count (n : ℕ) := Nat.card {length : Fin 6 → Fin n //
    let a : ℤ := (length 0).val + 1
    let b : ℤ := (length 1).val + 1
    let c : ℤ := (length 2).val + 1
    let d : ℤ := (length 3).val + 1
    let e : ℤ := (length 4).val + 1
    let f : ℤ := (length 5).val + 1
    let r := 2 * a ^ 2
    let s := 2 * b ^ 2
    let t := 2 * f ^ 2
    let u := a ^ 2 + b ^ 2 - c ^ 2
    let v := a ^ 2 + f ^ 2 - e ^ 2
    let w := b ^ 2 + f ^ 2 - d ^ 2
    0 < r * s - u ^ 2 ∧
      0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2}
  have hc (n : ℕ) : Nat.card {length : Fin 6 → Fin n // IsRealizable length} = count n :=
    Nat.card_congr (Equiv.subtypeEquivRight arithmeticCriterion)
  have hmono (n : ℕ) (hn : 0 < n) : proportion (n + 1) < proportion n := by
    have hcross : count (n + 1) * n ^ 6 < count n * (n + 1) ^ 6 := by
      by_cases hsmall : n < 4
      · obtain ⟨h1, h2, h3, h4⟩ := small_counts
        change count 1 = 1 at h1
        change count 2 = 15 at h2
        change count 3 = 124 at h3
        change count 4 = 603 at h4
        interval_cases n <;> norm_num [h1, h2, h3, h4]
      · by_cases hcut : n < 1000
        · exact hfinite n (by omega) hcut
        · exact htail n (by omega)
    unfold proportion
    rw [hc, hc]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    apply (div_lt_div_iff₀ (pow_pos hs' _) (pow_pos hn' _)).mpr
    exact_mod_cast hcross
  refine ⟨hmono, ?_⟩
  have hanti : Antitone (fun n : ℕ => proportion (n + 1)) :=
    antitone_nat_of_succ_le (fun n => (hmono (n + 1) (by omega)).le)
  have hbounded : BddBelow (Set.range (fun n : ℕ => proportion (n + 1))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    unfold proportion
    positivity
  exact ⟨_, (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hanti hbounded)⟩

end OMA.R_oeis_a349295_R1
