import OMAReductions.R_Green28_green_28_R2_H2_R1
import Mathlib

-- Credit: @longvvy
-- SPDX-License-Identifier: Apache-2.0

/-!
# Three-term factors in Green's problem 28

The support argument below isolates a putative fractional coefficient. The lattice
recurrence bounds it by 1/2, and integrality excludes equality. Baravelli's
trinomial theorem then excludes the remaining open interval.

Adapted from the following Apache-2.0 files in lefttosolve2/open-math-agents
at 32467802614943b390034d7ecf8db1cdd73c3a0a:
* reductions/Mathoverflow339137.mathoverflow_339137.R2.lean
  (strip bound and nonintegrality of 1/2)
* proofs/Mathoverflow339137.mathoverflow_339137.R2.H1.lean
  (OMATrinomial, including the polynomial approximation and walk estimates)

Here both arguments use the same zero-extended coefficients. The final step
uses the coefficient bounds and integrality from the imported Green reduction.
-/

namespace TrinomialStrips

private def cell (r m : ℕ) (b : ℤ → ℝ) (i : ℤ) (j : ℕ) : ℝ :=
  b (i*m+(j:ℤ)*r)

private structure Coefficients (a : ℝ) (r m : ℕ) (b c : ℤ → ℝ) : Prop where
  origin : b 0 = 1
  negative_zero : ∀ n < 0, b n = 0
  bounds : ∀ n, 0 ≤ b n ∧ b n ≤ 1
  binary : ∀ n, c n = 0 ∨ c n = 1
  convolution : ∀ n, b n + b (n-m) + a*b (n-r) = c n

section

variable {a : ℝ} {r m : ℕ} {b c : ℤ → ℝ}

/-- The convolution recurrence on the two-dimensional lattice. -/
private theorem cell_convolution (h : Coefficients a r m b c) (i : ℤ) (j : ℕ) :
    cell r m b i (j+1) + cell r m b (i-1) (j+1) + a*cell r m b i j =
      cell r m c i (j+1) := by
  have shiftM : i*m+((j+1:ℕ):ℤ)*r-m=(i-1)*m+((j+1:ℕ):ℤ)*r := by ring
  have shiftR : i*m+((j+1:ℕ):ℤ)*r-r=i*m+(j:ℤ)*r := by push_cast; ring
  simpa only [cell,shiftM,shiftR] using h.convolution (i*m+((j+1:ℕ):ℤ)*r)

private theorem positive_successor (h : Coefficients a r m b c) (ha : 0 < a) (aOne : a < 1)
    {i : ℤ} {j : ℕ} (prev : 0 < cell r m b i j) :
    cell r m c i (j+1) = 1 ∧
      (0 < cell r m b i (j+1) ∨ 0 < cell r m b (i-1) (j+1)) := by
  have row := cell_convolution h i j
  have u : 0 ≤ cell r m b i (j+1) := (h.bounds _).1
  have v : 0 ≤ cell r m b (i-1) (j+1) := (h.bounds _).1
  have pos : 0 < a * cell r m b i j := mul_pos ha prev
  have unit : cell r m b i j ≤ 1 := (h.bounds _).2
  have bound : a * cell r m b i j ≤ a := calc
    _ ≤ a*1 := mul_le_mul_of_nonneg_left unit ha.le
    _ = a := mul_one _
  have digit : cell r m c i (j+1) = 1 := by
    rcases h.binary (i*m+((j+1:ℕ):ℤ)*r) with zero | one
    · change cell r m c i (j+1) = 0 at zero
      linarith
    · exact one
  refine ⟨digit, ?_⟩
  by_contra! neither
  linarith [neither.1, neither.2]

private theorem positive_column (h : Coefficients a r m b c) (ha : 0 < a) (aOne : a < 1) :
    ∀ j : ℕ, ∃ i : ℤ, 0 < cell r m b i j := by
  intro j
  induction j with
  | zero => exact ⟨0, by simp [cell, h.origin]⟩
  | succ j ih => 
    obtain ⟨i, pos⟩ := ih
    rcases (positive_successor h ha aOne pos).2 with next | previous
    · exact ⟨i,next⟩
    · exact ⟨i-1,previous⟩

private theorem positive_row_bound (h : Coefficients a r m b c) (hm : 0 < m)
    {i : ℤ} {j : ℕ} (pos : 0 < cell r m b i j) : -((j:ℤ)*r) ≤ i := by
  by_contra! small
  have shiftNonneg : 0 ≤ (j:ℤ)*r := by positivity
  have iNonpos : i ≤ 0 := by linarith
  have mPos : (1 : ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
  have mulBound : i * (m:ℤ) ≤ i := by
    have hh := mul_nonpos_of_nonpos_of_nonneg iNonpos (sub_nonneg.mpr mPos)
    linarith
  have isNegative : i*m+(j:ℤ)*r < 0 := by linarith
  exact (ne_of_gt pos) (h.negative_zero _ isNegative)

private theorem column_bottom (h : Coefficients a r m b c) (ha : 0 < a) (aOne : a < 1)
    (hm : 0 < m) (j : ℕ) :
    ∃ i : ℤ, 0 < cell r m b i j ∧ ∀ k : ℤ, 0 < cell r m b k j → i ≤ k := by
  let lower : ℤ := -((j:ℤ)*r)
  have toRow (i : ℤ) (pos : 0 < cell r m b i j) :
      lower+((i-lower).toNat:ℤ)=i := by
    have hle := positive_row_bound h hm pos
    change lower ≤ i at hle
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have existsNat : ∃ k : ℕ, 0 < cell r m b (lower+k) j := by
    obtain ⟨i,hi⟩ := positive_column h ha aOne j
    exact ⟨(i-lower).toNat, by rwa [toRow i hi]⟩
  refine ⟨lower+Nat.find existsNat, Nat.find_spec existsNat, ?_⟩
  intro i hi
  have encoded : 0 < cell r m b (lower+(i-lower).toNat) j := by rwa [toRow i hi]
  have minimum := Nat.find_min' existsNat encoded
  have minimumInt : (Nat.find existsNat : ℤ) ≤ ((i-lower).toNat : ℤ) := by exact_mod_cast minimum
  have row := toRow i hi
  omega

private noncomputable def bottom (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) : ℤ :=
  Classical.choose (column_bottom h ha aOne hm j)

private theorem bottom_positive (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) :
    0 < cell r m b (bottom h ha aOne hm j) j :=
  (Classical.choose_spec (column_bottom h ha aOne hm j)).1

private theorem bottom_le (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {i : ℤ} {j : ℕ} (pos : 0 < cell r m b i j) :
    bottom h ha aOne hm j ≤ i :=
  (Classical.choose_spec (column_bottom h ha aOne hm j)).2 i pos

private theorem below_bottom_zero (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {i : ℤ} {j : ℕ} (lower : i < bottom h ha aOne hm j) :
    cell r m b i j = 0 := by
  by_contra! notZero
  have pos : 0 < cell r m b i j := lt_of_le_of_ne (h.bounds _).1 (Ne.symm notZero)
  exact (not_le_of_gt lower) (bottom_le h ha aOne hm pos)

private theorem bottom_antitone (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) :
    Antitone (bottom h ha aOne hm) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases (positive_successor h ha aOne (bottom_positive h ha aOne hm j)).2 with row | below
  · exact bottom_le h ha aOne hm row
  · exact (bottom_le h ha aOne hm below).trans (by omega)

private theorem cell_period (r m : ℕ) (b : ℤ → ℝ) (i : ℤ) (j : ℕ) :
    cell r m b i (j+m) = cell r m b (i+r) j := by
  unfold cell
  push_cast
  ring_nf

private theorem bottom_period (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) (j : ℕ) :
    bottom h ha aOne hm (j+m) = bottom h ha aOne hm j-r := by
  let u := bottom h ha aOne hm (j+m)
  let v := bottom h ha aOne hm j
  have uPos : 0 < cell r m b (u+r) j := by
    rw [← cell_period]
    exact bottom_positive h ha aOne hm (j+m)
  have vPos : 0 < cell r m b (v-r) (j+m) := by
    rw [cell_period,sub_add_cancel]
    exact bottom_positive h ha aOne hm j
  have left := bottom_le h ha aOne hm vPos
  have right := bottom_le h ha aOne hm uPos
  change u ≤ v-r at left
  change v ≤ u+r at right
  change u = v-r
  omega

private theorem cell_digit_upper (h : Coefficients a r m b c) (i : ℤ) (j : ℕ) :
    cell r m c i j ≤ 1 := by
  exact (h.binary (i*m+(j:ℤ)*r)).elim (fun z => by rw [cell,z]; norm_num)
    (fun o => by rw [cell,o])

private theorem cell_digit_from_below (h : Coefficients a r m b c) (ha : 0 < a)
    {i : ℤ} {j : ℕ} (pos : 0 < cell r m b (i-1) (j+1)) :
    cell r m c i (j+1) = 1 := by
  have relation := cell_convolution h i j
  have n0 : 0 ≤ cell r m b i (j+1) := (h.bounds _).1
  have n1 : 0 ≤ a * cell r m b i j := mul_nonneg ha.le (h.bounds _).1
  rcases h.binary (i*m+((j+1:ℕ):ℤ)*r) with zero | one
  · change cell r m c i (j+1) = 0 at zero
    linarith
  · exact one

/-- A strict descent moves by at least two rows and starts with entries one and zero. -/
private theorem drop_values (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hm : 0 < m) {j : ℕ}
    (drop : bottom h ha aOne hm (j+1) < bottom h ha aOne hm j) :
    bottom h ha aOne hm (j+1)+2 ≤ bottom h ha aOne hm j ∧
      cell r m b (bottom h ha aOne hm (j+1)) (j+1)=1 ∧
      cell r m b (bottom h ha aOne hm (j+1)+1) (j+1)=0 := by
  let u := bottom h ha aOne hm (j+1)
  have p : 0 < cell r m b u (j+1) := bottom_positive h ha aOne hm _
  have before : cell r m b u j = 0 := below_bottom_zero h ha aOne hm drop
  have lower : cell r m b (u-1) (j+1) = 0 := below_bottom_zero h ha aOne hm (by
    change u-1 < u
    omega)
  have relation := cell_convolution h u j
  rw [before,lower,mul_zero,add_zero,add_zero] at relation
  have first : cell r m b u (j+1)=1 := by
    rcases h.binary (u*m+((j+1:ℕ):ℤ)*r) with zero | one
    · change cell r m c u (j+1)=0 at zero
      linarith
    · exact relation.trans one
  have relation2 := cell_convolution h (u+1) j
  rw [show u+1-1=u by ring, first] at relation2
  have n0 : 0 ≤ cell r m b (u+1) (j+1) := (h.bounds _).1
  have n1 : 0 ≤ cell r m b (u+1) j := (h.bounds _).1
  have prod : 0 ≤ a * cell r m b (u+1) j := mul_nonneg ha.le n1
  have bounded := cell_digit_upper h (u+1) (j+1)
  have second : cell r m b (u+1) (j+1)=0 := by linarith
  have before2 : cell r m b (u+1) j=0 := by
    by_contra notZero
    have positive : 0 < cell r m b (u+1) j := lt_of_le_of_ne n1 (Ne.symm notZero)
    linarith [mul_pos ha positive]
  change u+2 ≤ bottom h ha aOne hm j ∧ _ ∧ _
  refine ⟨?_,first,second⟩
  by_contra! shallow
  have same : bottom h ha aOne hm j=u+1 := by change u < bottom h ha aOne hm j at drop; omega
  have oldPos := bottom_positive h ha aOne hm j
  rw [same,before2] at oldPos
  exact (lt_irrefl _) oldPos

private theorem repeated_period {s : ℕ → ℤ} {r m : ℕ}
    (period : ∀ j, s (j+m)=s j-r) (j k : ℕ) :
    s (j+k*m)=s j-(k:ℤ)*r := by
  induction k with
  | zero => simp
  | succ k ih => 
    rw [show j+(k+1)*m=(j+k*m)+m by ring, period, ih]
    push_cast
    ring

/-- Descent by r rows per m columns forces a plateau following a drop
    when every drop has depth at least two and m exceeds twice r. -/
private theorem long_plateau {s : ℕ → ℤ} {r m : ℕ}
    (hr : 0 < r) (spacing : 2 * r < m) (anti : Antitone s)
    (period : ∀ j, s (j+m)=s j-r)
    (depth : ∀ j, s (j+1) < s j → s (j+1)+2 ≤ s j) :
    ∃ j : ℕ, s (j+1) < s j ∧ ∀ k : ℕ, k ≤ 4 → s (j+1+k)=s (j+1) := by
  have firstDrop : ∃ j : ℕ, j < m ∧ s (j+1) < s j := by
    by_contra! flat
    have eq : ∀ t : ℕ, t ≤ m → s t=s 0 := by
      intro t
      induction t with
      | zero => simp
      | succ k ih => 
        intro bound
        have left : s (k+1) ≤ s k := anti (by omega)
        have right : s k ≤ s (k+1) := flat k (by omega)
        exact (le_antisymm left right).trans (ih (by omega))
    have per := period 0
    simp only [zero_add] at per
    have er : (0 : ℤ) < (r:ℤ) := by exact_mod_cast hr
    linarith [eq m le_rfl]
  by_contra absent
  have nextDrop (j : ℕ) (current : s (j+1) < s j) :
      ∃ t : ℕ, j < t ∧ t ≤ j+4 ∧ s (t+1) < s t := by
    by_contra! none
    apply absent
    refine ⟨j,current,?_⟩
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => 
      intro bound
      have left : s (j+1+(k+1)) ≤ s (j+1+k) := anti (by omega)
      have right : s (j+1+k) ≤ s (j+1+(k+1)) := by
        simpa only [Nat.add_assoc] using none (j+1+k) (by omega) (by omega)
      exact (le_antisymm left right).trans (ih (by omega))
  obtain ⟨j,_,dj⟩ := firstDrop
  have progress : ∀ k : ℕ, ∃ t : ℕ,
      j ≤ t ∧ t ≤ j+4*k ∧ s (t+1) < s t ∧ s (t+1)+2*(k:ℤ) ≤ s (j+1) := by
    intro k
    induction k with
    | zero => exact ⟨j,by omega,by omega,dj,by simp⟩
    | succ k ih => 
      obtain ⟨t,tLow,tHigh,dt,ds⟩ := ih
      obtain ⟨v,vLow,vHigh,dv⟩ := nextDrop t dt
      refine ⟨v,by omega,by omega,dv,?_⟩
      have shallow : s v ≤ s (t+1) := anti (by omega)
      have dd := depth v dv
      push_cast
      linarith
  obtain ⟨k,_,atMost,_,deep⟩ := progress m
  have laterLower : s (j+1+4*m) ≤ s (k+1) := anti (by omega)
  have afterFour := repeated_period period (j+1) 4
  norm_num at afterFour
  have tooLarge : 2*(r:ℤ) < (m:ℤ) := by exact_mod_cast spacing
  linarith

/-- Two steps at the bottom of a plateau force the middle coefficient to be
    at most one half. This part uses only the coefficient recurrence. -/
theorem middle_coefficient_le_half (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (hr : 0 < r) (spacing : 2 * r < m) : a ≤ 1/2 := by
  have hm : 0 < m := by omega
  let s := bottom h ha aOne hm
  have depth (j : ℕ) (d : s (j+1) < s j) : s (j+1)+2 ≤ s j :=
    (drop_values h ha aOne hm d).1
  obtain ⟨j,dj,flat⟩ := long_plateau hr spacing (bottom_antitone h ha aOne hm)
    (bottom_period h ha aOne hm) depth
  let u := s (j+1)
  let P (k : ℕ) := cell r m b u (j+1+k)
  let Q (k : ℕ) := cell r m b (u+1) (j+1+k)
  have values := drop_values h ha aOne hm dj
  have p0 : P 0=1 := by simpa [P,u,s] using values.2.1
  have q0 : Q 0=0 := by simpa [Q,u,s] using values.2.2
  have p_pos : P 0 > 0 := by linarith
  have recurrence (k : ℕ) (kb : k+1 ≤ 4) (prior : 0 < P k) :
      P (k+1) = 1-a*P k ∧ Q (k+1) = 1-P (k+1)-a*Q k := by
    have dp : cell r m c u ((j+1+k)+1) = 1 := (positive_successor h ha aOne prior).1
    have zb : cell r m b (u-1) ((j+1+k)+1) = 0 := by
      apply below_bottom_zero h ha aOne hm
      rw [show (j+1+k)+1=j+1+(k+1) by omega,flat (k+1) kb]
      change u-1 < u
      omega
    have pRelation := cell_convolution h u (j+1+k)
    rw [zb,dp,add_zero] at pRelation
    have newP : P (k+1)=1-a*P k := by
      simp only [P,Nat.add_assoc] at *
      linarith
    have prevBound : P k ≤ 1 := (h.bounds _).2
    have nextPos : 0 < P (k+1) := by
      have aa : a*P k ≤ a := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left prevBound ha.le
      linarith
    have qDigit : cell r m c (u+1) ((j+1+k)+1) = 1 :=
      cell_digit_from_below h ha (by simpa [P,Nat.add_assoc] using nextPos)
    have qRelation := cell_convolution h (u+1) (j+1+k)
    rw [qDigit,show u+1-1=u by ring] at qRelation
    have qRelation' : Q (k+1)+P (k+1)+a*Q k=1 := by
      simpa only [Q,P,Nat.add_assoc] using qRelation
    exact ⟨newP,by linarith⟩
  obtain ⟨p1,q1⟩ := recurrence 0 (by decide) p_pos
  have pp1 : P 1=1-a := by simpa [p0] using p1
  have qq1 : Q 1=a := by simpa only [pp1,q0,mul_zero,sub_zero,sub_sub_cancel] using q1
  obtain ⟨p2,q2⟩ := recurrence 1 (by decide) (by linarith)
  rw [pp1] at p2
  rw [p2,qq1] at q2
  have identity : Q 2=a*(1-2*a) := by rw [q2]; ring
  have nonneg : 0 ≤ Q 2 := (h.bounds _).1
  rw [identity] at nonneg
  have := nonneg_of_mul_nonneg_right nonneg ha
  linarith

/-- Reflection exchanges the two gaps in the trinomial. -/
private theorem reflected (h : Coefficients a r m b c) (rle : r ≤ m) (N : ℤ)
    (last : b N=1) (after : ∀ n > N, b n=0) :
    Coefficients a (m-r) m (fun n => b (N-n)) (fun n => c (N+m-n)) := by
  constructor
  · simpa only [sub_zero] using last
  · intro n neg
    exact after _ (by omega)
  · intro n
    exact h.bounds _
  · intro n
    exact h.binary _
  · intro n
    have first : N-n = N+m-n-m := by ring
    have second : N-(n-(m:ℤ)) = N+m-n := by ring
    have third : N-(n-((m-r:ℕ):ℤ)) = N+m-n-r := by
      rw [Nat.cast_sub rle]
      ring
    change b (N-n)+b (N-(n-(m:ℤ)))+a*b (N-(n-((m-r:ℕ):ℤ))) = c (N+m-n)
    rw [first,second,third]
    linarith [h.convolution (N+m-n)]

private theorem central_exponent_impossible (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (rPos : 0 < r) (center : m=2*r) : False := by
  have rlt : (0 : ℤ) < (r:ℤ) := by exact_mod_cast rPos
  have mc : (m:ℤ)=2*(r:ℤ) := by exact_mod_cast center
  have hneg : b ((r:ℤ)-m)=0 := h.negative_zero _ (by omega)
  have row := h.convolution r
  rw [hneg,sub_self,h.origin,add_zero,mul_one] at row
  have n0 := (h.bounds r).1
  have dig : c r=1 := by
    rcases h.binary r with z | o
    · linarith
    · exact o
  have mid : b r=1-a := by linarith
  have row2 := h.convolution m
  have idx : (m:ℤ)-(r:ℤ)=(r:ℤ) := by omega
  rw [sub_self,h.origin,idx] at row2
  have pos : 0 < a*b r := mul_pos ha (by linarith)
  have n1 := (h.bounds m).1
  rcases h.binary m with z | o <;> linarith

/-- An arbitrary normalized trinomial with a fractional coefficient has
    middle coefficient at most one half, including both orientations. -/
theorem middle_all_positions (h : Coefficients a r m b c) (ha : 0 < a)
    (aOne : a < 1) (rPos : 0 < r) (upper : r < m)
    (N : ℤ) (last : b N=1) (after : ∀ n > N, b n=0) : a ≤ 1/2 := by
  rcases lt_trichotomy (2*r) m with small | cent | large
  · exact middle_coefficient_le_half h ha aOne rPos small
  · exact (central_exponent_impossible h ha aOne rPos cent.symm).elim
  · have r2 : 0 < m-r := by omega
    have small : 2*(m-r) < m := by omega
    exact middle_coefficient_le_half (reflected h upper.le N last after) ha aOne r2 small

end

end TrinomialStrips

private theorem half_not_integral : ¬ IsIntegral ℤ (1/2 : ℝ) := by
  intro h
  let ratToReal : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have castHalf : ratToReal (1/2 : ℚ)=(1/2 : ℝ) := by
    norm_num [ratToReal,IsScalarTower.coe_toAlgHom']
  have integralRat : IsIntegral ℤ (1/2 : ℚ) :=
    (isIntegral_algHom_iff ratToReal (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp (castHalf ▸ h)
  obtain ⟨i,eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp integralRat
  change (i : ℚ) = (1/2 : ℚ) at eq
  have double : (2 : ℚ)*(i:ℚ)=1 := by linarith
  have impossible : (2 : ℤ)*i=1 := by exact_mod_cast double
  omega

/-!
# Fractional trinomials and binary products

We use the polynomial approximation proof of the trinomial theorem of Alessandro Baravelli
(https://hexagonmath.org/2611.00674v1). The coefficient and walk estimates are adapted from
its Apache-2.0 Lean formalization (https://github.com/esonde/unfair-polynomials-conjecture/tree/main/lean/v1).
-/

noncomputable section

/- Binary products and their factors (Section 1) -/

namespace OMATrinomial

open Polynomial

def IsBinary {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  ∀ n, P.coeff n = 0 ∨ P.coeff n = 1
def NonnegativeCoeffs (P : ℝ[X]) : Prop := ∀ n, 0 ≤ P.coeff n

variable {A B : ℝ[X]}

theorem IsBinary.coeff_le_one (h : IsBinary A) (n : ℕ) : A.coeff n ≤ 1 := by
  rcases h n with h | h <;> simp [h]
/-- Each nonnegative summand of a product coefficient is bounded by that coefficient. -/
theorem coeff_pair_le_product (ha : NonnegativeCoeffs A) (hb : NonnegativeCoeffs B)
    (i j : ℕ) : A.coeff i * B.coeff j ≤ (A * B).coeff (i+j) := by
  rw [coeff_mul]
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ => A.coeff p.1 * B.coeff p.2)
    (fun p _ => mul_nonneg (ha _) (hb _))
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl :
      (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j))
theorem factor_coeff_le_one (ha : NonnegativeCoeffs A) (hb : NonnegativeCoeffs B)
    (hm : B.Monic) (hc : IsBinary (A * B)) (i : ℕ) : A.coeff i ≤ 1 := by
  have h := (coeff_pair_le_product ha hb i B.natDegree).trans (hc.coeff_le_one _)
  simpa [hm.coeff_natDegree] using h

theorem IsBinary.lifts_int (h : IsBinary A) : A ∈ lifts (algebraMap ℤ ℝ) := by
  apply (lifts_iff_coeff_lifts _).2
  intro n
  rcases h n with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
/-- Monic division over a subring computes the same cofactor after extension of scalars. -/
theorem cofactor_lifts {R : Type*} [CommRing R] (f : R →+* ℝ) (hf : Function.Injective f)
    (hm : A.Monic) (ha : A ∈ lifts f) (hc : A * B ∈ lifts f) : B ∈ lifts f := by
  obtain ⟨a, ea⟩ := (mem_lifts _).mp ha
  obtain ⟨c, ec⟩ := (mem_lifts _).mp hc
  have hma : a.Monic := hf.monic_map_iff.mpr (ea ▸ hm)
  exact (mem_lifts _).mpr ⟨c /ₘ a, by
    rw [map_divByMonic f hma, ea, ec, mul_divByMonic_cancel_left _ hm]⟩
theorem factor_coeff_integral (hm : A.Monic) (hn : B.Monic) (hc : IsBinary (A * B))
    (i : ℕ) : IsIntegral ℤ (A.coeff i) := by
  obtain ⟨c, ec⟩ := (mem_lifts _).mp hc.lifts_int
  have hinj : Function.Injective (algebraMap ℤ ℝ) := Int.cast_injective
  have hcm : c.Monic := hinj.monic_map_iff.mpr (ec ▸ hm.mul hn)
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map ℝ hcm hm
    (ec.symm ▸ dvd_mul_right A B)
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp hl i
  exact hx ▸ x.property

end OMATrinomial

/- The coefficient recurrence at integer indices -/

namespace OMATrinomial

open Polynomial

variable {R : Type*} [CommRing R]

/-- Coefficients indexed by integers, with zero extension to negative indices. -/
def coeffZ (P : R[X]) (n : ℤ) : R := if 0 ≤ n then P.coeff n.toNat else 0

@[simp] theorem coeffZ_natCast (P : R[X]) (n : ℕ) : coeffZ P n = P.coeff n := by
  simp [coeffZ]
theorem coeffZ_of_neg (P : R[X]) {n : ℤ} (hn : n < 0) : coeffZ P n = 0 := by
  simp [coeffZ, not_le_of_gt hn]

theorem IsBinary.coeffZ {P : R[X]} (h : IsBinary P) (n : ℤ) :
    coeffZ P n = 0 ∨ coeffZ P n = 1 := by
  unfold OMATrinomial.coeffZ
  split
  · exact h _
  · exact Or.inl rfl

theorem coeffZ_add (P Q : R[X]) (n : ℤ) :
    coeffZ (P+Q) n = coeffZ P n + coeffZ Q n := by
  simp only [coeffZ, coeff_add]
  split <;> simp
theorem coeffZ_C_mul (c : R) (P : R[X]) (n : ℤ) :
    coeffZ (C c * P) n = c * coeffZ P n := by
  simp only [coeffZ, coeff_C_mul]
  split <;> simp

theorem coeffZ_X_pow_mul (P : R[X]) (j : ℕ) (n : ℤ) :
    coeffZ (X ^ j * P) n = coeffZ P (n-j) := by
  simp only [coeffZ, coeff_X_pow_mul']
  split_ifs <;> first | rfl | (congr 1; omega)

noncomputable def tri (r m : ℕ) (a : R) : R[X] := trinomial 0 r m 1 a 1

theorem tri_eq (r m : ℕ) (a : R) : tri r m a = 1 + C a * X^r + X^m := by
  simp [tri, trinomial_def]
theorem recurrence (r m : ℕ) (a : R) (B : R[X]) (n : ℤ) :
    coeffZ (tri r m a * B) n = coeffZ B n + coeffZ B (n-m) + a * coeffZ B (n-r) := by
  rw [tri_eq, add_mul, add_mul, one_mul, mul_assoc]
  simp only [coeffZ_add, coeffZ_X_pow_mul, coeffZ_C_mul]
  abel

theorem not_equally_spaced {r : ℕ} {a : ℝ} {B : ℝ[X]} (hr : 0 < r)
    (ha : 0 < a) (ha' : a < 1) (hb : NonnegativeCoeffs B) (h₀ : B.coeff 0 = 1)
    (hc : IsBinary (tri r (2*r) a * B)) : False := by
  have row₁ := recurrence r (2*r) a B (r : ℤ)
  have row₂ := recurrence r (2*r) a B ((2*r : ℕ) : ℤ)
  have hn : (r : ℤ) - ↑(2*r) < 0 := by omega
  have hd : ((2*r : ℕ) : ℤ) - r = r := by omega
  simp only [coeffZ_natCast, coeffZ_of_neg B hn, sub_self, show coeffZ B 0 = 1 from h₀,
    add_zero, mul_one] at row₁
  simp only [coeffZ_natCast, sub_self, show coeffZ B 0 = 1 from h₀, hd] at row₂
  have hpos : 0 < B.coeff r := by rcases hc r with h | h <;> linarith [hb r]
  have := hc.coeff_le_one (2*r)
  linarith [hb (2*r), mul_pos ha hpos]
end OMATrinomial

/- Reduction to a fractional coefficient and oriented exponents -/

namespace OMATrinomial

open Polynomial

private theorem IsBinary.mirror {P : ℝ[X]} (h : IsBinary P) : IsBinary P.mirror := fun n => by
  rw [coeff_mirror]
  apply h
/-- The data used by the local and global parts of the contradiction. -/
structure FractionalCase where
  r : ℕ
  m : ℕ
  r_pos : 0 < r
  oriented : 2*r < m
  a : ℝ
  a_pos : 0 < a
  a_lt_half : a < 1 / 2
  B : ℝ[X]
  monic : B.Monic
  nonnegative : NonnegativeCoeffs B
  constant_one : B.coeff 0 = 1
  binary : IsBinary (tri r m a * B)

theorem FractionalCase.a_lt_one (c : FractionalCase) : c.a < 1 :=
  c.a_lt_half.trans (by norm_num)

private theorem orient {r m : ℕ} {a : ℝ} {B : ℝ[X]} (hr : 0 < r) (hm : r < m)
    (ha : 0 < a) (ha' : a < 1 / 2) (hB : B.Monic) (hn : NonnegativeCoeffs B)
    (h₀ : B.coeff 0 = 1) (hc : IsBinary (tri r m a * B)) : Nonempty FractionalCase := by
  by_cases h : 2*r < m
  · exact ⟨⟨r, m, hr, h, a, ha, ha', B, hB, hn, h₀, hc⟩⟩
  have hne : m ≠ 2*r := fun e => not_equally_spaced hr ha (ha'.trans (by norm_num)) hn h₀ (e ▸ hc)
  have ht : B.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by change B.coeff 0 ≠ 0; rw [h₀]; norm_num)
  have hmB : B.mirror.Monic := by
    rw [Monic, mirror_leadingCoeff, trailingCoeff, ht, h₀]
  have hrev := hc.mirror
  rw [mirror_mul_of_domain, tri, trinomial_mirror hr hm one_ne_zero one_ne_zero, Nat.add_zero] at hrev
  refine ⟨⟨m-r, m, by omega, by omega, a, ha, ha', B.mirror, hmB,
    fun i => by rw [coeff_mirror]; apply hn, ?_, hrev⟩⟩
  rw [coeff_mirror, ht, Nat.add_zero, revAt_le (Nat.zero_le _), Nat.sub_zero, hB.coeff_natDegree]
end OMATrinomial

/- A conjugate in the annulus, Lemma 1.2 -/

namespace OMATrinomial

open Polynomial NumberField
open scoped IntermediateField NumberField
/-- The nonzero integral norm compensates for an embedding strictly inside the unit disk. -/
theorem exists_large_embedding {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) (hne : x ≠ 0) (ι : K →ₐ[ℚ] ℂ) (hi : ‖ι x‖ < 1) :
    ∃ σ : K →ₐ[ℚ] ℂ, 1 < ‖σ x‖ := by
  classical
  by_contra! h
  let z : 𝓞 K := ⟨x, hx⟩
  have hz : z ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have hnorm : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
    change (1 : ℝ) ≤ |(Algebra.norm ℚ (z : K) : ℝ)|
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hz)
  have hprod : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖) < 1 := by
    calc
      _ < ∏ _ : K →ₐ[ℚ] ℂ, (1 : ℝ) := Finset.prod_lt_prod
        (fun σ _ => norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr hne))
        (fun σ _ => h σ) ⟨ι, Finset.mem_univ _, hi⟩
      _ = 1 := by simp
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast,
    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs] at hprod
  exact (not_lt_of_ge hnorm) hprod
/-- A finite set stable under this two-summand relation bounds the expansion by two. -/
theorem diameter_bound {lam : ℂ} (S : Finset ℂ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    (closed : ∀ x ∈ S, ∃ u ∈ S, ∃ v ∈ S, 1 - lam*x = u+v) : ‖lam‖ ≤ 2 := by
  classical
  have memPair {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : (a,b) ∈ S ×ˢ S :=
    Finset.mem_product.mpr ⟨ha,hb⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := (S ×ˢ S).exists_max_image
    (fun p : ℂ × ℂ => ‖p.1 - p.2‖) ⟨_, memPair h₁ h₀⟩
  have hdist (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) : ‖x-y‖ ≤ ‖a-b‖ :=
    hmax (x,y) (memPair hx hy)
  have hd : 1 ≤ ‖a-b‖ := by simpa using hdist 1 0 h₁ h₀
  obtain ⟨u,hu,v,hv,he⟩ := closed a (Finset.mem_product.mp hab).1
  obtain ⟨s,hs,t,ht,hf⟩ := closed b (Finset.mem_product.mp hab).2
  have hid : lam*(a-b) = (s-u)+(t-v) := by linear_combination hf - he
  have hm : ‖lam‖ * ‖a-b‖ ≤ ‖a-b‖ + ‖a-b‖ := by
    rw [← norm_mul, hid]
    exact (norm_add_le _ _).trans (add_le_add (hdist _ _ hs hu) (hdist _ _ ht hv))
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖a-b‖ by linarith)]

theorem map_tri {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (r m : ℕ) (x : K) :
    (tri r m x).map f = tri r m (f x) := by
  simp [tri_eq]

theorem map_coeffZ {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (P : K[X]) (n : ℤ) :
    coeffZ (P.map f) n = f (coeffZ P n) := by
  simp only [coeffZ, coeff_map]; split <;> simp

theorem NonnegativeCoeffs.coeffZ {P : ℝ[X]} (h : NonnegativeCoeffs P) (n : ℤ) :
    0 ≤ OMATrinomial.coeffZ P n := by
  unfold OMATrinomial.coeffZ; split; apply h; rfl
/-- A nonzero cofactor entry forces the digit one one column to its right. -/
theorem FractionalCase.digit_right (c : FractionalCase) (n : ℤ) (hn : coeffZ c.B n ≠ 0) :
    coeffZ (tri c.r c.m c.a * c.B) (n+c.r) = 1 := by
  apply (c.binary.coeffZ _).resolve_left
  rw [recurrence, add_sub_cancel_right]
  have := mul_pos c.a_pos (lt_of_le_of_ne (c.nonnegative.coeffZ n) hn.symm)
  linarith [c.nonnegative.coeffZ (n+c.r), c.nonnegative.coeffZ (n+c.r-c.m)]
/-- Every possible integer-indexed coefficient occurs in this finite set, including zero. -/
private def values (P : ℂ[X]) : Finset ℂ := by
  classical exact insert 0 (P.support.image P.coeff)
private theorem mem_values (P : ℂ[X]) (x : ℂ) : x ∈ values P ↔ ∃ n : ℤ, coeffZ P n = x := by
  classical
  simp only [values, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨n, _, rfl⟩)
    · exact ⟨-1, coeffZ_of_neg _ (by decide)⟩
    · exact ⟨n, coeffZ_natCast ..⟩
  · rintro ⟨n, rfl⟩
    by_cases hn : 0 ≤ n
    · rw [coeffZ, if_pos hn]
      by_cases h : P.coeff n.toNat = 0
      · exact Or.inl h
      · exact Or.inr ⟨_, mem_support_iff.mpr h, rfl⟩
    · exact Or.inl (coeffZ_of_neg _ (lt_of_not_ge hn))
namespace FractionalCase

abbrev field (c : FractionalCase) := ℚ⟮c.a⟯
abbrev gen (c : FractionalCase) : c.field := IntermediateField.AdjoinSimple.gen ℚ c.a

theorem integral (c : FractionalCase) : IsIntegral ℤ c.a := by
  simpa only [tri, trinomial_middle_coeff c.r_pos (show c.r < c.m by linarith [c.oriented])]
    using factor_coeff_integral (trinomial_monic (u := (1 : ℝ)) (v := c.a) c.r_pos
      (show c.r < c.m by linarith [c.oriented])) c.monic c.binary c.r
theorem lift_exists (c : FractionalCase) : ∃ D : c.field[X], D.map (algebraMap c.field ℝ) = c.B := by
  let f := algebraMap c.field ℝ
  have hm : (tri c.r c.m c.a).Monic := trinomial_monic c.r_pos (by linarith [c.oriented])
  apply (mem_lifts _).mp
  apply cofactor_lifts f f.injective hm
  · exact (mem_lifts _).mpr ⟨tri c.r c.m c.gen, map_tri ..⟩
  · apply (lifts_iff_coeff_lifts _).2
    intro n
    rcases c.binary n with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
/-- The same embedding transports all cofactor entries and preserves the product digits. -/
theorem conjugate_annulus (c : FractionalCase) :
    ∃ σ : c.field →ₐ[ℚ] ℂ, 1 < ‖σ c.gen‖ ∧ ‖σ c.gen‖ ≤ 2 := by
  let f := algebraMap c.field ℝ
  have hfa : f c.gen = c.a := rfl
  let _ : FiniteDimensional ℚ c.field := IntermediateField.adjoin.finiteDimensional c.integral.tower_top
  let _ : NumberField c.field := {}
  let ι := (Complex.ofRealHom.comp f).toRatAlgHom
  have hgen : IsIntegral ℤ c.gen := (isIntegral_algebraMap_iff f.injective).mp c.integral
  have hne : c.gen ≠ 0 := fun e => c.a_pos.ne' (by rw [← hfa, e, map_zero])
  have hi : ‖ι c.gen‖ < 1 := by
    change ‖(c.a : ℂ)‖ < 1
    simpa [Real.norm_eq_abs, abs_of_pos c.a_pos] using c.a_lt_one
  obtain ⟨σ, hσ⟩ := exists_large_embedding _ hgen hne ι hi
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨D, eD⟩ := c.lift_exists
  let E := D.map σ.toRingHom
  let C := tri c.r c.m c.gen * D
  have realC : C.map f = tri c.r c.m c.a * c.B := by
    rw [Polynomial.map_mul, map_tri, hfa, eD]
  have column (n : ℤ) : coeffZ E n ∈ values E := (mem_values ..).2 ⟨_, rfl⟩
  have e0 : coeffZ E 0 = 1 := by
    rw [map_coeffZ]
    have hz : f (coeffZ D 0) = 1 := by rw [← map_coeffZ, eD]; exact c.constant_one
    rw [f.injective (hz.trans (map_one f).symm), map_one]
  have zeroMem : 0 ∈ values E := (mem_values ..).2 ⟨-1, coeffZ_of_neg _ (by decide)⟩
  apply diameter_bound (values E) zeroMem (e0 ▸ column 0)
  intro x hx
  obtain ⟨n, rfl⟩ := (mem_values ..).1 hx
  by_cases h : coeffZ D n = 0
  · exact ⟨1, e0 ▸ column 0, 0, zeroMem, by simp [E, map_coeffZ, h]⟩
  · have hn : coeffZ c.B n ≠ 0 := by rw [← eD, map_coeffZ]; exact (_root_.map_ne_zero f).mpr h
    have hC : coeffZ C (n+c.r) = 1 := by
      apply f.injective
      rw [← map_coeffZ, realC, c.digit_right n hn, map_one]
    rw [recurrence, add_sub_cancel_right] at hC
    refine ⟨_, column (n+c.r), _, column (n+c.r-c.m), ?_⟩
    have he := congrArg σ hC
    simp only [map_add, map_mul, map_one] at he
    simp only [E, map_coeffZ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    linear_combination -he
end FractionalCase
end OMATrinomial

/- Lowest positive entries and drops (Section 2) -/

namespace OMATrinomial.FractionalCase

def entry (c : FractionalCase) (i l : ℤ) := coeffZ c.B (i*c.m+l*c.r)
def digit (c : FractionalCase) (i l : ℤ) := coeffZ (tri c.r c.m c.a*c.B) (i*c.m+l*c.r)

theorem entry_nonneg (c : FractionalCase) (i l : ℤ) : 0 ≤ c.entry i l := c.nonnegative.coeffZ _
theorem entry_le_one (c : FractionalCase) (i l : ℤ) : c.entry i l ≤ 1 := by
  have hm : (tri c.r c.m c.a).Monic := Polynomial.trinomial_monic c.r_pos (by linarith [c.oriented])
  have hn : NonnegativeCoeffs (tri c.r c.m c.a) := by
    intro n
    rw [tri_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    split_ifs <;> have := c.a_pos <;> positivity
  unfold entry coeffZ
  split
  · exact factor_coeff_le_one c.nonnegative hn hm (mul_comm (tri c.r c.m c.a) c.B ▸ c.binary) _
  · norm_num
theorem array (c : FractionalCase) (i l : ℤ) :
    c.digit i l = c.entry i l + c.entry (i-1) l + c.a*c.entry i (l-1) := by
  unfold digit entry
  rw [recurrence]
  congr 2 <;> congr 1 <;> ring

theorem binary_digit (c : FractionalCase) (i l : ℤ) : c.digit i l = 0 ∨ c.digit i l = 1 :=
  c.binary.coeffZ _

theorem entry_period (c : FractionalCase) (i l q : ℤ) :
    c.entry i (l+q*c.m) = c.entry (i+q*c.r) l := by
  unfold entry
  congr 1; ring
private theorem next_positive (c : FractionalCase) (i l : ℤ) (hp : 0 < c.entry i l) :
    0 < c.entry i (l+1) ∨ 0 < c.entry (i-1) (l+1) := by
  by_contra! h
  have h₁ := le_antisymm h.1 (c.entry_nonneg ..)
  have h₂ := le_antisymm h.2 (c.entry_nonneg ..)
  have he := c.array i (l+1)
  rw [h₁, h₂, add_sub_cancel_right, zero_add, zero_add] at he
  have hlo := mul_pos c.a_pos hp
  have hhi := mul_le_mul_of_nonneg_left (c.entry_le_one i l) c.a_pos.le
  rcases c.binary_digit i (l+1) with hh | hh <;> linarith [c.a_lt_one]
theorem exists_positive (c : FractionalCase) (l : ℤ) : ∃ i, 0 < c.entry i l := by
  have posNat (k : ℕ) : ∃ i, 0 < c.entry i k := by
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      simp [entry, coeffZ, c.constant_one]
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      rcases c.next_positive i k hi with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
  have hm : (0 : ℤ) < c.m := by exact_mod_cast (show 0 < c.m by linarith [c.oriented])
  obtain ⟨i,hi⟩ := posNat (l % c.m).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')] at hi
  refine ⟨i-l/c.m*c.r, ?_⟩
  unfold entry at hi ⊢
  have he : (i-l/c.m*c.r)*c.m+l*c.r = i*c.m+(l%c.m)*c.r := by
    linear_combination -(c.r : ℤ) * Int.emod_add_ediv_mul l (c.m : ℤ)
  rwa [he]
theorem exists_bottom (c : FractionalCase) (l : ℤ) :
    ∃ s, 0 < c.entry s l ∧ ∀ i, 0 < c.entry i l → s ≤ i := by
  apply Int.exists_least_of_bdd _ (c.exists_positive l)
  refine ⟨min 0 (-(l*c.r)), fun i hi => ?_⟩
  have hexp : 0 ≤ i*c.m+l*c.r := by
    by_contra! hh
    rw [entry, coeffZ_of_neg _ hh] at hi
    exact (lt_irrefl _ hi)
  by_cases h : 0 ≤ i
  · exact (min_le_left ..).trans h
  · apply (min_le_right ..).trans
    have hm : (1 : ℤ) ≤ c.m := by exact_mod_cast (show 1 ≤ c.m by linarith [c.oriented])
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sub_nonneg.mpr hm)]
def bottom (c : FractionalCase) (l : ℤ) := (exists_bottom c l).choose

theorem bottom_pos (c : FractionalCase) (l : ℤ) : 0 < c.entry (c.bottom l) l :=
  (exists_bottom c l).choose_spec.1

theorem bottom_le (c : FractionalCase) {i l : ℤ} (h : 0 < c.entry i l) : c.bottom l ≤ i :=
  (exists_bottom c l).choose_spec.2 i h

theorem below (c : FractionalCase) {i l : ℤ} (h : i < c.bottom l) : c.entry i l = 0 := by
  exact le_antisymm (not_lt.mp fun hp => (not_le_of_gt h) (c.bottom_le hp)) (c.entry_nonneg ..)
theorem bottom_step (c : FractionalCase) (l : ℤ) : c.bottom (l+1) ≤ c.bottom l := by
  rcases c.next_positive _ _ (c.bottom_pos l) with h | h <;> have := c.bottom_le h <;> omega

theorem bottom_period (c : FractionalCase) (l q : ℤ) :
    c.bottom (l+q*c.m) = c.bottom l - q*c.r := by
  apply le_antisymm
  · apply c.bottom_le
    rw [c.entry_period, sub_add_cancel]
    exact c.bottom_pos l
  · have h := c.bottom_pos (l+q*c.m)
    rw [c.entry_period] at h
    have := c.bottom_le h
    omega
/-- Below the previous bottom, the new entries form a binary word. -/
theorem word_binary (c : FractionalCase) {i l : ℤ} (hi : i < c.bottom (l-1)) :
    c.entry i l = 0 ∨ c.entry i l = 1 := by
  by_cases hs : c.bottom l ≤ i
  · refine Int.leInduction (motive := fun j _ => j < c.bottom (l-1) →
      c.entry j l = 0 ∨ c.entry j l = 1) ?_ ?_ i hs hi
    · intro hi
      have h := c.array (c.bottom l) l
      rw [c.below (by omega : c.bottom l-1 < c.bottom l), c.below hi, mul_zero, add_zero, add_zero] at h
      rw [← h]; apply c.binary_digit
    · intro i hs ih hi
      have h := c.array (i+1) l
      rw [add_sub_cancel_right, c.below hi, mul_zero, add_zero] at h
      rcases ih (by omega) with p | p <;> rcases c.binary_digit (i+1) l with q | q <;>
        first | left; linarith [c.entry_nonneg (i+1) l] | right; linarith
  · exact Or.inl (c.below (lt_of_not_ge hs))
theorem word_top_zero (c : FractionalCase) (l : ℤ) :
    c.entry (c.bottom (l-1)-1) l = 0 := by
  rcases c.word_binary (l := l) (i := c.bottom (l-1)-1) (by omega) with h | h
  · exact h
  · have he := c.array (c.bottom (l-1)) l
    rw [h] at he
    have hp := mul_pos c.a_pos (c.bottom_pos (l-1))
    rcases c.binary_digit (c.bottom (l-1)) l with h | h <;>
      linarith [c.entry_nonneg (c.bottom (l-1)) l]
theorem drop_depth (c : FractionalCase) {l : ℤ} (h : c.bottom l < c.bottom (l-1)) :
    c.bottom l + 2 ≤ c.bottom (l-1) := by
  by_contra! hh
  have he : c.bottom (l-1)-1 = c.bottom l := by omega
  have := c.word_top_zero l
  rw [he] at this
  linarith [c.bottom_pos l]
end OMATrinomial.FractionalCase

/- Existence and size of a widest strip -/

namespace OMATrinomial.FractionalCase

theorem bottom_antitone (c : FractionalCase) : Antitone c.bottom := by
  intro i j hij
  exact Int.leInduction (motive := fun n _ => c.bottom n ≤ c.bottom i) le_rfl
    (fun n _ ih => (c.bottom_step n).trans ih) j hij
private theorem plateau_lt_period (c : FractionalCase) {l : ℤ} {n : ℕ}
    (h : c.bottom (l+n) = c.bottom l) : n < c.m := by
  by_contra! hn
  have hp := c.bottom_period l 1
  simp only [one_mul] at hp
  have := c.bottom_antitone (show l+(c.m : ℤ) ≤ l+n by omega)
  have := c.r_pos
  omega
/-- Both drops belong to the strip. Its final column may acquire new rows below the
old bottom. -/
structure Strip (c : FractionalCase) where
  start : ℤ
  width : ℕ
  positive : 0 < width
  drop : c.bottom start < c.bottom (start-1)
  flat : ∀ k : ℕ, k < width → c.bottom (start+k) = c.bottom start
  next_drop : c.bottom (start+width) < c.bottom start
private theorem falls_by_two (c : FractionalCase) (l : ℤ) (n : ℕ) :
    c.bottom (l+n) = c.bottom l ∨ c.bottom (l+n)+2 ≤ c.bottom l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have h := c.bottom_step (l+n)
    rcases h.eq_or_lt with h | h
    · rwa [h]
    · have hh : c.bottom (l+n+1) < c.bottom (l+n+1-1) := by simpa using h
      have hh' := c.drop_depth hh
      simp only [add_sub_cancel_right] at hh'
      have := c.bottom_antitone (show l ≤ l+n by omega)
      right; omega
/-- The widest strip and its predecessor, with the quantitative bound of Section 2. -/
theorem widest_with_ratio (c : FractionalCase) : ∃ S P : Strip c,
    P.start + P.width = S.start ∧ P.width ≤ S.width ∧ 2*c.m ≤ S.width*c.r := by
  classical
  let flat (n : ℕ) := ∃ l : ℤ, c.bottom (l+n) = c.bottom l
  let L := Nat.findGreatest flat c.m
  have h0 : flat 0 := ⟨0, by simp⟩
  obtain ⟨l,hl⟩ : flat L := Nat.findGreatest_spec (Nat.zero_le _) h0
  have maxFlat {n : ℕ} {i : ℤ} (hi : c.bottom (i+n) = c.bottom i) : n ≤ L :=
    Nat.le_findGreatest (c.plateau_lt_period hi).le (show flat n from ⟨i,hi⟩)
  -- Every block of L+1 steps contains a drop. Count m such blocks using periodicity.
  let W : ℤ := ↑(L+1 : ℕ)
  have ratio : 2*c.m ≤ (L+1)*c.r := by
    have step (i : ℤ) : c.bottom (i+W)+2 ≤ c.bottom i := by
      rcases c.falls_by_two i (L+1) with eq | le
      · exact False.elim ((Nat.not_succ_le_self L) (maxFlat eq))
      · exact le
    have iter (n : ℕ) : c.bottom (W*n)+2*n ≤ c.bottom 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Nat.cast_succ, mul_add, mul_one]
        have := step (W*n)
        omega
    have h := iter c.m
    have hp := c.bottom_period 0 W
    simp only [zero_add] at hp
    rw [hp] at h
    have hwr : 2*(c.m : ℤ) ≤ W*c.r := by omega
    dsimp only [W] at hwr
    exact_mod_cast hwr
  have hleft : c.bottom l < c.bottom (l-1) := by
    have hs := c.bottom_antitone (show l-1 ≤ l by omega)
    apply lt_of_le_of_ne hs
    intro he
    have e : c.bottom (l-1+↑(L+1)) = c.bottom (l-1) := by
      rw [show l-1+↑(L+1) = l+L by omega, hl, he]
    have := maxFlat e; omega
  have hright : c.bottom (l+↑(L+1)) < c.bottom l := by
    have hs := c.bottom_antitone (show l ≤ l+↑(L+1) by omega)
    exact lt_of_le_of_ne hs (fun e => (Nat.not_succ_le_self L) (maxFlat e))
  let S : Strip c := ⟨l,L+1,by omega,hleft,fun k hk => le_antisymm
    (c.bottom_antitone (by omega)) (hl ▸ c.bottom_antitone (show l+k ≤ l+L by omega)), hright⟩
  let back (n : ℕ) := c.bottom (l-1-n) = c.bottom (l-1)
  let J := Nat.findGreatest back c.m
  have prev : back J := Nat.findGreatest_spec (Nat.zero_le _) (show back 0 by simp [back])
  have prevEq {n : ℕ} (h : back n) : c.bottom (l-1-n+n) = c.bottom (l-1-n) := by
    rw [sub_add_cancel]; exact h.symm
  have prevMax {n : ℕ} (h : back n) : n ≤ J :=
    Nat.le_findGreatest (c.plateau_lt_period (prevEq h)).le h
  let b : ℤ := l-1-J
  have pb : c.bottom b = c.bottom (l-1) := prev
  have pd : c.bottom b < c.bottom (b-1) := by
    apply lt_of_le_of_ne (c.bottom_antitone (by omega))
    intro he
    have h : back (J+1) := by
      unfold back
      rw [show l-1-↑(J+1) = b-1 by dsimp [b]; omega, ← he, pb]
    have := prevMax h; omega
  have endEq : b+↑(J+1) = l := by dsimp [b]; omega
  let P : Strip c := ⟨b,J+1,by omega,pd,fun k hk => le_antisymm
    (c.bottom_antitone (by omega)) (pb ▸ c.bottom_antitone (show b+k ≤ l-1 by dsimp [b]; omega)),
    by rw [endEq, pb]; exact hleft⟩
  exact ⟨S,P,endEq,Nat.succ_le_succ (maxFlat (prevEq prev)),ratio⟩
theorem widest (c : FractionalCase) : ∃ S P : Strip c,
    P.start + P.width = S.start ∧ P.width ≤ S.width ∧ 5 ≤ S.width := by
  obtain ⟨S, P, adjacent, maximal, ratio⟩ := c.widest_with_ratio
  refine ⟨S, P, adjacent, maximal, ?_⟩
  by_contra! h
  have := Nat.mul_le_mul_right c.r (show S.width ≤ 4 by omega)
  have := c.oriented
  omega

end OMATrinomial.FractionalCase

/- The forced four rows of a strip (Section 2) -/

namespace OMATrinomial

variable {K : Type*} [CommRing K]

def firstRow (a : K) : ℕ → K
  | 0 => 1
  | k+1 => 1-a*firstRow a k

def secondRow (a : K) : ℕ → K
  | 0 => 0
  | k+1 => a*(firstRow a k-secondRow a k)
theorem row_increments (a : K) (k : ℕ) :
    firstRow a (k+1) = firstRow a k + (-a)^(k+1) ∧
    secondRow a (k+1) = secondRow a k - (k+1)*(-a)^(k+1) := by
  induction k with
  | zero => simp [firstRow, secondRow]; ring
  | succ k ih =>
    constructor
    · rw [firstRow, ih.1, pow_succ (-a) (k+1)]
      have h : 1-a*firstRow a k = firstRow a k + (-a)^(k+1) := ih.1
      linear_combination h
    · rw [secondRow, ih.1, ih.2, pow_succ (-a) (k+1), Nat.cast_succ]
      have h : a*(firstRow a k-secondRow a k) = secondRow a k - (k+1)*(-a)^(k+1) := ih.2
      linear_combination h
theorem row_endpoints (a : K) (k : ℕ) :
    (1+a)*firstRow a k = 1+a*(-a)^k ∧
    (1+a)*secondRow a k + firstRow a k-1 = k*(-a)^(k+1) := by
  induction k with
  | zero => simp [firstRow, secondRow]
  | succ k ih =>
    rw [(row_increments a k).1, (row_increments a k).2, pow_succ (-a) (k+1),
      pow_succ (-a) k, Nat.cast_succ]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

namespace FractionalCase.Strip

variable {c : FractionalCase}
def b (S : Strip c) (j : ℤ) (k : ℕ) := c.entry (c.bottom S.start+j) (S.start+k)
def d (S : Strip c) (j : ℤ) (k : ℕ) := c.digit (c.bottom S.start+j) (S.start+k)

theorem d_binary (S : Strip c) (j : ℤ) (k : ℕ) : S.d j k = 0 ∨ S.d j k = 1 := c.binary_digit ..
theorem row (S : Strip c) (j : ℤ) (k : ℕ) :
    S.d j (k+1) = S.b j (k+1)+S.b (j-1) (k+1)+c.a*S.b j k := by
  unfold d b
  rw [c.array]
  simp only [Nat.cast_succ]
  rw [show S.start+(k+1)-1 = S.start+k by omega, show c.bottom S.start+j-1 = c.bottom S.start+(j-1) by omega]

theorem negative_before (S : Strip c) {j : ℤ} {k : ℕ} (hj : j < 0) (hk : k < S.width) :
    S.b j k = 0 := c.below (by rw [S.flat _ hk]; omega)
theorem bottom_previous (S : Strip c) :
    c.bottom (S.start+S.width-1) = c.bottom S.start := by
  have he : S.start+S.width-1 = S.start+↑(S.width-1) := by have := S.positive; omega
  rw [he, S.flat _ (by have := S.positive; omega)]

theorem lower_neighbor (S : Strip c) {k : ℕ} (hk : k ≤ S.width) : S.b (-1) k = 0 := by
  rcases hk.lt_or_eq with h | rfl
  · exact S.negative_before (by decide) h
  · have he := c.word_top_zero (S.start+S.width)
    rw [S.bottom_previous] at he
    exact he
theorem initial (S : Strip c) : S.b 0 0 = 1 ∧ S.b 1 0 = 0 := by
  have hd := c.drop_depth S.drop
  have one := (c.word_binary (l := S.start) (i := c.bottom S.start) S.drop).resolve_left
    (c.bottom_pos _).ne'
  have eq := c.array (c.bottom S.start+1) S.start
  rw [add_sub_cancel_right, one, c.below (by omega : c.bottom S.start+1 < c.bottom (S.start-1)),
    mul_zero, add_zero] at eq
  have hz : c.entry (c.bottom S.start+1) S.start = 0 := by
    rcases c.binary_digit (c.bottom S.start+1) S.start with h | h <;>
      linarith [c.entry_nonneg (c.bottom S.start+1) S.start]
  simpa [b] using And.intro one hz
theorem two_rows (S : Strip c) {k : ℕ} (hk : k ≤ S.width) :
    S.b 0 k = firstRow c.a k ∧ S.b 1 k = secondRow c.a k ∧ 0 < S.b 0 k := by
  induction k with
  | zero => exact ⟨S.initial.1, S.initial.2, S.initial.1 ▸ zero_lt_one⟩
  | succ k ih =>
    obtain ⟨hp,hq,pp⟩ := ih (by omega)
    have r₀ := S.row 0 k
    have r₁ := S.row 1 k
    norm_num only at r₀ r₁
    rw [S.lower_neighbor hk, add_zero] at r₀
    have d₀ : S.d 0 (k+1) = 1 := by
      apply (S.d_binary ..).resolve_left
      have nn : 0 ≤ S.b 0 (k+1) := c.entry_nonneg ..
      linarith [mul_pos c.a_pos pp]
    have eq₀ : S.b 0 (k+1) = 1-c.a*S.b 0 k := by linarith
    have pos₀ : 0 < S.b 0 (k+1) := by
      have hle : S.b 0 k ≤ 1 := c.entry_le_one ..
      linarith [mul_le_mul_of_nonneg_left hle c.a_pos.le, c.a_lt_one]
    have d₁ : S.d 1 (k+1) = 1 := by
      apply (S.d_binary ..).resolve_left
      have nn : 0 ≤ S.b 1 (k+1) := c.entry_nonneg ..
      have prev : 0 ≤ S.b 1 k := c.entry_nonneg ..
      linarith [mul_nonneg c.a_pos.le prev]
    exact ⟨by rw [firstRow, ← hp, eq₀], by rw [secondRow, ← hp, ← hq]; linarith, pos₀⟩
/-- All four product digits are one, including at the last column of the strip. -/
theorem four_digits (S : Strip c) {k : ℕ} (hk : k+1 ≤ S.width) :
    S.d 0 (k+1) = 1 ∧ S.d 1 (k+1) = 1 ∧ S.d 2 (k+1) = 1 ∧ S.d 3 (k+1) = 1 := by
  have half := c.a_lt_half
  have p_bounds (i : ℕ) (hi : i ≤ S.width) : 1-c.a ≤ S.b 0 i ∧ S.b 0 i ≤ 1 := by
    refine ⟨?_, c.entry_le_one ..⟩
    cases i with
    | zero => rw [S.initial.1]; linarith [c.a_pos]
    | succ i =>
      rw [(S.two_rows hi).1, firstRow, ← (S.two_rows (k := i) (by omega)).1]
      have h : S.b 0 i ≤ 1 := c.entry_le_one ..
      linarith [mul_le_mul_of_nonneg_left h c.a_pos.le]
  have q_bounds (i : ℕ) (hi : i ≤ S.width) : S.b 1 i ≤ c.a ∧ (0 < i → 0 < S.b 1 i) := by
    induction i with
    | zero => simp [S.initial.2, c.a_pos.le]
    | succ i ih =>
      have h := (ih (by omega)).1
      have ⟨pl,pu⟩ := p_bounds i (by omega)
      have ql : 0 ≤ S.b 1 i := c.entry_nonneg ..
      rw [(S.two_rows hi).2.1, secondRow, ← (S.two_rows (k := i) (by omega)).1,
        ← (S.two_rows (k := i) (by omega)).2.1]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (show S.b 0 i-S.b 1 i ≤ 1 by linarith) c.a_pos.le],
        fun _ => mul_pos c.a_pos (by linarith)⟩
  have digit_one (j : ℤ) (pos : 0 < S.b j (k+1) + S.b (j-1) (k+1) + c.a*S.b j k) :
      S.d j (k+1) = 1 := by
    apply (S.d_binary ..).resolve_left
    rw [S.row]; exact pos.ne'
  have nn (j : ℤ) (i : ℕ) : 0 ≤ S.b j i := c.entry_nonneg ..
  have pa (j : ℤ) : 0 ≤ c.a*S.b j k := mul_nonneg c.a_pos.le (nn ..)
  have hp := (S.two_rows hk).2.2
  obtain ⟨hq,qp⟩ := q_bounds (k+1) hk
  have qp' := qp (by omega)
  have d₂ : S.d 2 (k+1) = 1 := digit_one 2 (by norm_num; linarith [nn 2 (k+1), pa 2])
  have eq₂ := S.row 2 k
  norm_num only at eq₂
  have uq : S.b 2 k ≤ 1 := c.entry_le_one ..
  have pos₂ : 0 < S.b 2 (k+1) := by linarith [mul_le_mul_of_nonneg_left uq c.a_pos.le]
  exact ⟨digit_one 0 (by linarith [nn (0-1) (k+1), pa 0]),
    digit_one 1 (by norm_num; linarith [pa 1]), d₂,
    digit_one 3 (by norm_num; linarith [nn 3 (k+1), pa 3])⟩
end FractionalCase.Strip
end OMATrinomial

/- Transport of strips to one complex embedding -/

namespace OMATrinomial

open Polynomial

structure Embedded (c : FractionalCase) where
  σ : c.field →ₐ[ℚ] ℂ
  D : c.field[X]
  lift_eq : D.map (algebraMap c.field ℝ) = c.B
  large : 1 < ‖σ c.gen‖
  small : ‖σ c.gen‖ ≤ 2
theorem FractionalCase.embedded (c : FractionalCase) : Nonempty (Embedded c) := by
  obtain ⟨σ,h₁,h₂⟩ := c.conjugate_annulus
  obtain ⟨D,hD⟩ := c.lift_exists
  exact ⟨⟨σ,D,hD,h₁,h₂⟩⟩

namespace Embedded

variable {c : FractionalCase}
abbrev lam (E : Embedded c) := E.σ c.gen
abbrev cofactor (E : Embedded c) := E.D.map E.σ.toRingHom

theorem ne_zero (E : Embedded c) : E.lam ≠ 0 := by
  intro he
  have hh := E.large
  change 1 < ‖E.lam‖ at hh
  norm_num [he] at hh
theorem product_binary (E : Embedded c) : IsBinary (tri c.r c.m E.lam*E.cofactor) := by
  let C := tri c.r c.m c.gen * E.D
  have realC : C.map (algebraMap c.field ℝ) = tri c.r c.m c.a * c.B := by
    rw [Polynomial.map_mul, map_tri, E.lift_eq]; rfl
  have complexC : C.map E.σ.toRingHom = tri c.r c.m E.lam * E.cofactor := by
    rw [Polynomial.map_mul, map_tri]; rfl
  intro n
  rw [← complexC, coeff_map]
  have h := c.binary n
  rw [← realC, coeff_map] at h
  rcases h with h | h
  · left
    rw [(algebraMap c.field ℝ).injective (h.trans (map_zero _).symm), map_zero]
  · right
    rw [(algebraMap c.field ℝ).injective (h.trans (map_one _).symm), map_one]
def index (S : c.Strip) (j : ℤ) (k : ℕ) : ℤ :=
  (c.bottom S.start+j)*c.m + (S.start+k)*c.r

def v (E : Embedded c) (S : c.Strip) (j : ℤ) (k : ℕ) := coeffZ E.cofactor (index S j k)

private theorem real_entry (E : Embedded c) (S : c.Strip) (j : ℤ) (k : ℕ) :
    algebraMap c.field ℝ (coeffZ E.D (index S j k)) = S.b j k := by
  rw [← map_coeffZ, E.lift_eq]; rfl
theorem transport (E : Embedded c) {S : c.Strip} {j : ℤ} {k : ℕ} {x : c.field}
    (hx : S.b j k = algebraMap c.field ℝ x) : E.v S j k = E.σ x := by
  rw [v, map_coeffZ]
  exact congrArg E.σ ((algebraMap c.field ℝ).injective ((E.real_entry ..).trans hx))

theorem transport_zero (E : Embedded c) {S : c.Strip} {j : ℤ} {k : ℕ} (h : S.b j k = 0) :
    E.v S j k = 0 := by simpa using E.transport (x := 0) (by simpa using h)
theorem transport_one (E : Embedded c) {S : c.Strip} {j : ℤ} {k : ℕ} (h : S.b j k = 1) :
    E.v S j k = 1 := by simpa using E.transport (x := 1) (by simpa using h)
theorem row (E : Embedded c) {S : c.Strip} {j : ℤ} {k : ℕ} (hd : S.d j (k+1) = 1) :
    E.v S j (k+1)+E.v S (j-1) (k+1)+E.lam*E.v S j k = 1 := by
  let f := algebraMap c.field ℝ
  have hr : f (coeffZ E.D (index S j (k+1)) + coeffZ E.D (index S (j-1) (k+1)) +
      c.gen*coeffZ E.D (index S j k)) = f 1 := by
    simp only [f, map_add, map_mul, map_one, E.real_entry, IntermediateField.AdjoinSimple.algebraMap_gen]
    exact (S.row j k).symm.trans hd
  have he := congrArg E.σ.toRingHom (f.injective hr)
  have gen : E.σ c.gen = E.σ.toRingHom c.gen := rfl
  simpa only [v, map_coeffZ, map_add, map_mul, map_one, lam, gen] using he
theorem map_rows {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (a : K) (n : ℕ) :
    f (firstRow a n) = firstRow (f a) n ∧ f (secondRow a n) = secondRow (f a) n := by
  induction n with
  | zero => simp [firstRow, secondRow]
  | succ n ih => simp [firstRow, secondRow, ih]
theorem bottom_rows (E : Embedded c) (S : c.Strip) {n : ℕ} (hn : n ≤ S.width) :
    E.v S 0 n = firstRow E.lam n ∧ E.v S 1 n = secondRow E.lam n := by
  let f := algebraMap c.field ℝ
  obtain ⟨p,q,_⟩ := S.two_rows hn
  have h := map_rows f c.gen n
  have hσ := map_rows E.σ.toRingHom c.gen n
  exact ⟨(E.transport (p.trans h.1.symm)).trans hσ.1,
    (E.transport (q.trans h.2.symm)).trans hσ.2⟩
/-- The two parameters determined at the shared column. -/
def U (E : Embedded c) (S : c.Strip) : ℂ := ((1+E.lam)*E.v S 2 0-1)/E.lam
def V (E : Embedded c) (S : c.Strip) : ℂ := ((1+E.lam)*E.v S 3 0+E.v S 2 0-1)/E.lam

private theorem shared (E : Embedded c) {P S : c.Strip} (adj : P.start+P.width = S.start)
    {i j : ℤ} (h : c.bottom S.start+i = c.bottom P.start+j) :
    E.v S i 0 = E.v P j P.width := by simp [v, index, adj, h]
private theorem old_bottom {P S : c.Strip} (adj : P.start+P.width = S.start) :
    c.bottom (S.start-1) = c.bottom P.start := adj ▸ P.bottom_previous
private theorem adjacent_digits (S : c.Strip) {i : ℤ} (hi : c.bottom S.start+i+1 < c.bottom (S.start-1)) :
    (S.b i 0 = 0 ∧ S.b (i+1) 0 = 0) ∨ (S.b i 0 = 1 ∧ S.b (i+1) 0 = 0) ∨
    (S.b i 0 = 0 ∧ S.b (i+1) 0 = 1) := by
  have h := c.word_binary (l := S.start) (i := c.bottom S.start+i) (by omega)
  have h' := c.word_binary hi
  have he := c.array (c.bottom S.start+i+1) S.start
  have hd := c.binary_digit (c.bottom S.start+i+1) S.start
  rw [add_sub_cancel_right, c.below hi, mul_zero, add_zero] at he
  simp only [FractionalCase.Strip.b, Nat.cast_zero, add_zero, ← add_assoc]
  rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']
  rcases hd with hd | hd <;> linarith
theorem inherited (E : Embedded c) {P S : c.Strip} (adj : P.start+P.width = S.start) :
    ‖E.U S‖ ≤ ‖E.lam‖^P.width ∧ ‖E.V S‖ ≤ P.width*‖E.lam‖^P.width := by
  let L := E.lam
  let R := ‖L‖
  have hR : 1 ≤ R := E.large.le
  have hRp : 1 ≤ R^P.width := one_le_pow₀ hR
  have hv : (1 : ℝ) ≤ P.width := by exact_mod_cast P.positive
  have hV : R^P.width ≤ P.width*R^P.width := le_mul_of_one_le_left (by positivity) hv
  have hinv : ‖-(1/L)‖ ≤ 1 := by rw [norm_neg, norm_div, norm_one]; exact div_le_one_of_le₀ hR (norm_nonneg _)
  have hp := E.bottom_rows P (le_refl P.width)
  have ends := row_endpoints L P.width
  have hd := c.drop_depth S.drop
  have old := old_bottom adj
  by_cases two : c.bottom (S.start-1) = c.bottom S.start+2
  · have H := (E.shared adj (i := 2) (j := 0) (by omega)).trans hp.1
    have G := (E.shared adj (i := 3) (j := 1) (by omega)).trans hp.2
    have u : E.U S = (-L)^P.width := by
      rw [U,H, div_eq_iff E.ne_zero]; change (1+L)*_-1 = _
      linear_combination ends.1
    have v : E.V S = -P.width*(-L)^P.width := by
      rw [V,H,G, div_eq_iff E.ne_zero]; change (1+L)*_+_-1 = _
      rw [ends.2, pow_succ]; ring
    rw [u,v]; simp [L]
  by_cases three : c.bottom (S.start-1) = c.bottom S.start+3
  · have hz := c.word_top_zero S.start
    have H : E.v S 2 0 = 0 := E.transport_zero (by
      simpa [FractionalCase.Strip.b, show c.bottom (S.start-1)-1 = c.bottom S.start+2 by omega] using hz)
    have G := (E.shared adj (i := 3) (j := 0) (by omega)).trans hp.1
    have v : E.V S = (-L)^P.width := by
      rw [V,H,G,add_zero, div_eq_iff E.ne_zero]; change (1+L)*_-1 = _
      linear_combination ends.1
    refine ⟨?_, ?_⟩
    · simpa [U,H, neg_div] using hinv.trans hRp
    · simpa [v,L,R] using hV
  · have hi : c.bottom S.start+2+1 < c.bottom (S.start-1) := by omega
    have digits := adjacent_digits S hi
    norm_num only at digits
    rcases digits with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩
    · have H := E.transport_zero h
      have G := E.transport_zero g
      constructor <;> simp only [U,V,H,G,mul_zero,add_zero,zero_sub]
      · simpa [neg_div] using hinv.trans hRp
      · simpa [neg_div] using (hinv.trans hRp).trans hV
    · have H := E.transport_one h
      have G := E.transport_zero g
      simpa [U,V,H,G,E.ne_zero,L,R] using And.intro hRp (show 0 ≤ P.width*R^P.width by positivity)
    · have H := E.transport_zero h
      have G := E.transport_one g
      simpa [U,V,H,G,E.ne_zero,L,R,neg_div] using And.intro (hinv.trans hRp) (hRp.trans hV)
end Embedded
end OMATrinomial

/- The contradiction at a widest strip (Section 5)
The bounds on the filtered differences are written after multiplication by the positive
factor R^k. This keeps every exponent natural. -/

namespace OMATrinomial
/-- Quadratic coefficient of the filtered row polynomial. -/
def quad (t : ℝ) : ℕ → ℝ
  | 0 => t^2 + 2*t
  | k+1 => quad t k + (k+1) + 2*t

/-- Negative of its cubic coefficient. -/
def cubic (t : ℝ) : ℕ → ℝ
  | 0 => 2*(1+t^2)
  | k+1 => cubic t k + quad t (k+1)
theorem strip_growth {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 5 ≤ k) :
    14*(1+t) ≤ quad t k ∧ (36+6*t+14*(k-5))*(1+t) ≤ cubic t k := by
  induction k, hk using Nat.le_induction with
  | base =>
    constructor <;> norm_num [quad, cubic] <;> nlinarith [sq_nonneg (t-1)]
  | succ k hk ih =>
    have hq : 14*(1+t) ≤ quad t (k+1) := by rw [quad]; linarith [ih.1, Nat.cast_nonneg (α := ℝ) k]
    refine ⟨hq, ?_⟩
    rw [cubic, Nat.cast_succ]
    linarith [ih.2]
private theorem incompatible {k t u z : ℝ} (hk : 5 ≤ k) (ht : 0 ≤ t) (ht₃ : t ≤ 3)
    (hu : 1 < u) (huz : u*z = 26)
    (h₁ : (k+2*t)*u ≤ 27*(1+t)) (h₂ : 14 ≤ u+z)
    (h₃ : 36+6*t+14*(k-5) ≤ (2*k+2*t)*u+z) : False := by
  have hu₁₀ : u < 10 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ k+2*t by linarith)]
  have hz₁₀ : 10 < z := by
    by_contra! hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hu₁₀.le) (sub_nonneg.mpr hz)]
  have hu₃ : u < 3 := by nlinarith [mul_pos (sub_pos.mpr hz₁₀) (show 0 < u by linarith)]
  have hbudget : 10*u+z < 36 := by nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hz₁₀)]
  nlinarith [mul_nonneg (show 0 ≤ k-5+t by linarith) (sub_nonneg.mpr hu₃.le)]
/-- No width at least five can satisfy both the inherited bounds from the preceding
strip and the three global bounds on its final filtered differences. -/
theorem widest_strip_impossible {k : ℕ} {R : ℝ} {U V : ℂ} (hk : 5 ≤ k)
    (hR : 1 < R) (hR₂ : R ≤ 2) (hU : ‖U‖ ≤ R^k) (hV : ‖V‖ ≤ k*R^k)
    (h₁ : (k+2*(R^2-1))*R^k ≤ 27*R^4)
    (h₂ : ‖(quad (R^2-1) k : ℂ)+U‖ * R^k ≤ 26*R^4)
    (h₃ : ‖-(cubic (R^2-1) k : ℂ)-(k+2*((R^2-1 : ℝ) : ℂ))*U+V‖ * R^k ≤ 26*R^4) :
    False := by
  let t := R^2-1
  let u := R^(k-2)
  let z := 26/u
  have hr : 0 < R := by linarith
  have ht : 0 ≤ t := by dsimp [t]; nlinarith [mul_pos (sub_pos.mpr hR) hr]
  have ht₃ : t ≤ 3 := by dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr hR₂) (show 0 ≤ 2+R by linarith)]
  have hu : 1 < u := one_lt_pow₀ hR (by omega)
  have hu₀ : 0 < u := by linarith
  have huz : u*z = 26 := by dsimp [z]; field_simp
  have hs : R^k = u*R^2 := by rw [← Nat.sub_add_cancel (show 2 ≤ k by omega), pow_add]
  have hs₀ : R^2 = 1+t := by dsimp [t]; ring
  have hsq : 0 < R^2 := sq_pos_of_pos hr
  have hscale (p : ℝ) (h : p*R^k ≤ 26*R^4) : p ≤ z*R^2 := by
    apply le_of_mul_le_mul_right (a := u*R^2) _ (mul_pos hu₀ hsq)
    rw [← hs]
    calc
      _ ≤ 26*R^4 := h
      _ = z*R^2*R^k := by rw [hs, ← huz]; ring
  obtain ⟨g₂,g₃⟩ := strip_growth ht hk
  have qa : quad t k ≤ ‖(quad t k : ℂ)+U‖ + ‖U‖ := by
    calc
      _ ≤ ‖(quad t k : ℂ)‖ := by simpa [Real.norm_eq_abs] using le_abs_self (quad t k)
      _ = ‖((quad t k : ℂ)+U)-U‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le ..
  let e : ℂ := -(cubic t k : ℂ)-(k+2*(t : ℂ))*U+V
  have kc : 0 ≤ (k : ℝ)+2*t := by positivity
  have normK : ‖((k : ℂ)+2*(t : ℂ))‖ = (k : ℝ)+2*t := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg kc]
  have lc : cubic t k ≤ ‖e‖ + (((k : ℝ)+2*t)*‖U‖+‖V‖) := by
    have de : (cubic t k : ℂ) = -e + (-((k : ℂ)+2*(t : ℂ))*U+V) := by dsimp [e]; ring
    calc
      _ ≤ ‖(cubic t k : ℂ)‖ := by simpa [Real.norm_eq_abs] using le_abs_self (cubic t k)
      _ = _ := congrArg _ de
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (by rw [norm_neg]) ((norm_add_le ..).trans
        (by rw [norm_mul, norm_neg, normK])))
  apply incompatible (k := k) (t := t) (u := u) (z := z) (by exact_mod_cast hk) ht ht₃ hu huz
  · apply le_of_mul_le_mul_right (a := R^2) _ hsq
    calc
      _ = (k+2*t)*R^k := by rw [hs]; ring
      _ ≤ 27*R^4 := h₁
      _ = _ := by rw [← hs₀]; ring
  · apply le_of_mul_le_mul_right (a := R^2) _ hsq
    calc
      _ ≤ quad t k := hs₀ ▸ g₂
      _ ≤ _ := qa
      _ ≤ _ := add_le_add (hscale _ h₂) hU
      _ = _ := by rw [hs]; ring
  · apply le_of_mul_le_mul_right (a := R^2) _ hsq
    calc
      _ ≤ cubic t k := hs₀ ▸ g₃
      _ ≤ _ := lc
      _ ≤ _ := add_le_add (hscale _ h₃) (add_le_add (mul_le_mul_of_nonneg_left hU kc) hV)
      _ = _ := by rw [hs]; ring
end OMATrinomial

/- Successive differences in the first four rows (Sections 3 and 4) -/

namespace OMATrinomial

/-- Coefficients in increasing order modulo y^4. -/
structure Four where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ

namespace Four

theorem eq_of_coefficients {x y : Four} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

def scale (s : ℂ) (x : Four) : Four := ⟨s*x.c0,s*x.c1,s*x.c2,s*x.c3⟩
def step (x : Four) : Four := ⟨x.c0,x.c1+x.c0,x.c2+x.c1,x.c3+x.c2⟩
theorem step_injective : Function.Injective step := by
  intro x y e
  have a := congrArg Four.c0 e
  have b := congrArg Four.c1 e
  have c := congrArg Four.c2 e
  have d := congrArg Four.c3 e
  simp only [step] at a b c d
  apply eq_of_coefficients
  · exact a
  · linear_combination b - a
  · linear_combination c - b + a
  · linear_combination d - c + b - a

def filter (t : ℝ) (x : Four) : Four :=
  let s : ℂ := t
  ⟨x.c0, x.c1-2*s*x.c0, x.c2-2*s*x.c1+(s^2+2*s)*x.c0,
    x.c3-2*s*x.c2+(s^2+2*s)*x.c1-2*(1+s^2)*x.c0⟩
theorem step_scale (a : ℂ) (x : Four) : (scale a x).step = scale a x.step := by
  apply eq_of_coefficients <;> simp [scale,step] <;> ring

theorem filter_scale (t : ℝ) (a : ℂ) (x : Four) : filter t (scale a x) = scale a (filter t x) := by
  apply eq_of_coefficients <;> simp [scale,filter] <;> ring

theorem filter_step (t : ℝ) (x : Four) : (filter t x).step = filter t x.step := by
  apply eq_of_coefficients <;> simp [step,filter] <;> ring

theorem scale_scale (a b : ℂ) (x : Four) : scale a (scale b x) = scale (a*b) x := by
  apply eq_of_coefficients <;> simp [scale, mul_assoc]
def formula (t : ℝ) (U V : ℂ) (k : ℕ) : Four :=
  ⟨1,-(k+2*(t : ℂ)), (quad t k : ℂ)+U, -(cubic t k : ℂ)-(k+2*(t : ℂ))*U+V⟩

theorem formula_zero (t : ℝ) (U V : ℂ) : formula t U V 0 = filter t ⟨1,0,U,V⟩ := by
  apply eq_of_coefficients <;> simp [formula, filter, quad, cubic] <;> ring

theorem formula_succ (t : ℝ) (U V : ℂ) (k : ℕ) : (formula t U V (k+1)).step = formula t U V k := by
  apply eq_of_coefficients <;> simp [step, formula, quad, cubic] <;> ring

end Four

namespace Embedded
variable {c : FractionalCase}
def delta (E : Embedded c) (S : c.Strip) (k : ℕ) : Four :=
  let a j := E.v S j (k+1) - E.v S j k
  ⟨a 0, a 1, a 2, a 3⟩
private theorem rows (E : Embedded c) (S : c.Strip) (k : ℕ) (hk : k+1 ≤ S.width) :
    (E.v S 0 (k+1)+E.lam*E.v S 0 k = 1) ∧
    (E.v S 1 (k+1)+E.v S 0 (k+1)+E.lam*E.v S 1 k = 1) ∧
    (E.v S 2 (k+1)+E.v S 1 (k+1)+E.lam*E.v S 2 k = 1) ∧
    (E.v S 3 (k+1)+E.v S 2 (k+1)+E.lam*E.v S 3 k = 1) := by
  obtain ⟨a,b,d,e⟩ := S.four_digits hk
  have h := E.row a
  norm_num only at h
  rw [E.transport_zero (S.lower_neighbor hk), add_zero] at h
  exact ⟨h,E.row b,E.row d,E.row e⟩
theorem delta_initial (E : Embedded c) (S : c.Strip) :
    (E.delta S 0).step = Four.scale (-E.lam) ⟨1,0,E.U S,E.V S⟩ := by
  obtain ⟨a,b,d,e⟩ := E.rows S 0 S.positive
  have h₀ := E.transport_one S.initial.1
  have h₁ := E.transport_zero S.initial.2
  simp only [h₀,h₁,mul_one,mul_zero,add_zero] at a b
  apply Four.eq_of_coefficients <;> simp only [Four.step,delta,Four.scale,U,V,h₀,h₁,mul_one,mul_zero] <;>
    field_simp [E.ne_zero]
  · linear_combination a
  · linear_combination b
  · linear_combination d
  · linear_combination e
theorem delta_step (E : Embedded c) (S : c.Strip) {k : ℕ} (hk : k+2 ≤ S.width) :
    (E.delta S (k+1)).step = Four.scale (-E.lam) (E.delta S k) := by
  obtain ⟨a,b,d,e⟩ := E.rows S k (by omega)
  obtain ⟨a',b',d',e'⟩ := E.rows S (k+1) hk
  apply Four.eq_of_coefficients <;> simp only [Four.step,delta,Four.scale]
  · linear_combination a'-a
  · linear_combination b'-b
  · linear_combination d'-d
  · linear_combination e'-e
/-- The coefficients after applying the filter and omitting rows below the old bottom. -/
theorem filtered_delta (E : Embedded c) (S : c.Strip) (t : ℝ) {k : ℕ} (hk : k+1 ≤ S.width) :
    Four.filter t (E.delta S k) =
    Four.scale ((-E.lam)^(k+1)) (Four.formula t (E.U S) (E.V S) (k+1)) := by
  induction k with
  | zero =>
    apply Four.step_injective
    rw [Four.filter_step,E.delta_initial,Four.filter_scale,Four.step_scale,Four.formula_succ,
      Four.formula_zero, pow_one]
  | succ k ih =>
    apply Four.step_injective
    rw [Four.filter_step,E.delta_step S hk,Four.filter_scale,ih (by omega), Four.scale_scale,
      Four.step_scale,Four.formula_succ,pow_succ (-E.lam) (k+1),mul_comm (-E.lam)]
end Embedded
end OMATrinomial

/- The polynomial filter and the statement of Proposition 4.1 -/

namespace OMATrinomial

open Polynomial

def mask (t : ℝ) (Y : ℂ[X]) : ℂ[X] := (1-Y)^2*((1+Y)^2-C (1+(t : ℂ))*Y)^2

def GlobalBound : Prop := ∀ (r m : ℕ) (lam : ℂ) (B : ℂ[X]), 0 < r → r < m → 1 ≤ ‖lam‖ →
  IsBinary (tri r m lam * B) → ∀ N : ℤ,
    ‖coeffZ ((1-X^r)*mask (‖lam‖^2-1) (X^m)*B) N‖ < 25*‖lam‖^3
/-- Convolution by the seven coefficients of the mask. -/
def filterAt (t : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  let s : ℂ := t
  f j - 2*s*f (j-1) + (s^2+2*s)*f (j-2) - 2*(1+s^2)*f (j-3) +
    (s^2+2*s)*f (j-4) - 2*s*f (j-5) + f (j-6)

theorem filterAt_sub (t : ℝ) (f g : ℤ → ℂ) (j : ℤ) :
    filterAt t f j - filterAt t g j = filterAt t (fun i => f i-g i) j := by
  unfold filterAt; ring
theorem coeffZ_sub {K : Type*} [CommRing K] (P Q : K[X]) (n : ℤ) :
    coeffZ (P-Q) n = coeffZ P n - coeffZ Q n := by
  unfold coeffZ; split <;> simp
theorem mask_coeff (t : ℝ) (m : ℕ) (B : ℂ[X]) (i l : ℤ) :
    coeffZ (mask t (X^m)*B) (i*m+l) = filterAt t (fun j => coeffZ B (j*m+l)) i := by
  let s : ℂ := t
  have expand : mask t (X^m)*B =
      B - C (2*s)*(X^m*B) + C (s^2+2*s)*(X^(m*2)*B) - C (2*(1+s^2))*(X^(m*3)*B) +
      C (s^2+2*s)*(X^(m*4)*B) - C (2*s)*(X^(m*5)*B) + X^(m*6)*B := by
    simp only [mask, pow_mul, map_add,map_mul,map_one,map_pow, map_ofNat, s]
    ring
  rw [expand]
  simp only [coeffZ_add,coeffZ_sub,coeffZ_C_mul,coeffZ_X_pow_mul,filterAt,Nat.cast_mul,Nat.cast_ofNat,s]
  ring_nf
end OMATrinomial

/- Filtered differences along a strip and the final comparison -/

namespace OMATrinomial.Embedded

open Polynomial
variable {c : FractionalCase}
private theorem global_at (E : Embedded c) (global : GlobalBound) (S : c.Strip) (j : ℤ) (k : ℕ) :
    ‖filterAt (‖E.lam‖^2-1) (fun i => E.v S i (k+1)-E.v S i k) j‖ < 25*‖E.lam‖^3 := by
  let t := ‖E.lam‖^2-1
  let M := mask t (X^c.m)*E.cofactor
  have g := global c.r c.m E.lam E.cofactor c.r_pos (by linarith [c.oriented]) E.large.le
    E.product_binary (index S j (k+1))
  rw [mul_assoc, sub_mul, one_mul, coeffZ_sub, coeffZ_X_pow_mul] at g
  have eq : index S j (k+1) - c.r = index S j k := by simp [index,Nat.cast_succ]; ring
  rw [eq] at g
  have h (n : ℕ) : coeffZ M (index S j n) = filterAt t (fun i => E.v S i n) j := by
    rw [index, mask_coeff]
    simp only [filterAt, v, index]
    ring_nf
  change ‖coeffZ M _ - coeffZ M _‖ < _ at g
  rwa [h, h, filterAt_sub] at g
private theorem negative_step (E : Embedded c) (S : c.Strip) {k : ℕ} (hw : k+1 ≤ S.width) {j : ℤ}
    (hj : j < 0) : E.v S j (k+1)-E.v S j k = (S.b j (k+1) : ℂ) := by
  rw [E.transport_zero (S.negative_before hj (by omega : k < S.width)), sub_zero]
  rcases lt_or_eq_of_le hw with interior | last
  · have hz := S.negative_before hj interior
    rw [E.transport_zero hz, hz, Complex.ofReal_zero]
  rw [last]
  have h := c.word_binary (l := S.start+S.width) (i := c.bottom S.start+j)
    (by rw [S.bottom_previous]; omega)
  change S.b j S.width = 0 ∨ S.b j S.width = 1 at h
  rcases h with h | h
  · rw [E.transport_zero h, h]; norm_num
  · rw [E.transport_one h, h]; norm_num
/-- Norm bounds for the three possible tails below the old bottom. -/
private theorem tails {t a b d f : ℝ} (ht : 0 ≤ t)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hd : d ∈ Set.Icc 0 1) (hf : f ∈ Set.Icc 0 1) :
    |-(2*(1+t^2))*a+(t^2+2*t)*b-2*t*d+f| ≤ 2*(1+t)^2 ∧
    |(t^2+2*t)*a-2*t*b+d| ≤ (1+t)^2 ∧ |-2*t*a+b| ≤ (1+t)^2 := by
  have bound (p : ℝ) (hp : 0 ≤ p) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
      0 ≤ p*x ∧ p*x ≤ p := ⟨mul_nonneg hp hx.1, by simpa using mul_le_mul_of_nonneg_left hx.2 hp⟩
  have A := bound (2*(1+t^2)) (by positivity) ha
  have B := bound (t^2+2*t) (by positivity) hb
  have D := bound (2*t) (by positivity) hd
  have A' := bound (t^2+2*t) (by positivity) ha
  have B' := bound (2*t) (by positivity) hb
  have A'' := bound (2*t) (by positivity) ha
  simp only [abs_le]
  exact ⟨⟨by nlinarith [A.2,B.1,D.2,hf.1], by nlinarith [A.1,B.2,D.1,hf.2,sq_nonneg t]⟩,
    ⟨by nlinarith [A'.1,B'.2,hd.1,sq_nonneg t], by nlinarith [A'.2,B'.1,hd.2]⟩,
    ⟨by nlinarith [A''.2,hb.1,sq_nonneg t], by nlinarith [A''.1,hb.2,sq_nonneg t]⟩⟩
/-- Section 4 bounds the filtered row differences at every step, including the next drop. -/
theorem filtered_bounds (E : Embedded c) (global : GlobalBound) (S : c.Strip)
    {k : ℕ} (hw : k+1 ≤ S.width) :
    let R := ‖E.lam‖
    let F := Four.filter (R^2-1) (E.delta S k)
    ‖F.c1‖ ≤ 27*R^4 ∧ ‖F.c2‖ ≤ 26*R^4 ∧ ‖F.c3‖ ≤ 26*R^4 := by
  let R := ‖E.lam‖
  let t := R^2-1
  let F := Four.filter t (E.delta S k)
  let D (j : ℤ) := E.v S j (k+1)-E.v S j k
  let x (j : ℤ) := S.b j (k+1)
  have ht : 0 ≤ t := by dsimp [t,R]; nlinarith [E.large, sq_nonneg (‖E.lam‖-1)]
  have hr : 1 ≤ R := E.large.le
  have h34 : R^3 ≤ R^4 := pow_le_pow_right₀ hr (by decide)
  have he : (1+t)^2 = R^4 := by dsimp [t]; ring
  have pair (j) : x j ∈ Set.Icc 0 1 := ⟨c.entry_nonneg .., c.entry_le_one ..⟩
  obtain ⟨h₁,h₂,h₃⟩ := tails ht (pair (-2)) (pair (-3)) (pair (-4)) (pair (-5))
  let a := x (-2)
  let b := x (-3)
  let d := x (-4)
  let f := x (-5)
  let e₁ := -(2*(1+t^2))*a+(t^2+2*t)*b-2*t*d+f
  let e₂ := (t^2+2*t)*a-2*t*b+d
  let e₃ := -2*t*a+b
  have dn {j : ℤ} (hj : j < 0) : D j = (x j : ℂ) := E.negative_step S hw hj
  have dz : D (-1) = 0 := by
    rw [dn (by decide)]
    change ((S.b (-1) (k+1) : ℝ) : ℂ) = 0
    rw [S.lower_neighbor hw, Complex.ofReal_zero]
  have calc₁ : filterAt t D 1 = F.c1+e₁ := by
    norm_num [filterAt,Four.filter,F,e₁,delta,dz,dn (show (-2:ℤ)<0 by decide),
      dn (show (-3:ℤ)<0 by decide),dn (show (-4:ℤ)<0 by decide),dn (show (-5:ℤ)<0 by decide),a,b,d,f,D]
    ring
  have calc₂ : filterAt t D 2 = F.c2+e₂ := by
    norm_num [filterAt,Four.filter,F,e₂,delta,dz,dn (show (-2:ℤ)<0 by decide),
      dn (show (-3:ℤ)<0 by decide),dn (show (-4:ℤ)<0 by decide),a,b,d,D]
    ring
  have calc₃ : filterAt t D 3 = F.c3+e₃ := by
    norm_num [filterAt,Four.filter,F,e₃,delta,dz,dn (show (-2:ℤ)<0 by decide),
      dn (show (-3:ℤ)<0 by decide),a,b,D]
    ring
  have bound (z : ℂ) (e : ℝ) (j : ℤ) (h : filterAt t D j = z+e) :
      ‖z‖ ≤ 25*R^3+|e| := by
    have h' : z = filterAt t D j-e := by rw [h,add_sub_cancel_right]
    rw [h']
    exact (norm_sub_le ..).trans (add_le_add (E.global_at global S j k).le
      (by rw [Complex.norm_real,Real.norm_eq_abs]))
  change ‖F.c1‖ ≤ _ ∧ ‖F.c2‖ ≤ _ ∧ ‖F.c3‖ ≤ _
  rw [he] at h₁ h₂ h₃
  exact ⟨by linarith [bound _ _ _ calc₁], by linarith [bound _ _ _ calc₂],
    by linarith [bound _ _ _ calc₃]⟩
theorem no_fractional_case (global : GlobalBound) (c : FractionalCase) : False := by
  obtain ⟨E⟩ := c.embedded
  obtain ⟨S,P,adj,hw,h₅⟩ := c.widest
  obtain ⟨hU,hV⟩ := E.inherited adj
  let R := ‖E.lam‖
  let t := R^2-1
  have hR : 1 ≤ R := E.large.le
  have ht : 0 ≤ t := by dsimp [t]; nlinarith [sq_nonneg (R-1)]
  have hp := pow_le_pow_right₀ hR hw
  let k := S.width-1
  have he : k+1 = S.width := by dsimp [k]; omega
  obtain ⟨b₁,b₂,b₃⟩ := E.filtered_bounds global S he.le
  have hd := E.filtered_delta S t he.le
  rw [he] at hd
  change ‖(Four.filter t (E.delta S k)).c1‖ ≤ _ at b₁
  change ‖(Four.filter t (E.delta S k)).c2‖ ≤ _ at b₂
  change ‖(Four.filter t (E.delta S k)).c3‖ ≤ _ at b₃
  rw [hd] at b₁ b₂ b₃
  simp only [Four.scale,Four.formula,norm_mul,norm_pow,norm_neg] at b₁ b₂ b₃
  have hnorm : ‖(S.width : ℂ)+2*(t : ℂ)‖ = (S.width : ℝ)+2*t := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hnorm] at b₁
  exact widest_strip_impossible h₅ E.large E.small (hU.trans hp)
    (hV.trans (mul_le_mul (by exact_mod_cast hw) hp (by positivity) (by positivity)))
    (by simpa only [mul_comm (‖E.lam‖^S.width)] using b₁)
    (by simpa only [mul_comm (‖E.lam‖^S.width)] using b₂)
    (by simpa only [mul_comm (‖E.lam‖^S.width)] using b₃)
end OMATrinomial.Embedded

/- Laurent coefficients of polynomial walks (Appendix A.1) -/

namespace OMATrinomial.Walks
open Polynomial
open LaurentPolynomial (T invert)

abbrev Laurent := LaurentPolynomial ℝ
def J : Laurent := T 1 + T (-1)
def H : Laurent := T 1 - T (-1)
def walk : ℝ[X] →ₐ[ℝ] Laurent := aeval J
def moment (p : ℝ[X]) : ℝ := (walk p).coeff 0

@[simp] theorem walk_X : walk X = J := aeval_X _
@[simp] theorem walk_C (a : ℝ) : walk (C a) = LaurentPolynomial.C a := aeval_C ..
@[simp] theorem add_coeff (p q : Laurent) (i : ℤ) : (p+q).coeff i = p.coeff i+q.coeff i := rfl
@[simp] theorem sub_coeff (p q : Laurent) (i : ℤ) : (p-q).coeff i = p.coeff i-q.coeff i := rfl

theorem shift (P : Laurent) (d : ℤ) : (J*P).coeff d = P.coeff (d-1)+P.coeff (d+1) := by
  simp only [J, add_mul, add_coeff,LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  congr 1 <;> congr 1 <;> omega
theorem difference (P : Laurent) (d : ℤ) : (H*P).coeff d = P.coeff (d-1)-P.coeff (d+1) := by
  simp only [H, sub_mul, sub_coeff,LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  congr 1 <;> congr 1 <;> omega

@[simp] theorem invert_walk (p : ℝ[X]) : invert (walk p) = walk p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | monomial n a h =>
    simp [J,add_comm]
theorem constant_term (p q : Laurent) : (p*q).coeff 0 = ∑ d ∈ p.coeff.support, p.coeff d*q.coeff (-d) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp [Finsupp.sum]

theorem sum_squares (p : Laurent) : ∑' d, (p.coeff d)^2 = (p*invert p).coeff 0 := by
  rw [constant_term,tsum_eq_sum (s := p.coeff.support) (fun d hd => by rw [Finsupp.notMem_support_iff.mp hd]; norm_num)]
  simp [sq]
theorem energy (p : ℝ[X]) : ∑' d, ((walk p).coeff d)^2 = moment (p^2) := by
  rw [sum_squares,invert_walk,moment,map_pow,sq]
/-- The logarithmic derivative in the walk variable, coefficient by coefficient. -/
theorem weighted_coeff (p : ℝ[X]) (d : ℤ) :
    (d : ℝ)*(walk p).coeff d = (H*walk p.derivative).coeff d := by
  induction p using Polynomial.induction_on generalizing d with
  | C a =>
    simp only [walk_C, LaurentPolynomial.C_apply, derivative_C, map_zero, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hd <;> simp_all
  | add p q hp hq =>
    simp only [map_add,mul_add,add_coeff,hp,hq]
  | monomial n a ih =>
    let p := C a*X^n
    have hpow : C a * X ^ (n + 1) = p * X := by
      dsimp [p]
      rw [pow_succ, mul_assoc]
    simp only [hpow]
    have commute' : H*(walk p.derivative*J) = J*(H*walk p.derivative) := by ring
    have deriv : (p * X).derivative = p.derivative * X + p := by
      simp only [derivative_mul, derivative_X, mul_one]
    rw [deriv]
    simp only [map_add, map_mul, walk_X, mul_add, commute', add_coeff]
    rw [mul_comm (walk p) J]
    rw [shift (walk p) d, shift (H * walk p.derivative) d, difference (walk p) d]
    have left := ih (d-1)
    have right := ih (d+1)
    change ((d-1 : ℤ) : ℝ)*(walk p).coeff (d-1) = _ at left
    change ((d+1 : ℤ) : ℝ)*(walk p).coeff (d+1) = _ at right
    push_cast at left right
    linear_combination left + right
theorem step_product : (T 1 : Laurent)*T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]; norm_num

private theorem H_square : H^2 = J^2-4 := by
  unfold H J
  linear_combination -4 * step_product
theorem difference_energy (p : ℝ[X]) :
    ∑' d : ℤ, ((H*walk p).coeff d)^2 = moment ((4-X^2)*p^2) := by
  rw [sum_squares,moment]
  simp only [map_mul,map_sub,map_pow,map_ofNat,walk_X,invert_walk]
  have hinv : invert H = -H := by simp [H]
  rw [hinv]
  have h : (H*walk p)*(-H*walk p) = -H^2*(walk p)^2 := by ring
  rw [h,H_square]; ring_nf
end OMATrinomial.Walks

/- Positivity of the walk functional on the interval [-2,2] -/

namespace OMATrinomial.Walks

open Polynomial
open LaurentPolynomial (T invert)

private inductive Squares : Laurent → Prop
  | term (h : Laurent) : Squares (h*invert h)
  | add {p q} : Squares p → Squares q → Squares (p+q)
private theorem Squares.mul {p q : Laurent} (hp : Squares p) (hq : Squares q) : Squares (p*q) := by
  induction hp with
  | add h h' ih ih' => rw [add_mul]; exact .add ih ih'
  | term h =>
    induction hq with
    | add g g' ih ih' => rw [mul_add]; exact .add ih ih'
    | term g =>
      convert Squares.term (h*g) using 1
      rw [map_mul]; ring
private theorem Squares.coeff_zero {p : Laurent} (hp : Squares p) : 0 ≤ p.coeff 0 := by
  induction hp with
  | term h => rw [← sum_squares]; exact tsum_nonneg (fun i => sq_nonneg _)
  | add _ _ ih ih' => exact add_nonneg ih ih'

private theorem constant_squares {a : ℝ} (ha : 0 ≤ a) : Squares (walk (C a)) := by
  convert Squares.term (walk (C (Real.sqrt a))) using 1
  rw [invert_walk, ← map_mul, ← C_mul, Real.mul_self_sqrt ha]
private theorem linear_squares (z : ℝ) (hz : z ≤ -2) : Squares (walk (X-C z)) := by
  have hn : 0 ≤ -z-2 := by linarith
  convert (constant_squares hn).add (Squares.term (1+T 1)) using 1
  simp only [map_sub,walk_X,walk_C,map_add,map_one,LaurentPolynomial.invert_T,
    map_neg,map_ofNat,J]
  linear_combination -step_product
private theorem linear_squares' (z : ℝ) (hz : 2 ≤ z) : Squares (walk (C z-X)) := by
  have hn : 0 ≤ z-2 := by linarith
  convert (constant_squares hn).add (Squares.term (1-T 1)) using 1
  simp only [map_sub,walk_X,walk_C,map_one,LaurentPolynomial.invert_T,map_ofNat,J]
  linear_combination -step_product
private theorem quad_squares (z : ℂ) : Squares (walk (X^2-C (2*z.re)*X+C (‖z‖^2))) := by
  have sum := (Squares.term (walk (X-C z.re))).add (constant_squares (sq_nonneg z.im))
  rw [invert_walk, ← map_mul, ← map_add] at sum
  convert sum using 2
  have he := Complex.sq_norm_sub_sq_re z
  have h : ‖z‖^2 = z.re^2+z.im^2 := by linarith
  rw [h]; simp only [map_add,map_mul,map_pow,map_ofNat]; ring
private theorem strictly_positive_squares (p : ℝ[X]) (pos : ∀ u ∈ Set.Icc (-2 : ℝ) 2, 0 < p.eval u) :
    Squares (walk p) := by
  classical
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have at0 := pos 0 (by constructor <;> norm_num)
    have pn : p ≠ 0 := by rintro rfl; simp at at0
    by_cases hd : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd]
      apply constant_squares
      simpa only [coeff_zero_eq_eval_zero] using at0.le
    have divide (g : ℝ[X]) (hg : g ∣ p) (deg : 0 < g.natDegree)
        (pg : ∀ u ∈ Set.Icc (-2 : ℝ) 2, 0 < g.eval u) (sg : Squares (walk g)) : Squares (walk p) := by
      obtain ⟨q,hq⟩ := hg
      have qn : q ≠ 0 := fun e => pn (by rw [hq,e,mul_zero])
      have gn : g ≠ 0 := by rintro rfl; simp at deg
      have hn : q.natDegree < n := by rw [hq,natDegree_mul gn qn] at h; omega
      have posq (u : ℝ) (hu : u ∈ Set.Icc (-2 : ℝ) 2) : 0 < q.eval u := by
        have := pos u hu
        rw [hq,eval_mul] at this
        exact pos_of_mul_pos_right this (pg u hu).le
      rw [hq,map_mul]; exact sg.mul (ih _ hn q posq rfl)
    obtain ⟨z,hz⟩ : ∃ z : ℂ, aeval z p = 0 := IsAlgClosed.exists_aeval_eq_zero _ p
      (fun hdeg => hd (Nat.le_zero.mp (natDegree_le_iff_degree_le.mpr (by simpa using hdeg.le))))
    by_cases hz0 : z.im = 0
    · lift z to ℝ using hz0
      erw [aeval_ofReal] at hz
      have root : p.eval z = 0 := Complex.ofReal_eq_zero.mp hz
      have outside : z < -2 ∨ 2 < z := by
        by_cases lo : z < -2
        · exact Or.inl lo
        · exact Or.inr (lt_of_not_ge (fun hi => (pos z ⟨le_of_not_gt lo, hi⟩).ne' root))
      have dvd := dvd_iff_isRoot.mpr root
      rcases outside with lo | hi
      · apply divide (X-C z) dvd (by simp) _ (linear_squares z lo.le)
        intro u hu; simp only [eval_sub,eval_X,eval_C]; linarith [hu.1]
      · apply divide (C z-X) (by simpa only [← neg_sub X (C z), neg_dvd] using dvd)
            (by rw [← neg_sub X (C z),natDegree_neg]; simp) _ (linear_squares' z hi.le)
        intro u hu; simp only [eval_sub,eval_C,eval_X]; linarith [hu.2]
    · apply divide _ (p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hz0)
        (show 0 < (X^2-C (2*z.re)*X+C (‖z‖^2) : ℝ[X]).natDegree by rw [show (X^2-C (2*z.re)*X+C (‖z‖^2) : ℝ[X]).natDegree = 2 by compute_degree!]; decide) _ (quad_squares z)
      intro u _
      simp only [eval_add,eval_sub,eval_pow,eval_mul,eval_X,eval_C]
      nlinarith [Complex.sq_norm_sub_sq_re z, sq_pos_of_ne_zero hz0, sq_nonneg (u-z.re)]
theorem moment_nonneg {p : ℝ[X]} (h : ∀ u ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p.eval u) : 0 ≤ moment p := by
  by_contra! hn
  let e := -(moment p)/2
  have he : 0 < e := by dsimp [e]; linarith
  have hp := strictly_positive_squares (p+C e) (fun u hu => by simpa using add_pos_of_nonneg_of_pos (h u hu) he)
  have bound := hp.coeff_zero
  simp only [map_add,walk_C,add_coeff,LaurentPolynomial.C_apply] at bound
  change 0 ≤ moment p+e at bound
  dsimp [e] at bound; linarith
theorem moment_le {p q : ℝ[X]} (h : ∀ u ∈ Set.Icc (-2 : ℝ) 2, p.eval u ≤ q.eval u) :
    moment p ≤ moment q := by
  have := moment_nonneg (p := q-p) (fun u hu => by simpa using sub_nonneg.mpr (h u hu))
  simpa only [moment,map_sub,sub_coeff,sub_nonneg] using this

end OMATrinomial.Walks

/- Return counts and reflection of the walk coefficients -/

namespace OMATrinomial.Walks

open Polynomial
open LaurentPolynomial (T)

private theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Laurent) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
theorem walk_count (n : ℕ) (d : ℤ) :
    (walk (X^n)).coeff d = ∑ i ∈ Finset.range (n+1),
      if (i : ℤ) - (n-i : ℕ) = d then ((n.choose i : ℕ) : ℝ) else 0 := by
  rw [map_pow,walk_X,J,add_pow,sum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LaurentPolynomial.T_pow,LaurentPolynomial.T_pow,← LaurentPolynomial.T_add]
  have shift : (i : ℤ)*1+↑(n-i)*(-1) = (i : ℤ)-↑(n-i) := by ring
  rw [shift]
  change (T _ * LaurentPolynomial.C (n.choose i : ℝ) : Laurent).coeff d = _
  rw [mul_comm,← LaurentPolynomial.single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
theorem even_moment (n : ℕ) : moment (X^(2*n)) = (2*n).choose n := by
  rw [moment,walk_count,Finset.sum_eq_single n]
  · rw [if_pos (by omega)]
  · intro i hi ne
    have := Finset.mem_range.mp hi
    rw [if_neg (by omega)]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- Substitution of -X in a polynomial multiplies its d-th walk coefficient by (-1)^d. -/
theorem reflect_coeff (p : ℝ[X]) (d : ℤ) :
    (walk (p.comp (-X))).coeff d = (-1 : ℝ)^d * (walk p).coeff d := by
  induction p using Polynomial.induction_on generalizing d with
  | C a =>
    simp only [C_comp,walk_C,LaurentPolynomial.C_apply]
    split_ifs with h <;> simp_all
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a ih =>
    let p := C a*X^n
    rw [pow_succ,← mul_assoc,mul_comp,X_comp,map_mul walk _ (-X),map_neg,walk_X,
      mul_neg,mul_comm _ J,map_mul walk _ X,walk_X,mul_comm _ J]
    change -((J*walk (p.comp (-X))).coeff d) = (-1 : ℝ)^d * ((J*walk p).coeff d)
    rw [shift,shift, ih (d-1), ih (d+1),zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
    simp [p]; ring
end OMATrinomial.Walks

/- Continuous extension of the walk coefficients -/

namespace OMATrinomial.Walks

open Polynomial Set
open scoped Topology

abbrev I := Set.Icc (-2 : ℝ) 2
abbrev Functions := C(I,ℝ)
abbrev L2 := lp (fun _ : ℤ => ℝ) 2
def restrict : ℝ[X] →ₐ[ℝ] Functions := Polynomial.toContinuousMapOnAlgHom I

theorem restrict_apply (p : ℝ[X]) (x : I) : restrict p x = p.eval (x : ℝ) := rfl

theorem dense_restrict : DenseRange restrict := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap (-2) 2 f ε hε
  exact ⟨_,⟨p,rfl⟩,by simpa [restrict,dist_comm f,dist_eq_norm] using hp⟩
def vector (a : Laurent) : L2 :=
  ⟨(fun d => a.coeff d), (memℓp_zero a.coeff.hasFiniteSupport).of_exponent_ge zero_le⟩

theorem norm_sq (a : L2) : ‖a‖^2 = ∑' d, (a d)^2 := by
  simpa [Real.norm_eq_abs] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a

def vectors (p : ℝ[X]) : L2 × L2 := (vector (walk p), vector (H*walk p))
private theorem vectors_sub (p q : ℝ[X]) : vectors (p-q) = vectors p - vectors q := by
  apply Prod.ext <;> apply Subtype.ext <;> funext d
  · exact congrArg (fun a : Laurent => a.coeff d) (map_sub walk p q)
  · change (H*walk (p-q)).coeff d = ((H*walk p)-(H*walk q)).coeff d
    rw [map_sub,mul_sub]

@[simp] theorem moment_C (a : ℝ) : moment (C a) = a := by simp [moment]
private theorem vectors_bound (p : ℝ[X]) : ‖vectors p‖ ≤ 2*‖restrict p‖ := by
  have abs_bound {u : ℝ} (hu : u ∈ I) : |p.eval u| ≤ ‖restrict p‖ :=
    (restrict p).norm_coe_le_norm ⟨u,hu⟩
  have sq_bound {u : ℝ} (hu : u ∈ I) : (p.eval u)^2 ≤ ‖restrict p‖^2 :=
    (sq_le_sq.mpr (by simpa using abs_bound hu))
  have h₀ : moment (p^2) ≤ ‖restrict p‖^2 := by
    rw [← moment_C (‖restrict p‖^2)]
    exact moment_le (fun u hu => by simp [sq_bound hu])
  have h₁ : moment ((4-X^2)*p^2) ≤ 4*‖restrict p‖^2 := by
    rw [← moment_C (4*‖restrict p‖^2)]
    apply moment_le
    intro u hu
    simp only [eval_mul,eval_sub,eval_ofNat,eval_pow,eval_X,eval_C]
    nlinarith [sq_bound hu,mul_nonneg (sq_nonneg u) (sq_nonneg (p.eval u))]
  rw [Prod.norm_def, max_le_iff]
  have hA : ‖(vectors p).1‖^2 = moment (p^2) := (norm_sq _).trans (energy p)
  have hB : ‖(vectors p).2‖^2 = moment ((4-X^2)*p^2) := (norm_sq _).trans (difference_energy p)
  constructor <;> nlinarith [norm_nonneg (restrict p),sq_nonneg ‖restrict p‖]
private theorem vectors_dist (p q : ℝ[X]) :
    dist (vectors p) (vectors q) ≤ 2 * dist (restrict p) (restrict q) := by
  simpa only [dist_eq_norm, vectors_sub, map_sub] using vectors_bound (p-q)

def onRange (f : Set.range restrict) := vectors f.property.choose
private theorem range_lipschitz : LipschitzWith 2 onRange := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  change dist (onRange f) (onRange g) ≤ (2 : ℝ) * dist (f : Functions) (g : Functions)
  simpa only [onRange, f.property.choose_spec, g.property.choose_spec] using
    vectors_dist f.property.choose g.property.choose

def coefficients : Functions → L2 × L2 := dense_restrict.extend onRange
theorem continuous_coefficients : Continuous coefficients :=
  (dense_restrict.uniformContinuous_extend range_lipschitz.uniformContinuous).continuous
private theorem coefficients_restrict (p : ℝ[X]) : coefficients (restrict p) = vectors p := by
  let f : Set.range restrict := ⟨restrict p, p, rfl⟩
  change dense_restrict.extend onRange f = _
  rw [dense_restrict.extend_of_ind range_lipschitz.uniformContinuous]
  apply dist_le_zero.mp
  have h := vectors_dist f.property.choose p
  simpa [f.property.choose_spec, f, onRange] using h
def b (f : Functions) (d : ℤ) : ℝ := (coefficients f).1 d
def diff (f : Functions) (d : ℤ) : ℝ := (coefficients f).2 d
def L (f : Functions) : ℝ := b f 0

@[simp] theorem b_restrict (p : ℝ[X]) (d : ℤ) : b (restrict p) d = (walk p).coeff d := by
  rw [b,coefficients_restrict]; rfl

@[simp] theorem diff_restrict (p : ℝ[X]) (d : ℤ) : diff (restrict p) d = (H*walk p).coeff d := by
  rw [diff,coefficients_restrict]; rfl

@[simp] theorem L_restrict (p : ℝ[X]) : L (restrict p) = moment p := b_restrict p 0
theorem continuous_b (d : ℤ) : Continuous (fun f => b f d) :=
  (continuous_apply d).comp (lp.uniformContinuous_coe.continuous.comp continuous_coefficients.fst)

theorem continuous_diff (d : ℤ) : Continuous (fun f => diff f d) :=
  (continuous_apply d).comp (lp.uniformContinuous_coe.continuous.comp continuous_coefficients.snd)

theorem continuous_L : Continuous L := continuous_b 0
theorem continuous_energy (f : Functions) : ∑' d, (b f d)^2 = L (f^2) := by
  change ∑' d, ((coefficients f).1 d)^2 = _
  rw [← norm_sq]
  refine dense_restrict.induction_on f
    (isClosed_eq (continuous_coefficients.fst.norm.pow 2)
      (continuous_L.comp (continuous_id.pow 2))) (fun p => ?_)
  rw [coefficients_restrict, ← map_pow, L_restrict, norm_sq]
  exact energy p
theorem continuous_diff_energy (f : Functions) :
    ∑' d, (diff f d)^2 = L ((4-restrict X^2)*f^2) := by
  change ∑' d, ((coefficients f).2 d)^2 = _
  rw [← norm_sq]
  refine dense_restrict.induction_on f
    (isClosed_eq (continuous_coefficients.snd.norm.pow 2)
      (continuous_L.comp (continuous_const.mul (continuous_id.pow 2)))) (fun p => ?_)
  rw [coefficients_restrict,norm_sq,← map_pow,← map_ofNat restrict,← map_sub,← map_pow,← map_mul,L_restrict]
  exact difference_energy p
theorem continuous_shift (f : Functions) (d : ℤ) :
    b (restrict X*f) d = b f (d-1)+b f (d+1) := by
  refine dense_restrict.induction_on f
    (isClosed_eq ((continuous_b d).comp (continuous_const.mul continuous_id))
      ((continuous_b (d-1)).add (continuous_b (d+1)))) (fun p => ?_)
  rw [← map_mul, b_restrict, b_restrict, b_restrict, map_mul, walk_X, shift]
theorem b_add (f g : Functions) (d : ℤ) : b (f+g) d = b f d+b g d := by
  refine dense_restrict.induction_on₂
    (isClosed_eq ((continuous_b d).comp (continuous_fst.add continuous_snd))
      (((continuous_b d).comp continuous_fst).add ((continuous_b d).comp continuous_snd)))
    (fun p q => ?_) f g
  rw [← map_add, b_restrict, b_restrict, b_restrict, map_add, add_coeff]
theorem b_const_mul (a : ℝ) (f : Functions) (d : ℤ) :
    b (restrict (C a)*f) d = a*b f d := by
  refine dense_restrict.induction_on f
    (isClosed_eq ((continuous_b d).comp (continuous_const.mul continuous_id))
      (continuous_const.mul (continuous_b d))) (fun p => ?_)
  rw [← map_mul,b_restrict,b_restrict,map_mul,walk_C,← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_single_zero_mul]
theorem L_nonneg (f : Functions) (h : ∀ u, 0 ≤ f u) : 0 ≤ L f := by
  let g : Functions := ⟨fun u => Real.sqrt (f u),Real.continuous_sqrt.comp f.continuous⟩
  have eq : g^2 = f := by ext u; exact Real.sq_sqrt (h u)
  rw [← eq, ← continuous_energy]; exact tsum_nonneg (fun _ => sq_nonneg _)

end OMATrinomial.Walks

/- Simultaneous approximation of a function and its derivative -/

namespace OMATrinomial.Walks

open Polynomial Set

def onI (f : ℝ → ℝ) (h : ContinuousOn f I) : Functions := ⟨fun u => f u, h.domRestrict⟩

@[simp] theorem onI_apply (f : ℝ → ℝ) (h : ContinuousOn f I) (u : I) :
    onI f h u = f u := rfl

private theorem primitive (q : ℝ[X]) : ∃ p : ℝ[X], p.derivative = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s, by rw [derivative_add,hr,hs]⟩
  | monomial n a =>
    exact ⟨monomial (n+1) (a/(n+1)), by rw [derivative_monomial_succ]; congr 1; field_simp⟩
private theorem dense_derivatives (f g : ℝ → ℝ) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (der : ∀ x ∈ I, HasDerivWithinAt f (g x) I x) :
    (onI f hf,onI g hg) ∈ closure (Set.range (fun p : ℝ[X] => (restrict p,restrict p.derivative))) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have epos : 0 < ε/5 := by linarith
  obtain ⟨q,hq⟩ := exists_polynomial_near_continuousMap (-2) 2 (onI g hg) (ε/5) epos
  obtain ⟨p,hp⟩ := primitive q
  let P := p+C (f (-2)-p.eval (-2))
  have dp : P.derivative = q := by simp [P,hp]
  have val : P.eval (-2) = f (-2) := by simp [P]
  have small (x : ℝ) (hx : x ∈ I) : ‖q.eval x-g x‖ ≤ ε/5 :=
    ((restrict q-onI g hg).norm_coe_le_norm ⟨x,hx⟩).trans hq.le
  have est := norm_image_sub_le_of_norm_deriv_le_segment' (a := (-2:ℝ)) (b := 2)
    (f := fun x => P.eval x-f x) (f' := fun x => q.eval x-g x)
    (fun x hx => by rw [← dp]; exact (P.hasDerivAt x).hasDerivWithinAt.sub (der x hx))
    (fun x hx => small x (Ico_subset_Icc_self hx))
  have bound : ‖restrict P-onI f hf‖ ≤ (ε/5)*4 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    have h := est x x.property
    rw [val,sub_self,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [x.property.2]) epos.le)
  refine ⟨_, ⟨P,rfl⟩, ?_⟩
  rw [dist_comm,Prod.dist_eq, max_lt_iff, dist_eq_norm,dist_eq_norm]
  dsimp only
  rw [dp]
  exact ⟨by linarith, by linarith [show ‖restrict q-onI g hg‖ < ε/5 from hq]⟩
theorem weighted_identity (f g : ℝ → ℝ) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (der : ∀ x ∈ I, HasDerivWithinAt f (g x) I x) (d : ℤ) :
    (d : ℝ)*b (onI f hf) d = diff (onI g hg) d := by
  have closed : IsClosed {p : Functions × Functions | (d:ℝ)*b p.1 d = diff p.2 d} :=
    isClosed_eq (continuous_const.mul ((continuous_b d).comp continuous_fst))
      ((continuous_diff d).comp continuous_snd)
  apply (closure_minimal (t := {p : Functions × Functions | (d:ℝ)*b p.1 d = diff p.2 d}) _ closed)
    (dense_derivatives f g hf hg der)
  rintro _ ⟨p,rfl⟩
  exact (b_restrict p d ▸ weighted_coeff p d : (d:ℝ)*b (restrict p) d = _) |>.trans
    (diff_restrict p.derivative d).symm
def negI : C(I,I) :=
  ⟨fun x => ⟨-(x:ℝ), by constructor <;> linarith [x.property.1,x.property.2]⟩,
    continuous_subtype_val.neg.subtype_mk (fun x => by
      change -(x : ℝ) ∈ I
      constructor <;> linarith [x.property.1, x.property.2])⟩
theorem b_reflect (f : Functions) (d : ℤ) : b (f.comp negI) d = (-1:ℝ)^d*b f d := by
  refine dense_restrict.induction_on f ?_ ?_
  · apply isClosed_eq
    · exact (continuous_b d).comp (ContinuousMap.continuous_precomp negI)
    · exact continuous_const.mul (continuous_b d)
  · intro p
    have eq : (restrict p).comp negI = restrict (p.comp (-X)) := by
      ext x
      change p.eval (-(x:ℝ)) = (p.comp (-X)).eval (x:ℝ)
      simp
    rw [eq,b_restrict,b_restrict,reflect_coeff]

end OMATrinomial.Walks

/- The two decaying branches of the scalar recurrence (Appendix A.2) -/

namespace OMATrinomial.Walks

open Set Filter Polynomial
open scoped Topology

def w (u : ℝ) := 4-u^2
def base (R u : ℝ) := (u^2-R^2)^2
def numerator (R : ℝ) : ℝ[X] := (4-X^2)*(X^2-C (R^2))^2

def height (R : ℝ) : ℤ → ℝ → ℝ
  | .ofNat _, u => u^2-R^2
  | .negSucc _, u => R^2-u^2
def ratioTerm (R : ℝ) : ℤ → ℝ → ℝ
  | .ofNat j, u => (-R)^j/u^(j+1)
  | .negSucc j, u => (-u)^j/R^(j+1)

def raw (R : ℝ) (s : ℤ) (u : ℝ) := base R u * ratioTerm R s u

def slopeTerm (R : ℝ) : ℤ → ℝ → ℝ
  | .ofNat j, u => -((j:ℝ)+1)*(-R)^j/u^(j+2)
  | .negSucc j, u => -(j:ℝ)*(-u)^(j-1)/R^(j+1)

def rawD (R : ℝ) (s : ℤ) (u : ℝ) :=
  (4*u*(u^2-R^2))*ratioTerm R s u + base R u*slopeTerm R s u

def cut (h g : ℝ → ℝ) (u : ℝ) := if 0 < h u then g u else 0
def g (R : ℝ) (s : ℤ) := cut (height R s) (raw R s)
def dg (R : ℝ) (s : ℤ) := cut (height R s) (rawD R s)
def branch (R : ℝ) (s : ℤ) (u : ℝ) := w u*g R s u
def dbranch (R : ℝ) (s : ℤ) (u : ℝ) := (-2*u)*g R s u+w u*dg R s u
private theorem cut_deriv {h f : ℝ → ℝ} (hc : Continuous h)
    (hd : ∀ u, 0 ≤ h u → DifferentiableAt ℝ f u)
    (hz : ∀ u, h u = 0 → f u = 0 ∧ deriv f u = 0) (u : ℝ) :
    HasDerivAt (cut h f) (cut h (deriv f) u) u := by
  rcases lt_trichotomy (h u) 0 with hi | eq | hi
  · rw [cut, if_neg hi.asymm]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const) hi] with v hv
    simp [cut,hv.asymm]
  · rw [cut,if_neg (by simp [eq])]
    have ⟨v0,d0⟩ := hz u eq
    have one : HasDerivWithinAt (cut h f) 0 {x | 0 ≤ h x} u := by
      apply (d0 ▸ (hd u eq.ge).hasDerivAt.hasDerivWithinAt : HasDerivWithinAt f 0 {x | 0 ≤ h x} u).congr
      · intro x hx
        rcases (show 0 ≤ h x from hx).eq_or_lt with he | he
        · simp [cut,he.symm,(hz x he.symm).1]
        · simp [cut,he]
      · simp [cut,eq,v0]
    have two : HasDerivWithinAt (cut h f) 0 {x | h x ≤ 0} u := by
      apply (hasDerivWithinAt_const u _ (0:ℝ)).congr
      · intro x hx; exact if_neg (not_lt_of_ge hx)
      · simp [cut,eq]
    have cover : {x | 0 ≤ h x} ∪ {x | h x ≤ 0} = univ := by ext x; simp [le_total]
    exact hasDerivWithinAt_univ.mp (cover ▸ one.union two)
  · rw [cut,if_pos hi]
    apply (hd u hi.le).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hi] with v hv
    simp [cut,hv]
theorem raw_hasDerivAt (R : ℝ) (hR : 0 < R) (s : ℤ) {u : ℝ} (hu : 0 ≤ height R s u) :
    HasDerivAt (raw R s) (rawD R s u) u := by
  have hb : HasDerivAt (base R) (4*u*(u^2-R^2)) u := by
    convert! (((hasDerivAt_id u).fun_pow 2).sub_const (R^2)).fun_pow 2 using 1
    norm_num [id]
    ring
  apply hb.mul
  cases s with
  | ofNat j =>
    have un : u ≠ 0 := by rintro rfl; simp [height] at hu; nlinarith [sq_pos_of_pos hR]
    change HasDerivAt (fun x => (-R)^j/x^(j+1)) _ u
    convert (hasDerivAt_const u ((-R)^j)).fun_div ((hasDerivAt_id u).fun_pow (j+1)) (pow_ne_zero _ un) using 1
    all_goals first
      | rfl
      | (simp only [slopeTerm, Nat.cast_succ, Nat.add_sub_cancel, id_eq, mul_one, zero_mul,
          zero_sub]; field_simp [pow_succ, un]; ring)
  | negSucc j =>
    change HasDerivAt (fun x => (-x)^j/R^(j+1)) _ u
    convert (((hasDerivAt_id u).neg.fun_pow j).div_const (R^(j+1))) using 1
    all_goals first | rfl | simp [slopeTerm]
private theorem height_eq (R : ℝ) (s : ℤ) {u : ℝ} (hu : height R s u = 0) : u^2-R^2 = 0 := by
  cases s <;> simp [height] at hu <;> linarith

private theorem height_cont (R : ℝ) (s : ℤ) : Continuous (height R s) := by
  cases s <;> unfold height <;> fun_prop
theorem g_hasDerivAt (R : ℝ) (hR : 0 < R) (s : ℤ) (u : ℝ) : HasDerivAt (g R s) (dg R s u) u :=
by
  have he : dg R s u = cut (height R s) (deriv (raw R s)) u := by
    unfold dg cut
    split_ifs with h
    · exact (raw_hasDerivAt R hR s h.le).deriv.symm
    · rfl
  rw [he]
  exact cut_deriv (height_cont ..) (fun x h => (raw_hasDerivAt R hR s h).differentiableAt)
    (fun x h => by
      have eq := height_eq R s h
      rw [(raw_hasDerivAt R hR s h.ge).deriv]
      simp [raw,rawD,base,eq]) u
theorem dg_cont (R : ℝ) (hR : 0 < R) (s : ℤ) : Continuous (dg R s) := by
  unfold dg cut
  apply continuous_if
  · intro u hu
    have eq := height_eq R s ((frontier_lt_subset_eq continuous_const (height_cont R s) hu).symm)
    simp [rawD,base,eq]
  · intro u hu
    have hh : 0 ≤ height R s u := closure_lt_subset_le continuous_const (height_cont R s) hu
    apply ContinuousAt.continuousWithinAt
    cases s with
    | ofNat j =>
      have un : u ≠ 0 := by rintro rfl; simp [height] at hh; nlinarith [sq_pos_of_pos hR]
      unfold rawD; simp only [base,ratioTerm,slopeTerm]; fun_prop (disch := positivity)
    | negSucc j => unfold rawD; simp only [base,ratioTerm,slopeTerm]; fun_prop
  · exact continuousOn_const
theorem branch_hasDerivAt (R : ℝ) (hR : 0 < R) (s : ℤ) (u : ℝ) :
    HasDerivAt (branch R s) (dbranch R s u) u := by
  have hw : HasDerivAt w (-2*u) u := by
    convert (hasDerivAt_const u (4:ℝ)).sub ((hasDerivAt_id u).fun_pow 2) using 1
    all_goals first | rfl | simp
  exact hw.mul (g_hasDerivAt R hR s u)

theorem branch_cont (R : ℝ) (hR : 0 < R) (s : ℤ) : Continuous (branch R s) :=
  continuous_iff_continuousAt.mpr (fun u => (branch_hasDerivAt R hR s u).continuousAt)
theorem dbranch_cont (R : ℝ) (hR : 0 < R) (s : ℤ) : Continuous (dbranch R s) := by
  have hg : Continuous (g R s) := continuous_iff_continuousAt.mpr (fun u => (g_hasDerivAt R hR s u).continuousAt)
  have hd := dg_cont R hR s
  unfold dbranch w
  fun_prop (disch := exact dg_cont R hR s)

def column (R : ℝ) (hR : 0 < R) (s : ℤ) : Functions := onI _ (branch_cont R hR s).continuousOn
def kernel (R : ℝ) (hR : 0 < R) (d s : ℤ) := b (column R hR s) d
theorem scalar (R : ℝ) (hR : 0 < R) (s : ℤ) (u : ℝ) :
    u * branch R s u + R * branch R (s-1) u = if s=0 then w u*base R u else 0 := by
  have main : u*g R s u + R*g R (s-1) u = if s=0 then base R u else 0 := by
    cases s with
    | ofNat j =>
      cases j with
      | zero =>
        change u*g R (.ofNat 0) u + R*g R (.negSucc 0) u = base R u
        rcases lt_trichotomy (u^2) (R^2) with h | eq | h
        · simp [g,cut,height,raw,ratioTerm,sub_pos,h,h.asymm]; field_simp
        · simp [g,cut,height,base,eq]
        · have un : u ≠ 0 := by rintro rfl; norm_num at h; nlinarith [sq_nonneg R]
          simp [g,cut,height,raw,ratioTerm,sub_pos,h,h.asymm]; field_simp
      | succ j =>
        rw [if_neg (by change ((j+1 : ℕ) : ℤ) ≠ 0; omega : Int.ofNat (j+1) ≠ 0), show Int.ofNat (j+1)-1 = Int.ofNat j by change ((j+1 : ℕ) : ℤ)-1 = (j : ℤ); omega]
        by_cases h : R^2 < u^2
        · have un : u ≠ 0 := by rintro rfl; norm_num at h; nlinarith [sq_nonneg R]
          simp only [g,cut,height,sub_pos,if_pos h,raw,ratioTerm]
          simp only [pow_succ]
          field_simp; ring
        · simp [g,cut,height,sub_pos,h]
    | negSucc j =>
      change u*g R (.negSucc j) u + R*g R (.negSucc (j+1)) u = 0
      by_cases h : u^2 < R^2
      · simp only [g,cut,height,sub_pos,if_pos h,raw,ratioTerm]
        simp only [pow_succ]
        field_simp; ring
      · simp [g,cut,height,sub_pos,h]
  simp only [branch]
  split_ifs at main ⊢ <;> linear_combination w u * main
theorem kernel_equation (R : ℝ) (hR : 0 < R) (d s : ℤ) :
    kernel R hR (d-1) s + kernel R hR (d+1) s + R*kernel R hR d (s-1) =
      if s=0 then (walk (numerator R)).coeff d else 0 := by
  have h : restrict X*column R hR s + restrict (C R)*column R hR (s-1) =
      if s=0 then restrict (numerator R) else 0 := by
    ext u
    have he := scalar R hR s u
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, restrict_apply, eval_X, eval_C]
    change (u : ℝ) * branch R s u + R * branch R (s-1) u =
      (if s = 0 then restrict (numerator R) else 0) u
    split_ifs at he ⊢ <;> simpa [restrict_apply,numerator,w,base] using he
  have hf := congrArg (fun f => b f d) h
  simp only [b_add,continuous_shift,b_const_mul] at hf
  unfold kernel
  rw [hf]
  split_ifs
  · apply b_restrict
  · have z := b_restrict (0 : ℝ[X]) d
    simpa using z
end OMATrinomial.Walks

/- Three weighted geometric sums used in the energy calculation -/

namespace OMATrinomial.Walks

def ell (j : ℕ) : ℝ := j+1/2
private theorem choose_three (j : ℕ) :
    ((j+3).choose 3 : ℝ) = ((j:ℝ)+3)*(j+2)*(j+1)/6 := by
  have h : ((j:ℝ)+3)*((j+2).choose 2 : ℝ) = ((j+3).choose 3 : ℝ)*3 := by
    exact_mod_cast Nat.add_one_mul_choose_eq (j+2) 2
  rw [Nat.cast_choose_two] at h
  push_cast at h
  linarith

def geo1 (q : ℝ) := (1+q)/(2*(1-q)^2)
def geo2 (q : ℝ) := (1+6*q+q^2)/(4*(1-q)^3)
def geo3 (q : ℝ) := (1+23*q+23*q^2+q^3)/(8*(1-q)^4)
theorem geom_moments {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    HasSum (fun j => ell j*q^j) (geo1 q) ∧
    HasSum (fun j => ell j^2*q^j) (geo2 q) ∧
    HasSum (fun j => ell j^3*q^j) (geo3 q) := by
  have hr : ‖q‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hq]
  have a := hasSum_geometric_of_lt_one hq hq'
  have b := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have c := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have d := hasSum_choose_mul_geometric_of_norm_lt_one 3 hr
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq'.ne'
  refine ⟨?_,?_,?_⟩
  · have eq : geo1 q = 1 / (1 - q) ^ (1 + 1) - 1 / 2 * (1 - q)⁻¹ := by
      unfold geo1
      field_simp
      ring
    rw [eq]
    exact (b.sub (a.mul_left (1/2))).congr_fun (fun n => by simp [ell]; ring)
  · have eq : geo2 q = 2 * (1 / (1 - q) ^ (2 + 1)) - 2 * (1 / (1 - q) ^ (1 + 1)) +
        1 / 4 * (1 - q)⁻¹ := by
      unfold geo2
      field_simp
      ring
    rw [eq]
    exact (((c.mul_left 2).sub (b.mul_left 2)).add (a.mul_left (1/4))).congr_fun
      (fun n => by simp [ell,Nat.cast_choose_two]; ring)
  · have eq : geo3 q = 6 * (1 / (1 - q) ^ (3 + 1)) - 9 * (1 / (1 - q) ^ (2 + 1)) +
        13 / 4 * (1 / (1 - q) ^ (1 + 1)) - 1 / 8 * (1 - q)⁻¹ := by
      unfold geo3
      field_simp
      ring
    rw [eq]
    exact ((((d.mul_left 6).sub (c.mul_left 9)).add (b.mul_left (13/4))).sub
      (a.mul_left (1/8))).congr_fun (fun n => by
        simp [ell,choose_three,Nat.cast_choose_two]
        ring)
/-- The pointwise density from Appendix A.3, as a polynomial in h and x. -/
def density {K : Type*} [CommRing K] [Algebra ℝ K] (h x : K) : K :=
  let w := 4-h
  let half := algebraMap ℝ K (1/2)
  let M := (h+x)*(h-x)^2*half
  let M' := (h-x)*(3*h+x)*half
  w^2*(algebraMap ℝ K (37/4)*M+3*h*x*(h+x)) +
    algebraMap ℝ K (3/2)*w^3*(3*h^2+x^2)+4*h*w*M-4*h*w^2*M'
/-- Summing the square of the differentiated geometric term uses moments of
orders one, two and three. Here A and B give its affine dependence on ell. -/
theorem affine_energy {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (v w A B : ℝ) :
    HasSum (fun j => ell j*((ell j^2+9)*w^2+w*(A+B*ell j)^2)*(v*q^j))
      (v*(w^2*(geo3 q+9*geo1 q)+w*(A^2*geo1 q+2*A*B*geo2 q+B^2*geo3 q))) := by
  obtain ⟨s₁,s₂,s₃⟩ := geom_moments hq hq'
  have first := (s₃.add (s₁.mul_left 9)).mul_left (w^2)
  have second := (((s₁.mul_left (A^2)).add (s₂.mul_left (2*A*B))).add (s₃.mul_left (B^2))).mul_left w
  exact ((first.add second).mul_left v).congr_fun (fun j => by ring)
end OMATrinomial.Walks

/- Pointwise energy of the two geometric branches (Appendix A.3) -/

namespace OMATrinomial.Walks

def ellAt : ℤ → ℝ
  | .ofNat j => ell j
  | .negSucc j => ell j

def localEnergy (R : ℝ) (s : ℤ) (u : ℝ) : ℝ :=
  ellAt s*((ellAt s^2+9)*branch R s u^2+w u*dbranch R s u^2)
set_option maxHeartbeats 3000000 in
private theorem outer_density {u x : ℝ} (hu : u ≠ 0) (hx : u^2-x ≠ 0) :
    let h := u^2
    let q := x/h
    let v := (h-x)^4/h
    let A := -2*u+w u*(4*u/(h-x)-1/(2*u))
    let B := -w u/u
    v*(w u^2*(geo3 q+9*geo1 q)+w u*(A^2*geo1 q+2*A*B*geo2 q+B^2*geo3 q)) = density h x := by
  have hq : 1-x/u^2 = (u^2-x)/u^2 := by field_simp
  dsimp only
  simp only [geo1,geo2,geo3,hq,density,w,show algebraMap ℝ ℝ = RingHom.id ℝ from rfl, RingHom.id_apply, div_pow]
  field_simp [hu,hx]; ring
set_option maxHeartbeats 3000000 in
private theorem inner_density {u x : ℝ} (hu : u ≠ 0) (hx : x ≠ 0) (hd : u^2-x ≠ 0) :
    let h := u^2
    let q := h/x
    let v := (h-x)^4/x
    let A := -2*u+w u*(4*u/(h-x)-1/(2*u))
    let B := w u/u
    v*(w u^2*(geo3 q+9*geo1 q)+w u*(A^2*geo1 q+2*A*B*geo2 q+B^2*geo3 q)) = density h x := by
  have hq : 1-u^2/x = (x-u^2)/x := by field_simp
  dsimp only
  simp only [geo1,geo2,geo3,hq,density,w,show algebraMap ℝ ℝ = RingHom.id ℝ from rfl, RingHom.id_apply, div_pow]
  have hxd : x-u^2 ≠ 0 := sub_ne_zero.mpr ((sub_ne_zero.mp hd).symm)
  field_simp [hu,hx,hd,hxd]; ring
private theorem outer_square {R u : ℝ} (j : ℕ) (hu : u ≠ 0) :
    raw R (.ofNat j) u ^2 = (u^2-R^2)^4/u^2*(R^2/u^2)^j := by
  have commutePow (b : ℝ) : (b^j)^2 = (b^2)^j := by rw [← pow_mul, mul_comm j 2, pow_mul]
  simp only [raw,base,ratioTerm,pow_succ u j,mul_pow,div_pow,commutePow,neg_sq]
  field_simp
private theorem inner_square {R u : ℝ} (j : ℕ) (hR : 0 < R) :
    raw R (.negSucc j) u ^2 = (u^2-R^2)^4/R^2*(u^2/R^2)^j := by
  have commutePow (b : ℝ) : (b^j)^2 = (b^2)^j := by rw [← pow_mul, mul_comm j 2, pow_mul]
  simp only [raw,base,ratioTerm,pow_succ R j,mul_pow,div_pow,commutePow,neg_sq]
  field_simp
private theorem outer_log {R u : ℝ} (j : ℕ) (hu : u ≠ 0) (hd : u^2-R^2 ≠ 0) :
    rawD R (.ofNat j) u = raw R (.ofNat j) u*(4*u/(u^2-R^2)-(j+1)/u) := by
  simp only [raw,rawD,base,ratioTerm,slopeTerm]
  rw [pow_succ u (j+1)]
  field_simp [hu,hd]; ring
private theorem inner_log {R u : ℝ} (j : ℕ) (hu : u ≠ 0) (hd : u^2-R^2 ≠ 0) (hR : 0 < R) :
    rawD R (.negSucc j) u = raw R (.negSucc j) u*(4*u/(u^2-R^2)+j/u) := by
  cases j with
  | zero => simp [raw,rawD,base,ratioTerm,slopeTerm]; field_simp
  | succ j =>
    simp only [raw,rawD,base,ratioTerm,slopeTerm,Nat.add_sub_cancel,Nat.cast_succ,pow_succ (-u)]
    field_simp
    ring
/-- At the origin only the value in column -1 and the derivative in column -2 contribute. -/
private theorem density_zero {R : ℝ} (hR : 0 < R) :
    HasSum (fun j => localEnergy R (.ofNat j) 0 + localEnergy R (.negSucc j) 0)
      (density 0 (R^2)) := by
  let term (j : ℕ) := localEnergy R (.ofNat j) 0 + localEnergy R (.negSucc j) 0
  have hp := sq_pos_of_pos hR
  have tail (j : ℕ) (hj : j ∉ ({0, 1} : Finset ℕ)) : term j = 0 := by
    have hn : j ≠ 0 := fun h => hj (by simp [h])
    have hm : j-1 ≠ 0 := by
      have h₁ : j ≠ 1 := fun h => hj (by simp [h])
      omega
    simp [term, localEnergy, branch, dbranch, g, dg, cut, height, raw, rawD,
      ratioTerm, slopeTerm, hp, hn, hm]
  have total : term 0 + term 1 = density 0 (R^2) := by
    norm_num [term, localEnergy, branch, dbranch, g, dg, cut, height, raw, rawD,
      ratioTerm, slopeTerm, base, w, ellAt, ell, density, hp, hp.le,
      show algebraMap ℝ ℝ = RingHom.id ℝ from rfl]
    field_simp [hR.ne']
    ring
  simpa only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), total] using
    (hasSum_sum_of_ne_finset_zero tail)
/-- Away from the origin and the switches the logarithmic derivatives sum geometrically. -/
theorem density_sum {R u : ℝ} (hR : 0 < R) (hu : u ≠ 0) (hd : u^2 ≠ R^2) :
    HasSum (fun j => localEnergy R (.ofNat j) u + localEnergy R (.negSucc j) u) (density (u^2) (R^2)) := by
  let x := R^2
  let h := u^2
  let A := -2*u+w u*(4*u/(h-x)-1/(2*u))
  rcases lt_or_gt_of_ne hd with hi | ho
  · let B := w u/u
    have eq := affine_energy (q := h/x) (by positivity) ((div_lt_one (sq_pos_of_pos hR)).2 hi)
      ((h-x)^4/x) (w u) A B
    rw [← inner_density hu (pow_ne_zero 2 hR.ne') (sub_ne_zero.mpr hd)]
    apply eq.congr_fun
    intro j
    simp only [localEnergy,branch,dbranch,ellAt,g,dg,cut,height,sub_pos,if_neg hi.asymm,if_pos hi,
      mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    rw [inner_log j hu (sub_ne_zero.mpr hd) hR]
    have he : -2*u+w u*(4*u/(h-x)+j/u) = A+B*ell j := by
      dsimp [A,B,ell]
      field_simp
      ring
    symm
    change _ = ell j*((ell j^2+9)*(w u*raw R (.negSucc j) u)^2+
      w u*((-2*u)*raw R (.negSucc j) u+w u*(raw R (.negSucc j) u*(4*u/(h-x)+j/u)))^2)
    rw [show (-2*u)*raw R (.negSucc j) u+w u*(raw R (.negSucc j) u*(4*u/(h-x)+j/u)) =
      (A+B*ell j)*raw R (.negSucc j) u by rw [← he]; ring, ← inner_square j hR]
    ring
  · let B := -w u/u
    have eq := affine_energy (q := x/h) (by positivity) ((div_lt_one (sq_pos_of_ne_zero hu)).2 ho)
      ((h-x)^4/h) (w u) A B
    rw [← outer_density hu (sub_ne_zero.mpr hd)]
    apply eq.congr_fun
    intro j
    simp only [localEnergy,branch,dbranch,ellAt,g,dg,cut,height,sub_pos,if_neg ho.asymm,if_pos ho,
      mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [outer_log j hu (sub_ne_zero.mpr hd)]
    have he : -2*u+w u*(4*u/(h-x)-(j+1)/u) = A+B*ell j := by
      dsimp [A,B,ell]
      field_simp
      ring
    symm
    change _ = ell j*((ell j^2+9)*(w u*raw R (.ofNat j) u)^2+
      w u*((-2*u)*raw R (.ofNat j) u+w u*(raw R (.ofNat j) u*(4*u/(h-x)-(j+1)/u)))^2)
    rw [show (-2*u)*raw R (.ofNat j) u+w u*(raw R (.ofNat j) u*(4*u/(h-x)-(j+1)/u)) =
      (A+B*ell j)*raw R (.ofNat j) u by rw [← he]; ring, ← outer_square j hu]
    ring
/-- The full density identity of Appendix A.3 at every point off the switch. -/
theorem density_sum_off_switch {R u : ℝ} (hR : 0 < R) (hd : u^2 ≠ R^2) :
    HasSum (fun j => localEnergy R (.ofNat j) u + localEnergy R (.negSucc j) u) (density (u^2) (R^2)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using density_zero hR
  · exact density_sum hR hu hd

private def signAt : ℤ → ℝ
  | .ofNat j => (-1)^(j+1)
  | .negSucc j => (-1)^j
private theorem reflected_branch (R : ℝ) (s : ℤ) (u : ℝ) :
    branch R s (-u) = signAt s * branch R s u := by
  have height_even : height R s (-u) = height R s u := by
    cases s <;> simp [height]
  have w_even : w (-u) = w u := by simp [w]
  unfold branch g cut
  rw [height_even, w_even]
  by_cases h : 0 < height R s u
  · rw [if_pos h, if_pos h]
    cases s with
    | ofNat j =>
      simp only [raw, base, ratioTerm, neg_sq, signAt]
      rw [neg_pow u (j+1), div_mul_eq_div_div]
      have inv_sign : ((-1 : ℝ)^(j+1))⁻¹ = (-1)^(j+1) := by
        rw [← inv_pow]
        norm_num
      simp only [div_eq_mul_inv, inv_sign]
      ring
    | negSucc j =>
      simp only [raw, base, ratioTerm, neg_sq, neg_neg, signAt]
      rw [neg_pow]
      have hs : ((-1 : ℝ)^j)^2 = 1 := by rw [sq, ← mul_pow]; norm_num
      linear_combination -(w u * (u^2-R^2)^2 * u^j/R^(j+1)) * hs
  · simp [h]
theorem complementary (R : ℝ) (hR : 0 < R) (j : ℕ) (d : ℤ) :
    kernel R hR d (.ofNat j) = 0 ∨ kernel R hR d (.negSucc j) = 0 := by
  have prop (s : ℤ) (hne : kernel R hR d s ≠ 0) : signAt s = (-1:ℝ)^d := by
    have eq : (column R hR s).comp negI = restrict (Polynomial.C (signAt s))*column R hR s := by
      ext u
      change branch R s (-↑u) = (Polynomial.C (signAt s)).eval (u:ℝ)*branch R s u
      rw [Polynomial.eval_C]; exact reflected_branch R s u
    have he := b_reflect (column R hR s) d
    rw [eq,b_const_mul] at he
    exact mul_right_cancel₀ hne he
  classical
  by_contra! h
  have a := (prop _ h.1).trans (prop _ h.2).symm
  simp only [signAt,pow_succ,mul_neg_one] at a
  exact (pow_ne_zero j (by norm_num : (-1:ℝ) ≠ 0)) (by linarith)
end OMATrinomial.Walks

/- The reciprocal-weight sum (Appendix A.3)
The tangent line to the reciprocal gives the cell-average Jensen inequality.
Its primitive lets the bounds on consecutive cells telescope. -/

namespace OMATrinomial.Walks

open Finset Real
def weight (j : ℕ) (d : ℤ) : ℝ := ell j*(ell j^2+9+(d:ℝ)^2)

theorem ell_pos (j : ℕ) : 0 < ell j := by unfold ell; positivity
theorem weight_pos (j : ℕ) (d : ℤ) : 0 < weight j d := by unfold weight; have := ell_pos j; positivity
private theorem cell (b d : ℝ) (hb : 0 < b) :
    let D := b^2+d^2+1/12
    1/D ≤ (arctan ((d+1/2)/b)-arctan ((d-1/2)/b))/b := by
  let D := b^2+d^2+1/12
  have hD : 0 < D := by dsimp [D]; positivity
  let F (y : ℝ) := (2/D-b^2/D^2)*y-y^3/(3*D^2)
  let A (y : ℝ) := arctan (y/b)/b
  have dA (y : ℝ) : HasDerivAt A (1/(b^2+y^2)) y := by
    have eq : (1+(y/b)^2)*b*b = b^2+y^2 := by
      rw [div_pow]
      field_simp [hb.ne']
    have hval : 1/(b^2+y^2) = 1/(1+(y/b)^2)*(1/b)/b := by
      rw [div_mul_div_comm, one_mul, div_div, eq]
    rw [hval]
    exact ((hasDerivAt_arctan (y/b)).comp y ((hasDerivAt_id y).div_const b)).div_const b
  have dF (y : ℝ) : HasDerivAt F (2/D-(b^2+y^2)/D^2) y := by
    have hval : 2/D-(b^2+y^2)/D^2 =
        (2/D-b^2/D^2)*1 - (3 * y ^ (3 - 1) * 1) / (3*D^2) := by
      norm_num
      field_simp [hD.ne']
      ring
    rw [hval]
    exact ((hasDerivAt_id y).const_mul (2/D-b^2/D^2)).sub
      (((hasDerivAt_id y).pow 3).div_const (3*D^2))
  have mono : Monotone (fun y => A y - F y) := by
    apply monotone_of_deriv_nonneg (fun y => ((dA y).sub (dF y)).differentiableAt)
    intro y
    rw [((dA y).sub (dF y)).deriv]
    have hpos : 0 < b^2+y^2 := by positivity
    field_simp
    simpa only [zero_mul] using (show 0 ≤ D^2 - (b^2+y^2)*(2*D-(b^2+y^2)) by
      nlinarith only [sq_nonneg (D-(b^2+y^2))])
  have he : F (d+1/2)-F (d-1/2) = 1/D := by
    dsimp [F]
    field_simp
    dsimp [D]; ring
  have hh := mono (show d-1/2 ≤ d+1/2 by linarith)
  change 1/D ≤ _
  rw [← he,sub_div]
  dsimp only [A] at hh
  linarith
private def radius (j : ℕ) := sqrt (ell j^2+9-1/12)

private theorem radius_bounds (j : ℕ) : radius j^2 = ell j^2+9-1/12 ∧
    3 ≤ radius j ∧ ell j ≤ radius j := by
  have he : 1/2 ≤ ell j := by unfold ell; linarith [Nat.cast_nonneg (α := ℝ) j]
  have e2 := sq_nonneg (ell j-1/2)
  have eq : radius j^2 = ell j^2+9-1/12 := Real.sq_sqrt (by nlinarith [sq_nonneg (ell j)])
  have hn : 0 ≤ radius j := sqrt_nonneg _
  refine ⟨eq,?_,?_⟩
  · nlinarith
  · nlinarith [ell_pos j]
private theorem row_weight (j : ℕ) (s : Finset ℤ) :
    ∑ d ∈ s, 1/weight j d ≤ π/(ell j*radius j) := by
  obtain ⟨hb,hb₃,_⟩ := radius_bounds j
  have hb₀ : 0 < radius j := by linarith
  have hl := ell_pos j
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs+1
    have sub : s ⊆ Ico a b := fun d hd => mem_Ico.mpr ⟨min'_le _ _ hd, by dsimp [b]; have := le_max' _ _ hd; omega⟩
    have cells : ∑ d ∈ s, 1/weight j d ≤ ∑ d ∈ Ico a b, 1/weight j d :=
      sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => (one_div_pos.mpr (weight_pos ..)).le)
    apply cells.trans
    rw [Int.Ico_eq_finset_map, Finset.sum_map]
    let n := (b-a).toNat
    let v (i : ℕ) := arctan (((a:ℝ)+i-1/2)/radius j)/(ell j*radius j)
    change ∑ i ∈ range n, 1/weight j (a+i) ≤ _
    calc
      _ ≤ ∑ i ∈ range n, (v (i+1)-v i) := by
        apply sum_le_sum; intro i _
        have he := cell (radius j) ((a:ℝ)+i) hb₀
        dsimp only at he
        rw [hb] at he
        rw [show ell j^2+9-1/12+((a:ℝ)+i)^2+1/12 = ell j^2+9+((a:ℝ)+i)^2 by ring] at he
        unfold weight v
        push_cast
        rw [show (a:ℝ)+(i+1)-1/2 = a+i+1/2 by ring]
        convert mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hl.le) using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
      _ = v n-v 0 := sum_range_sub v n
      _ ≤ _ := by
        unfold v
        rw [← sub_div]
        apply div_le_div_of_nonneg_right _ (mul_pos hl hb₀).le
        linarith [arctan_lt_pi_div_two (((a:ℝ)+n-1/2)/radius j),
          neg_pi_div_two_lt_arctan (((a:ℝ)+(0:ℕ)-1/2)/radius j)]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs,sum_empty]
    positivity
private theorem half_tail (n : ℕ) :
    ∑ i ∈ range n, (1/((i:ℝ)+2)-1/(i+3)) ≤ 1/2 := by
  have he := sum_range_sub' (fun i : ℕ => (1:ℝ)/(i+2)) n
  simp only [Nat.cast_succ,Nat.cast_zero,zero_add] at he
  simp_rw [show ∀ i : ℕ, (i:ℝ)+1+2 = i+3 by intro i; ring] at he
  rw [he]
  have : 0 ≤ (1:ℝ)/(n+2) := by positivity
  linarith
/-- Uniform bound on every rectangle, sufficient for arbitrary finite partial sums. -/
theorem reciprocal_bound (n : ℕ) (s : Finset ℤ) :
    ∑ j ∈ range n, ∑ d ∈ s, 1/weight j d ≤ (25/18)*π := by
  have h (j : ℕ) := row_weight j s
  apply (sum_le_sum (fun j (_ : j ∈ range n) => h j)).trans
  have hn : range n ⊆ range (n+2) := range_mono (by omega)
  apply (sum_le_sum_of_subset_of_nonneg hn (fun j _ _ => by
    have := ell_pos j
    have := (radius_bounds j).2.1
    exact div_nonneg pi_pos.le (mul_nonneg (ell_pos j).le (by linarith)))).trans
  rw [show n+2 = 2+n by omega, Finset.sum_range_add]
  have lead (j : ℕ) : π/(ell j*radius j) ≤ π/(ell j*3) :=
    div_le_div_of_nonneg_left pi_pos.le (by have := ell_pos j; positivity)
      (mul_le_mul_of_nonneg_left (radius_bounds j).2.1 (ell_pos j).le)
  have tail (i : ℕ) : π/(ell (2+i)*radius (2+i)) ≤ π*(1/((i:ℝ)+2)-1/(i+3)) := by
    have e := ell_pos (2+i)
    have hr := (radius_bounds (2+i)).2.2
    calc
      _ ≤ π/(ell (2+i)*ell (2+i)) := div_le_div_of_nonneg_left pi_pos.le (mul_pos e e)
        (mul_le_mul_of_nonneg_left hr e.le)
      _ ≤ _ := by
        unfold ell; push_cast
        rw [div_eq_mul_inv]; apply mul_le_mul_of_nonneg_left _ pi_pos.le
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have ts := sum_le_sum (fun i (_ : i ∈ range n) => tail i)
  rw [← mul_sum] at ts
  have head := add_le_add (lead 0) (lead 1)
  norm_num [ell] at head
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have h₀ : ell 0 = 1/2 := by norm_num [ell]
  have h₁ : ell 1 = 3/2 := by norm_num [ell]
  rw [h₀,h₁]
  nlinarith [mul_le_mul_of_nonneg_left (half_tail n) pi_pos.le]
end OMATrinomial.Walks

/- The global weighted energy of the walk kernel -/

namespace OMATrinomial.Walks

open Finset Polynomial

private theorem local_cont (R : ℝ) (hR : 0 < R) (s : ℤ) :
    Continuous (localEnergy R s) := by
  unfold localEnergy w
  have hf := branch_cont R hR s
  have hg := dbranch_cont R hR s
  fun_prop
private theorem local_nonneg (R : ℝ) (s : ℤ) {u : ℝ} (hu : u ∈ I) : 0 ≤ localEnergy R s u := by
  have hw : 0 ≤ w u := by
    obtain ⟨h₁,h₂⟩ := hu
    unfold w
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2+u) (by linarith : 0 ≤ 2-u)]
  have hl : 0 < ellAt s := by cases s <;> apply ell_pos
  unfold localEnergy
  positivity
private theorem partial_density (R : ℝ) (hR : 0 < R) (n : ℕ) {u : ℝ} (hu : u ∈ I) :
    ∑ j ∈ range n, (localEnergy R (.ofNat j) u + localEnergy R (.negSucc j) u) ≤
      density (u^2) (R^2) := by
  classical
  let good := (Set.univ : Set ℝ) \ (↑({R,-R} : Finset ℝ) : Set ℝ)
  have dense : Dense good := dense_univ.sdiff_finset _
  let ok := {v : ℝ | ∑ j ∈ range n, (localEnergy R (.ofNat j) v + localEnergy R (.negSucc j) v)
      ≤ density (v^2) (R^2)}
  have closed : IsClosed ok := by
    apply isClosed_le
    · exact continuous_finsetSum _ (fun j _ => (local_cont R hR _).add (local_cont R hR _))
    · dsimp only [density]; fun_prop
  have sub : good ∩ Set.Ioo (-2) 2 ⊆ ok := by
    intro v hv
    have ne : v ≠ R ∧ v ≠ -R := by simpa [good, not_or] using hv.1.2
    have mem := Set.Ioo_subset_Icc_self hv.2
    exact sum_le_hasSum _ (fun j _ => add_nonneg (local_nonneg R _ mem) (local_nonneg R _ mem))
      (density_sum_off_switch hR (fun he => (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim ne.1 ne.2))
  have inside : Set.Ioo (-2 : ℝ) 2 ⊆ ok :=
    fun v hv => (closure_minimal sub closed) (isOpen_Ioo.closure_inter ⟨dense v,hv⟩)
  exact (closure_minimal inside closed) ((closure_Ioo (by norm_num : (-2:ℝ) ≠ 2)).symm ▸ hu)
private def Lmap : Functions →+ ℝ where
  toFun := L
  map_zero' := by simpa [L] using b_restrict (0 : ℝ[X]) 0
  map_add' f g := b_add f g 0

private theorem L_mono {f g : Functions} (h : ∀ u, f u ≤ g u) : L f ≤ L g := by
  have hp := L_nonneg (g-f) (fun u => sub_nonneg.mpr (h u))
  change 0 ≤ Lmap (g-f) at hp
  rwa [map_sub,sub_nonneg] at hp

private def localMap (R : ℝ) (hR : 0 < R) (s : ℤ) : Functions :=
  onI _ (local_cont R hR s).continuousOn
private theorem column_bound (R : ℝ) (hR : 0 < R) (s : ℤ) (ds : Finset ℤ) :
    ∑ d ∈ ds, ellAt s * (ellAt s^2+9+(d:ℝ)^2) * kernel R hR d s^2 ≤
      L (localMap R hR s) := by
  let f := column R hR s
  let g := onI _ (dbranch_cont R hR s).continuousOn
  let a := ellAt s
  have ha : 0 < a := by cases s <;> apply ell_pos
  have der := fun (u : ℝ) (_ : u ∈ I) => (branch_hasDerivAt R hR s u).hasDerivWithinAt (s := I)
  have sqsum (v : L2) : Summable (fun d => (v d)^2) := by
    simpa [Real.norm_eq_abs] using ((lp.memℓp v).summable (by norm_num : 0 < (2 : ENNReal).toReal))
  have hs := (sqsum (coefficients f).1).sum_le_tsum ds (fun d _ => sq_nonneg _)
  change ∑ d ∈ ds, (b f d)^2 ≤ ∑' d, (b f d)^2 at hs
  rw [continuous_energy] at hs
  have ht := (sqsum (coefficients g).2).sum_le_tsum ds (fun d _ => sq_nonneg _)
  change ∑ d ∈ ds, (diff g d)^2 ≤ ∑' d, (diff g d)^2 at ht
  rw [continuous_diff_energy] at ht
  have diff_eq (d : ℤ) : diff g d = (d:ℝ)*b f d := (weighted_identity _ _ _ _ der d).symm
  simp_rw [diff_eq] at ht
  have ident : localMap R hR s = restrict (C a) *
      (restrict (C (a^2+9))*f^2 + (4-restrict X^2)*g^2) := by
    ext u
    simp [localMap,onI_apply,localEnergy,restrict_apply,f,column,g,a,w,show (4 : Functions) u = 4 from rfl]
  rw [ident, L, b_const_mul,b_add,b_const_mul]
  change _ ≤ a*((a^2+9)*L (f^2)+L ((4-restrict X^2)*g^2))
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ a^2+9)) ht) ha.le)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  change a*(a^2+9+(d:ℝ)^2)*b f d^2 ≤ _
  exact le_of_eq (by ring)
/-- Evaluation of the density by the six even return moments. -/
theorem density_moment (x : ℝ) :
    moment (density (X^2) (C x)) = (127*x^3+94*x^2-23*x+374)/4 := by
  let coeffs : ℕ → ℝ
    | 0 => 592*x^3+768*x^2
    | 1 => -232*x^3-528*x^2
    | 2 => 21*x^3+56*x^2+304*x+2304
    | 3 => 7*x^2-216*x-1904
    | 4 => 35*x+584
    | _ => -63
  have mon (c : ℝ) (i : ℕ) : moment (C c*X^(2*i)) = c*(2*i).choose i := by
    have h := b_const_mul c (restrict (X^(2*i))) 0
    rw [← map_mul] at h
    change L (restrict _) = c*L (restrict _) at h
    simpa only [L_restrict,even_moment] using h
  have add (p q : ℝ[X]) : moment (p+q) = moment p + moment q := by simp [moment]
  have expan : density (X^2) (C x) = ∑ i ∈ range 6, C (coeffs i/8)*X^(2*i) := by
    apply Polynomial.funext
    intro z
    norm_num [coeffs,sum_range_succ,density,Polynomial.algebraMap_eq,Polynomial.eval_finsetSum]
    ring
  rw [expan,show moment (∑ i ∈ range 6, C (coeffs i/8)*X^(2*i)) =
      ∑ i ∈ range 6, moment (C (coeffs i/8)*X^(2*i)) by
    induction (range 6 : Finset ℕ) using Finset.induction_on with
    | empty => simp [moment]
    | insert a s ha ih => simp [ha,add,ih]]
  simp only [mon,sum_range_succ,sum_range_zero,zero_add]
  norm_num [coeffs,Nat.choose]
  ring
/-- The weighted energy on every finite rectangle is bounded uniformly. -/
theorem energy_bound (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (ds : Finset ℤ) :
    let k := kernel R (lt_of_lt_of_le zero_lt_one hR)
    ∑ j ∈ range n, ∑ d ∈ ds, weight j d*(k d (.ofNat j)^2+k d (.negSucc j)^2) ≤ 143*R^6 := by
  let hp := lt_of_lt_of_le zero_lt_one hR
  let F (j : ℕ) := localMap R hp (.ofNat j) + localMap R hp (.negSucc j)
  have rows (j : ℕ) : ∑ d ∈ ds, weight j d*(kernel R hp d (.ofNat j)^2 +
      kernel R hp d (.negSucc j)^2) ≤ L (F j) := by
    simp only [mul_add,sum_add_distrib]
    exact (add_le_add (column_bound R hp (.ofNat j) ds) (column_bound R hp (.negSucc j) ds)).trans_eq
      (b_add _ _ 0).symm
  have bound := sum_le_sum (fun j (_ : j ∈ range n) => rows j)
  change _ ≤ ∑ j ∈ range n, Lmap (F j) at bound
  rw [← map_sum] at bound
  apply bound.trans
  have cmp : L (∑ j ∈ range n, F j) ≤ L (restrict (density (X^2) (C (R^2)))) := by
    apply L_mono
    intro u
    simpa [F,ContinuousMap.sum_apply,localMap,onI_apply,restrict_apply,density,Polynomial.algebraMap_eq]
      using partial_density R hp n u.property
  apply cmp.trans
  rw [L_restrict,density_moment]
  have hx : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  have hx2 := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ R^2)
  have hx3 := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (R^2)^2)
  nlinarith
end OMATrinomial.Walks

/- Absolute summability and the strict kernel norm bound -/

namespace OMATrinomial.Walks

open Finset Real

private def upper (p : ℕ × ℤ) : ℤ × ℤ := (p.2, .ofNat p.1)
private def lower (p : ℕ × ℤ) : ℤ × ℤ := (p.2, .negSucc p.1)

private def kernelLimit (R : ℝ) := √(((25/18)*π)*(143*R^6))
private theorem rectangle_norm (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (ds : Finset ℤ) :
    let k := kernel R (lt_of_lt_of_le zero_lt_one hR)
    ∑ p ∈ range n ×ˢ ds, (|k p.2 (.ofNat p.1)| + |k p.2 (.negSucc p.1)|) ≤ kernelLimit R := by
  let hp := lt_of_lt_of_le zero_lt_one hR
  let k := kernel R hp
  let S := range n ×ˢ ds
  let recip (p : ℕ × ℤ) := 1 / weight p.1 p.2
  let energy (p : ℕ × ℤ) := weight p.1 p.2*(k p.2 (.ofNat p.1)^2+k p.2 (.negSucc p.1)^2)
  have eq (p : ℕ × ℤ) : (|k p.2 (.ofNat p.1)| + |k p.2 (.negSucc p.1)|)^2 = recip p*energy p := by
    have hw := (weight_pos p.1 p.2).ne'
    dsimp only [recip,energy]
    rcases complementary R hp p.1 p.2 with h|h <;> change k _ _ = 0 at h <;>
      rw [h] <;> simp [hw]
  have gpos (p : ℕ × ℤ) : 0 ≤ energy p := mul_nonneg (weight_pos ..).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply Real.le_sqrt_of_sq_le
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun p _ => (one_div_pos.mpr (weight_pos ..)).le)
    (fun p _ => gpos p) (fun p _ => (eq p).le)).trans
  apply mul_le_mul _ _ (sum_nonneg (fun p _ => gpos p)) (by positivity : 0 ≤ 25/18*π)
  · simpa only [S,recip,sum_product] using reciprocal_bound n ds
  · simpa only [S,energy,k,sum_product] using energy_bound R hR n ds
private theorem finite_norm (R : ℝ) (hR : 1 ≤ R) (t : Finset (ℤ × ℤ)) :
    ∑ p ∈ t, |kernel R (lt_of_lt_of_le zero_lt_one hR) p.1 p.2| ≤ kernelLimit R := by
  let a (p : ℤ × ℤ) := |kernel R (lt_of_lt_of_le zero_lt_one hR) p.1 p.2|
  let ds := t.image Prod.fst
  let n := t.sup (fun p => p.2.natAbs) + 1
  let S := range n ×ˢ ds
  have sub : t ⊆ S.image upper ∪ S.image lower := by
    rintro ⟨d,s⟩ hd
    have hm := le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) hd
    have hd' : d ∈ ds := mem_image_of_mem Prod.fst hd
    cases s with
    | ofNat j => exact mem_union_left _ (mem_image.mpr ⟨(j,d), mem_product.mpr
        ⟨mem_range.mpr (by dsimp [n]; change j ≤ _ at hm; omega),hd'⟩, rfl⟩)
    | negSucc j => exact mem_union_right _ (mem_image.mpr ⟨(j,d), mem_product.mpr
        ⟨mem_range.mpr (by dsimp [n]; change j+1 ≤ _ at hm; omega),hd'⟩, rfl⟩)
  calc
    _ ≤ ∑ p ∈ S.image upper ∪ S.image lower, a p :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)
    _ = (∑ p ∈ S.image upper, a p) + ∑ p ∈ S.image lower, a p := by
      apply sum_union
      rw [Finset.disjoint_left]
      intro p hu hl
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,hj⟩ := mem_image.mp hl
      have := congrArg Prod.snd hj
      simp [upper,lower] at this
    _ = (∑ p ∈ S, a (upper p)) + ∑ p ∈ S, a (lower p) := by
      congr 1 <;> apply sum_image <;> rintro ⟨i,d⟩ _ ⟨j,e⟩ _ he <;> simpa [upper,lower,and_comm] using he
    _ ≤ _ := by rw [← sum_add_distrib]; exact rectangle_norm R hR n ds
/-- The infinite kernel is absolutely summable with the constant of Proposition 4.1. -/
theorem kernel_norm (R : ℝ) (hR : 1 ≤ R) :
    let a (p : ℤ × ℤ) := |kernel R (lt_of_lt_of_le zero_lt_one hR) p.1 p.2|
    Summable a ∧ ∑' p, a p < 25*R^3 := by
  dsimp only
  have hs := summable_of_sum_le (fun p : ℤ × ℤ => abs_nonneg (kernel R (lt_of_lt_of_le zero_lt_one hR) p.1 p.2)) (finite_norm R hR)
  refine ⟨hs, (hs.tsum_le_of_sum_le (finite_norm R hR)).trans_lt ?_⟩
  have factor : (25/18*π)*143 < (625 : ℝ) := by linarith [pi_lt_d4]
  have h := mul_lt_mul_of_pos_right factor (by positivity : 0 < R^6)
  exact (Real.sqrt_lt' (by positivity : 0 < 25*R^3)).mpr (by nlinarith only [h])
end OMATrinomial.Walks

/- Substituting the walk variable into the polynomial filter -/

namespace OMATrinomial.Walks

open Finset Polynomial
open LaurentPolynomial (T)

/-- Coefficients after replacing X by X², including at negative indices. -/
def doubled (P : ℂ[X]) (n : ℤ) : ℂ := if n % 2 = 0 then coeffZ P (n/2) else 0
@[simp] theorem doubled_even (P : ℂ[X]) (n : ℤ) : doubled P (2*n) = coeffZ P n := by
  simp [doubled]
theorem doubled_recurrence (r m : ℕ) (lam : ℂ) (P : ℂ[X]) (n : ℤ) :
    doubled (tri r m lam * P) n = doubled P n + doubled P (n-2*m) + lam*doubled P (n-2*r) := by
  by_cases he : n % 2 = 0
  · have hm : (n-2*(m:ℤ)) % 2 = 0 := by omega
    have hr : (n-2*(r:ℤ)) % 2 = 0 := by omega
    simp only [doubled,he,hr,hm,if_true,recurrence]
    rw [show (n-2*(m:ℤ))/2 = n/2-m by omega,show (n-2*(r:ℤ))/2 = n/2-r by omega]
  · simp [doubled,he]
/-- Pair a finitely supported Laurent polynomial with a complex sequence. -/
def test (f : ℤ → ℂ) : Laurent →ₗ[ℝ] ℂ :=
  (Finsupp.lsum ℝ (fun d => LinearMap.toSpanSingleton ℝ ℂ (f d))).comp
    (AddMonoidAlgebra.coeffLinearEquiv (R := ℝ)).toLinearMap

theorem test_tsum (p : Laurent) (f : ℤ → ℂ) :
    ∑' d, (p.coeff d : ℂ)*f d = test f p := by
  rw [tsum_eq_sum (s := p.coeff.support) (fun d hd => by rw [Finsupp.notMem_support_iff.mp hd]; simp)]
  rfl
private theorem test_power (f : ℤ → ℂ) (n : ℕ) :
    test f (walk (X^n)) = ∑ i ∈ range (n+1), (n.choose i : ℂ)*f ((i:ℤ) - (n-i : ℕ)) := by
  rw [map_pow,walk_X,J,add_pow,map_sum]
  apply sum_congr rfl
  intro i _
  rw [LaurentPolynomial.T_pow,LaurentPolynomial.T_pow,← LaurentPolynomial.T_add]
  change test f (T _ * LaurentPolynomial.C (n.choose i : ℝ)) = _
  rw [mul_comm,← LaurentPolynomial.single_eq_C_mul_T]
  dsimp only [test]
  change (AddMonoidAlgebra.single _ (n.choose i : ℝ)).coeff.sum (fun d c => (c:ℂ)*f d) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  push_cast
  congr 2
  ring
/-- The constant-term test against the numerator is the negative of the seven-term mask. -/
theorem numerator_test (R : ℝ) (m : ℕ) (N : ℤ) (P : ℂ[X]) :
    ∑' d, (((walk (numerator R)).coeff d : ℝ) : ℂ) * doubled P (2*N-6*m-m*d) =
      -coeffZ (mask (R^2-1) (X^m)*P) N := by
  let f (d : ℤ) := doubled P (2*N-6*m-m*d)
  let x := R^2
  have expansion : numerator R =
      C (4*x^2)*X^(0:ℕ) + C (-8*x-x^2)*X^2 + C (4+2*x)*X^4 - X^6 := by
    simp only [numerator,x,map_sub,map_neg,map_add,map_mul,map_pow,map_ofNat]
    ring
  have mon (c : ℝ) (i : ℕ) : test f (walk (C c*X^i)) = (c:ℂ)*test f (walk (X^i)) := by
    rw [map_mul,walk_C]
    rw [← LaurentPolynomial.smul_eq_C_mul,map_smul]
    rfl
  rw [test_tsum,expansion]
  change test f _ = _
  rw [map_sub walk,map_sub (test f),map_add walk,map_add (test f),map_add walk,map_add (test f),mon,mon,mon]
  simp only [test_power]
  have cf := mask_coeff (R^2-1) m P 0 N
  simp only [Int.zero_mul,zero_add] at cf
  rw [cf]
  have shift (d : ℤ) : f (2*d-6) = coeffZ P (N-d*m) := by
    unfold f
    rw [show 2*N-6*(m:ℤ)-m*(2*d-6) = 2*(N-d*m) by ring,doubled_even]
  have at_even (i : ℤ) : f (2*i) = coeffZ P (N-(i+3)*m) := by
    convert shift (i+3) using 2
    ring
  norm_num [sum_range_succ,filterAt,Nat.choose,x]
  have e₀ := at_even (-3)
  have e₁ := at_even (-2)
  have e₂ := at_even (-1)
  have e₃ := at_even 0
  have e₄ := at_even 1
  have e₅ := at_even 2
  have e₆ := at_even 3
  norm_num at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  simp only [e₀,e₁,e₂,e₃,e₄,e₅,e₆]
  ring_nf
end OMATrinomial.Walks

/- Pairing the kernel equation with product coefficients -/

namespace OMATrinomial.Walks

open Polynomial Finset
private theorem transfer (R : ℝ) (hR : 1 ≤ R) (V : ℤ × ℤ → ℂ)
    (bound : ℝ) (hb : ∀ z, ‖V z‖ ≤ bound) :
    let k (p : ℤ × ℤ) := (kernel R (lt_of_lt_of_le zero_lt_one hR) p.1 p.2 : ℂ)
    ∑' p, k p * (V (p+(1,0)) + V (p+(-1,0)) + (R:ℂ)*V (p+(0,1))) =
      ∑' d, ((walk (numerator R)).coeff d : ℂ)*V (d,0) := by
  let hp := lt_of_lt_of_le zero_lt_one hR
  let k (p : ℤ × ℤ) := (kernel R hp p.1 p.2 : ℂ)
  let A (v p : ℤ × ℤ) := k (p-v)*V p
  let B (v p : ℤ × ℤ) := k p*V (p+v)
  have kn : Summable (fun p : ℤ × ℤ => ‖k p‖) := by
    simpa [k,Real.norm_eq_abs] using (kernel_norm R hR).1
  have sb (v : ℤ × ℤ) : Summable (B v) :=
    (kn.mul_right bound).of_norm_bounded (fun p => by
      simpa [B,norm_mul] using mul_le_mul_of_nonneg_left (hb (p+v)) (norm_nonneg (k p)))
  have ident (v p : ℤ × ℤ) : A v ((Equiv.addRight v) p) = B v p := by simp [A,B]
  have sa (v : ℤ × ℤ) : Summable (A v) := by
    apply (Equiv.addRight v).summable_iff.mp
    simpa only [Function.comp_def,ident] using sb v
  have reindex (v : ℤ × ℤ) : ∑' p, B v p = ∑' p, A v p := by
    simpa only [ident] using (Equiv.addRight v).tsum_eq (A v)
  let rhs (p : ℤ × ℤ) := if p.2 = 0 then ((walk (numerator R)).coeff p.1 : ℂ)*V p else 0
  have equation (p : ℤ × ℤ) : A (1,0) p + A (-1,0) p + (R:ℂ)*A (0,1) p = rhs p := by
    obtain ⟨d,s⟩ := p
    have he := congrArg Complex.ofReal (kernel_equation R hp d s)
    dsimp [A,k,rhs]
    push_cast at he
    split_ifs at he ⊢ <;> simp only [sub_zero,sub_neg_eq_add,Complex.ofReal_zero] at he ⊢ <;>
      linear_combination V (d,s)*he
  have hs : Summable rhs := (((sa (1,0)).add (sa (-1,0))).add ((sa (0,1)).mul_left (R:ℂ))).congr equation
  calc
    _ = ∑' p, (B (1,0) p + B (-1,0) p + (R:ℂ)*B (0,1) p) := by
      apply tsum_congr; intro p; dsimp only [B,k]; ring
    _ = (∑' p, B (1,0) p) + (∑' p, B (-1,0) p) + (R:ℂ)*∑' p, B (0,1) p := by
      rw [Summable.tsum_add ((sb _).add (sb _)) ((sb _).mul_left _),Summable.tsum_add (sb _) (sb _),tsum_mul_left]
    _ = ∑' p, rhs p := by
      simp only [reindex]
      rw [← tsum_mul_left, ← Summable.tsum_add (sa _) (sa _),
        ← Summable.tsum_add ((sa _).add (sa _)) ((sa _).mul_left _)]
      exact tsum_congr equation
    _ = _ := by
      rw [hs.tsum_prod]
      apply tsum_congr; intro d
      rw [tsum_eq_single 0 (fun s hs => by simp [rhs,hs])]
      simp [rhs]
private theorem doubled_bound (P : ℂ[X]) (n : ℤ) :
    ‖doubled P n‖ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ := by
  have hp : 0 ≤ ∑ i ∈ P.support, ‖P.coeff i‖ := sum_nonneg (fun i _ => norm_nonneg _)
  simp only [doubled,coeffZ]
  split_ifs <;> try simpa using hp
  by_cases hm : (n/2).toNat ∈ P.support
  · exact single_le_sum (fun i _ => norm_nonneg (P.coeff i)) hm
  · have hz : P.coeff (n/2).toNat = 0 := by simpa [Polynomial.mem_support_iff] using hm
    simpa [hz] using hp
private theorem digit_bound (r m : ℕ) (lam : ℂ) (P : ℂ[X]) (hc : IsBinary (tri r m lam*P)) (n : ℤ) :
    ‖doubled (tri r m lam*((1-X^r)*P)) n‖ ≤ 1 := by
  rw [show tri r m lam*((1-X^r)*P) = tri r m lam*P-X^r*(tri r m lam*P) by ring]
  unfold doubled
  split_ifs <;> try simp
  rw [coeffZ_sub,coeffZ_X_pow_mul]
  rcases hc.coeffZ (n/2) with h|h <;> rcases hc.coeffZ (n/2-r) with g|g <;> simp [h,g]
theorem global_bound : GlobalBound := by
  intro r m lam P _ _ hR hc N
  let R := ‖lam‖
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let η := lam / (R:ℂ)
  have hn : ‖η‖ = 1 := by simp [η,R,hp.ne']
  have factor : (R:ℂ)*η = lam := by
    have ne : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    dsimp only [η]; field_simp
  let F := (1-X^r)*P
  let q := 2*N-6*(m:ℤ)
  let t := 2*(r:ℤ)-m
  let idx (z : ℤ × ℤ) := q-(m:ℤ)*z.1-t*z.2
  let V (z : ℤ × ℤ) := η^z.2 * doubled F (idx z)
  have hv (z : ℤ × ℤ) : ‖V z‖ ≤ ∑ i ∈ F.support, ‖F.coeff i‖ := by
    simpa [V,norm_mul,norm_zpow,hn] using doubled_bound F (idx z)
  have act (z : ℤ × ℤ) :
      V (z+(1,0)) + V (z+(-1,0)) + (R:ℂ)*V (z+(0,1)) =
        η^z.2*doubled (tri r m lam * F) (idx z + m) := by
    rw [doubled_recurrence]
    have i₁ : idx (z+(1,0)) = idx z + m - 2*m := by dsimp [idx]; ring
    have i₂ : idx (z+(-1,0)) = idx z + m := by dsimp [idx]; ring
    have i₃ : idx (z+(0,1)) = idx z + m - 2*r := by dsimp [idx,t]; ring
    simp only [V,i₁,i₂,i₃,Prod.snd_add,add_zero,zpow_add_one₀ (show η ≠ 0 by
      intro e; simp [e] at hn)]
    linear_combination η^z.2*doubled F (idx z+m-2*r)*factor
  let k (z : ℤ × ℤ) := kernel R hp z.1 z.2
  have eq := transfer R hR V _ hv
  simp only [act] at eq
  have v0 (d : ℤ) : V (d,0) = doubled F (2*N-6*m-m*d) := by simp [V,idx,q]
  simp only [v0,numerator_test] at eq
  have est : ‖∑' z : ℤ × ℤ, (k z:ℂ)*(η^z.2*doubled (tri r m lam*F) (idx z+m))‖ ≤
      ∑' z : ℤ × ℤ, |k z| := by
    apply tsum_of_norm_bounded (kernel_norm R hR).1.hasSum
    intro z
    simp only [norm_mul,norm_zpow,hn,one_zpow,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (digit_bound r m lam P hc _)
  change ‖_‖ < 25*R^3
  rw [show (1-X^r)*mask (‖lam‖^2-1) (X^m)*P = mask (R^2-1) (X^m)*F by dsimp [F,R]; ring]
  change (∑' z : ℤ × ℤ, (k z:ℂ)*(η^z.2*doubled (tri r m lam*F) (idx z+m))) = _ at eq
  rw [eq,norm_neg] at est
  exact est.trans_lt (kernel_norm R hR).2
end OMATrinomial.Walks

end

namespace Green28Trinomial

open Polynomial OMATrinomial

/-- A nonbinary coefficient accounts for the only support index besides the two ends. -/
private theorem shape {P : ℝ[X]} {r : ℕ} (hP : P.Monic) (h₀ : P.coeff 0 = 1)
    (hs : P.support.card ≤ 3) (hr₀ : P.coeff r ≠ 0) (hr₁ : P.coeff r ≠ 1) :
    0 < r ∧ r < P.natDegree ∧ P = tri r P.natDegree (P.coeff r) := by
  have hr : r ≠ 0 := fun e => hr₁ (e ▸ h₀)
  have hm : r < P.natDegree := lt_of_le_of_ne (le_natDegree_of_ne_zero hr₀)
    (fun e => hr₁ (e ▸ hP.coeff_natDegree))
  have hm₀ : P.natDegree ≠ 0 := by omega
  have sub : ({0, r, P.natDegree} : Finset ℕ) ⊆ P.support := by
    simp [Finset.insert_subset_iff, mem_support_iff, h₀, hr₀, hP.coeff_natDegree]
  have heq : ({0, r, P.natDegree} : Finset ℕ) = P.support := by
    apply Finset.eq_of_subset_of_card_le sub
    simpa [Ne.symm hr, Ne.symm hm₀, hm.ne] using hs
  refine ⟨Nat.pos_of_ne_zero hr, hm, ?_⟩
  rw [tri_eq]
  ext i
  by_cases h : i = 0
  · subst i
    simp [coeff_one, coeff_X_pow, hr.symm, hm₀.symm, h₀]
  by_cases h' : i = r
  · subst i
    simp [coeff_one, coeff_X_pow, hr, hm.ne]
  by_cases h'' : i = P.natDegree
  · subst i
    simp [coeff_one, coeff_X_pow, hm₀, hm.ne', hP.coeff_natDegree]
  have hout : i ∉ P.support := by rw [← heq]; simp [h, h', h'']
  simp [coeff_one, coeff_X_pow, h, h', h'', notMem_support_iff.mp hout]

/-- The zero extension used for the walk estimate also satisfies the strip recurrence. -/
private theorem middle_bound {r m : ℕ} {a : ℝ} {Q : ℝ[X]}
    (hr : 0 < r) (hm : r < m) (ha : 0 < a) (ha' : a < 1)
    (hQ : Q.Monic) (hn : NonnegativeCoeffs Q) (h₀ : Q.coeff 0 = 1)
    (hd : IsBinary (tri r m a * Q)) : a ≤ 1 / 2 := by
  have data : TrinomialStrips.Coefficients a r m (coeffZ Q) (coeffZ (tri r m a * Q)) := by
    refine ⟨by simpa [coeffZ] using h₀, fun n h => coeffZ_of_neg Q h, ?_, hd.coeffZ,
      fun n => (recurrence r m a Q n).symm⟩
    intro n
    refine ⟨hn.coeffZ n, ?_⟩
    have upper : coeffZ (tri r m a * Q) n ≤ 1 := by
      rcases hd.coeffZ n with h | h <;> simp [h]
    rw [recurrence] at upper
    linarith [hn.coeffZ (n - m), mul_nonneg ha.le (hn.coeffZ (n - r))]
  apply TrinomialStrips.middle_all_positions data ha ha' hr hm (Q.natDegree : ℤ)
  · simpa only [coeffZ_natCast] using hQ.coeff_natDegree
  · intro n hn'
    rw [coeffZ, if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end Green28Trinomial

open OMATrinomial Green28Trinomial

/-- The support bound suffices without any asymmetry or conjugacy assumptions. -/
theorem OMA.solution : OMA.R_Green28_green_28_R2_H2_R1.H1 := by
  intro P Q hP hQ hp hq hp₀ hq₀ _ _ _ hd hs _ r
  by_contra! h
  obtain ⟨hr, hm, form⟩ := shape hP hp₀ hs h.1 h.2
  have digits : IsBinary (tri r P.natDegree (P.coeff r) * Q) := by
    rw [← form]
    exact hd
  have ha : 0 < P.coeff r := lt_of_le_of_ne (hp r) h.1.symm
  have hlt : P.coeff r < 1 :=
    lt_of_le_of_ne (OMA.R_Green28_green_28_R2_H2_R1.coeff_le_one hQ hp hq hd r) h.2
  have half : P.coeff r < 1 / 2 := by
    refine lt_of_le_of_ne (middle_bound hr hm ha hlt hQ hq hq₀ digits) ?_
    intro he
    have hi := OMA.R_Green28_green_28_R2_H2_R1.coeff_isIntegral hP hQ hd r
    exact half_not_integral (he ▸ hi)
  obtain ⟨c⟩ := OMATrinomial.orient hr hm ha half hQ hq hq₀ digits
  exact Embedded.no_fractional_case Walks.global_bound c
