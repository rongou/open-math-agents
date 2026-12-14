import OMAStatements.S_oeis_a328030
import Mathlib

namespace OMA.S_oeis_a328030

open Matrix

def sum5 (w : Fin 5 → ℤ) : ℤ := w 0 + w 1 + w 2 + w 3 + w 4

def sq5 (w : Fin 5 → ℤ) : ℤ := sum5 fun i => w i ^ 2

def corr5 (w : Fin 5 → ℤ) (k : Fin 5) : ℤ := sum5 fun i => w i * w (i + k)

def size5 (w : Fin 5 → ℤ) : ℤ := 2 * sq5 w - corr5 w 1 - corr5 w 2

def gap5 (w : Fin 5 → ℤ) : ℤ := corr5 w 1 - corr5 w 2

def factor5 (w : Fin 5 → ℤ) : ℤ := size5 w ^ 2 - 5 * gap5 w ^ 2

def determinant16 (x y : Fin 5 → ℤ) : ℤ :=
  sum5 (x + y) * sum5 (x - y) * factor5 (x + y) * factor5 (x - y)

def dot5 (x y : Fin 5 → ℤ) : ℤ := sum5 fun i => x i * y i

def target10 : ℤ := 36860608125

theorem sum5_eq_sum (w : Fin 5 → ℤ) : sum5 w = ∑ i, w i := by
  simp only [sum5, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change w 0 + w 1 + w 2 + w 3 + w 4 = w 0 + (w 1 + (w 2 + (w 3 + w 4)))
  ring

end OMA.S_oeis_a328030

-- The order-five identity and its bounds by sums of squares.

namespace OMA.S_oeis_a328030

open Matrix

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem det_circulant_five (w : Fin 5 → ℤ) :
    4 * (circulant w).det = sum5 w * factor5 w := by
  rw [det_succ_row_zero]
  simp only [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_zero,
    Fin.val_succ, Fin.val_zero, submatrix_apply, circulant_apply, sum5, factor5,
    size5, gap5, sq5, corr5]
  ring!

theorem twice_size5 (w : Fin 5 → ℤ) :
    2 * size5 w = 5 * sq5 w - sum5 w ^ 2 := by
  simp only [size5, sq5, corr5, sum5]
  ring!

theorem sq5_add_sub (x y : Fin 5 → ℤ) :
    sq5 (x + y) + sq5 (x - y) = 2 * (sq5 x + sq5 y) := by
  simp only [sq5, sum5, Pi.add_apply, Pi.sub_apply]
  ring!

theorem sq5_add_eq (x y : Fin 5 → ℤ) :
    sq5 (x + y) = sq5 x + sq5 y + 2 * sum5 (fun i => x i * y i) := by
  simp only [sq5, sum5, Pi.add_apply]
  ring!

theorem sum5_add (x y : Fin 5 → ℤ) : sum5 (x + y) = sum5 x + sum5 y := by
  simp only [sum5, Pi.add_apply]
  ring!

theorem sum5_sub (x y : Fin 5 → ℤ) : sum5 (x - y) = sum5 x - sum5 y := by
  simp only [sum5, Pi.sub_apply]
  ring!

theorem factor5_neg (w : Fin 5 → ℤ) : factor5 (-w) = factor5 w := by
  simp only [factor5, size5, gap5, sq5, corr5, sum5, Pi.neg_apply]
  ring!

theorem determinant16_swap (x y : Fin 5 → ℤ) :
    determinant16 y x = -determinant16 x y := by
  rw [determinant16, determinant16, add_comm y x, show y - x = -(x - y) by abel,
    factor5_neg, show sum5 (-(x - y)) = -sum5 (x - y) by
      simp only [sum5, Pi.neg_apply]
      ring]
  ring!

theorem size5_gap5_bounds (w : Fin 5 → ℤ) :
    0 ≤ size5 w ∧ -(3 * size5 w) ≤ 5 * gap5 w ∧ 5 * gap5 w ≤ 3 * size5 w := by
  let a := sq5 w - corr5 w 1
  let b := sq5 w - corr5 w 2
  have ha : 2 * a = sum5 (fun i => (w i - w (i + 1)) ^ 2) := by
    simp only [a, sq5, corr5, sum5]
    ring!
  have hb : 2 * b = sum5 (fun i => (w i - w (i + 2)) ^ 2) := by
    simp only [b, sq5, corr5, sum5]
    ring!
  have hab : 8 * b - 2 * a = sum5 (fun i => (w i - 2 * w (i + 3) + w (i + 1)) ^ 2) := by
    simp only [a, b, sq5, corr5, sum5]
    ring!
  have hba : 8 * a - 2 * b = sum5 (fun i => (w i - 2 * w (i + 1) + w (i + 2)) ^ 2) := by
    simp only [a, b, sq5, corr5, sum5]
    ring!
  have hnonneg (f : Fin 5 → ℤ) : 0 ≤ sum5 (fun i => (f i) ^ 2) := by
    unfold sum5
    positivity
  have ha' := hnonneg (fun i => w i - w (i + 1))
  have hb' := hnonneg (fun i => w i - w (i + 2))
  have hab' := hnonneg (fun i => w i - 2 * w (i + 3) + w (i + 1))
  have hba' := hnonneg (fun i => w i - 2 * w (i + 1) + w (i + 2))
  rw [← ha] at ha'
  rw [← hb] at hb'
  rw [← hab] at hab'
  rw [← hba] at hba'
  have hsize : size5 w = a + b := by
    dsimp [size5, a, b]
    ring!
  have hgap : gap5 w = b - a := by
    dsimp [gap5, a, b]
    ring!
  rw [hsize, hgap]
  constructor
  · linarith
  constructor <;> linarith

theorem abs_factor5_le (w : Fin 5 → ℤ) : |factor5 w| ≤ size5 w ^ 2 := by
  obtain ⟨hsize, hl, hu⟩ := size5_gap5_bounds w
  have hs : (5 * gap5 w) ^ 2 ≤ (3 * size5 w) ^ 2 := by
    exact sq_le_sq' hl hu
  apply abs_le.mpr
  constructor <;> unfold factor5 <;>
    nlinarith only [hs, sq_nonneg (size5 w), sq_nonneg (gap5 w)]

end OMA.S_oeis_a328030

-- Determinant-preserving block elimination over the integers.

namespace OMA.S_oeis_a328030

open Matrix

-- Parity and residue modulo five are the coordinates of an index modulo ten.
def evenPlace : Fin 5 → Fin 10 := ![0, 6, 2, 8, 4]
def oddPlace : Fin 5 → Fin 10 := ![5, 1, 7, 3, 9]

def parityPlace : Fin 5 ⊕ Fin 5 → Fin 10 := Sum.elim evenPlace oddPlace

theorem parity_bijective : Function.Bijective parityPlace := by decide +kernel

noncomputable def parityEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
  Equiv.ofBijective parityPlace parity_bijective

theorem parity_subtract :
    (∀ i j, evenPlace i - evenPlace j = evenPlace (i - j)) ∧
    (∀ i j, evenPlace i - oddPlace j = oddPlace (i - j)) ∧
    (∀ i j, oddPlace i - evenPlace j = oddPlace (i - j)) ∧
    (∀ i j, oddPlace i - oddPlace j = evenPlace (i - j)) := by decide +kernel

theorem det_block_pair (A B : Matrix (Fin 5) (Fin 5) ℤ) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  let L : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := fromBlocks 1 0 (-1) 1
  let R : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := fromBlocks 1 0 1 1
  have hL : L.det = 1 := by simp [L]
  have hR : R.det = 1 := by simp [R]
  have h : L * fromBlocks A B B A * R = fromBlocks (A + B) B 0 (A - B) := by
    simp [L, R, fromBlocks_multiply, sub_eq_add_neg, add_comm]
  have hd := congrArg Matrix.det h
  simpa only [det_mul, hL, hR, one_mul, mul_one, det_fromBlocks_zero₂₁] using hd

theorem det_circulant_ten (w : Fin 10 → ℤ) :
    (circulant w).det =
      (circulant ((w ∘ evenPlace) + (w ∘ oddPlace))).det *
      (circulant ((w ∘ evenPlace) - (w ∘ oddPlace))).det := by
  let A := circulant (w ∘ evenPlace)
  let B := circulant (w ∘ oddPlace)
  have h : (circulant w).submatrix parityEquiv parityEquiv = fromBlocks A B B A := by
    ext i j
    rcases parity_subtract with ⟨hee, heo, hoe, hoo⟩
    cases i <;> cases j
    · exact congrArg w (hee _ _)
    · exact congrArg w (heo _ _)
    · exact congrArg w (hoe _ _)
    · exact congrArg w (hoo _ _)
  rw [← det_submatrix_equiv_self parityEquiv (circulant w), h, det_block_pair]
  rw [circulant_add, circulant_sub]

theorem scaled_det_circulant_ten (w : Fin 10 → ℤ) :
    16 * (circulant w).det = determinant16 (w ∘ evenPlace) (w ∘ oddPlace) := by
  rw [det_circulant_ten, determinant16]
  set u := (w ∘ evenPlace) + (w ∘ oddPlace)
  set v := (w ∘ evenPlace) - (w ∘ oddPlace)
  calc
    16 * ((circulant u).det * (circulant v).det) =
        (4 * (circulant u).det) * (4 * (circulant v).det) := by ring
    _ = sum5 u * sum5 v * factor5 u * factor5 v := by
      rw [det_circulant_five, det_circulant_five]
      ring

end OMA.S_oeis_a328030

-- Scalar bounds force a parity-sum difference of nine and three possible dot products.

namespace OMA.S_oeis_a328030

theorem possible_sum_difference :
    ∀ k : Fin 28, let s : ℤ := k.val
      s % 2 = 1 → 4096 * target10 ≤ 55 * s * (825 - s ^ 2) ^ 4 → s = 9 := by
  decide +kernel

theorem possible_dot_product :
    ∀ k : Fin 185, let p : ℤ := k.val
      let U := 5 * p - 550
      0 ≤ U → U ≤ 372 →
      16 * target10 ≤ 55 * 9 * (U * (372 - U)) ^ 2 →
      p = 146 ∨ p = 147 ∨ p = 148 := by
  decide +kernel

theorem determinant16_prune (x y : Fin 5 → ℤ)
    (hSum : sum5 x + sum5 y = 55) (hSq : sq5 x + sq5 y = 385)
    (hs : 0 < sum5 (x - y)) (hbig : 16 * target10 ≤ |determinant16 x y|) :
    sum5 x = 32 ∧ (dot5 x y = 146 ∨ dot5 x y = 147 ∨ dot5 x y = 148) := by
  let s := sum5 (x - y)
  let U := size5 (x + y)
  let V := size5 (x - y)
  let P := dot5 x y
  have h55 : sum5 (x + y) = 55 := (sum5_add x y).trans hSum
  have hsOdd : s % 2 = 1 := by
    dsimp [s]
    rw [sum5_sub]
    omega
  have hU : 0 ≤ U := (size5_gap5_bounds _).1
  have hV : 0 ≤ V := (size5_gap5_bounds _).1
  have hUV : 2 * (U + V) = 825 - s ^ 2 := by
    have hu := twice_size5 (x + y)
    have hv := twice_size5 (x - y)
    have h := sq5_add_sub x y
    rw [h55] at hu
    rw [hSq] at h
    dsimp [s, U, V]
    linarith only [hu, hv, h]
  have hsmall : s ≤ 27 := by
    by_contra! h
    have h28 : 29 ≤ s := by omega
    have hsq : (29 : ℤ) ^ 2 ≤ s ^ 2 := by
      gcongr
    linarith only [hUV, hU, hV, hsq]
  have hbound : |determinant16 x y| ≤ 55 * s * (U * V) ^ 2 := by
    unfold determinant16
    rw [h55]
    simp only [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 55 by decide),
      abs_of_pos hs]
    calc
      _ ≤ 55 * s * U ^ 2 * V ^ 2 := by
        gcongr
        · exact abs_factor5_le _
        · exact abs_factor5_le _
      _ = _ := by ring
  have hprod : 16 * (U * V) ≤ (825 - s ^ 2) ^ 2 := by
    have h := congrArg (fun z : ℤ => z ^ 2) hUV
    nlinarith only [h, sq_nonneg (U - V)]
  have hprodSq : (16 * (U * V)) ^ 2 ≤ ((825 - s ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod 2
  have hscalar : 4096 * target10 ≤ 55 * s * (825 - s ^ 2) ^ 4 :=
    calc
      _ ≤ 256 * |determinant16 x y| := by linarith only [hbig]
      _ ≤ 256 * (55 * s * (U * V) ^ 2) := by gcongr
      _ = 55 * s * (16 * (U * V)) ^ 2 := by ring
      _ ≤ 55 * s * ((825 - s ^ 2) ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hs9 : s = 9 := by
    let k : Fin 28 := ⟨s.toNat, by omega⟩
    have hk : (k.val : ℤ) = s := by
      exact Int.toNat_of_nonneg (le_of_lt hs)
    simpa only [hk] using possible_sum_difference k
      (by simpa only [hk] using hsOdd) (by simpa only [hk] using hscalar)
  have hUeq : U = 5 * P - 550 := by
    have hu := twice_size5 (x + y)
    have h := sq5_add_eq x y
    rw [h55] at hu
    dsimp [U, P, dot5]
    linarith only [hu, h, hSq]
  have hVeq : V = 372 - U := by
    rw [hs9] at hUV
    linarith only [hUV]
  have hUle : U ≤ 372 := by omega
  have hP : 0 ≤ P ∧ P < 185 := by omega
  constructor
  · change sum5 (x - y) = 9 at hs9
    rw [sum5_sub] at hs9
    omega
  · let k : Fin 185 := ⟨P.toNat, by omega⟩
    have hk : (k.val : ℤ) = P := Int.toNat_of_nonneg hP.1
    have hpbound : 16 * target10 ≤ 55 * 9 * (U * (372 - U)) ^ 2 := by
      rw [hs9, hVeq] at hbound
      exact hbig.trans hbound
    simpa only [hk] using possible_dot_product k
      (by simpa only [hk, ← hUeq] using hU)
      (by simpa only [hk, ← hUeq] using hUle)
      (by simpa only [hk, ← hUeq] using hpbound)

end OMA.S_oeis_a328030

-- Affine reindexing preserves the scaled determinant and normalizes the first two labels.

namespace OMA.S_oeis_a328030

def affine5 (a d i : Fin 5) : Fin 5 := a + d * i

theorem affine5_bijective : ∀ a d : Fin 5, d ≠ 0 → Function.Bijective (affine5 a d) := by
  decide +kernel

theorem affine5_step : ∀ a d i k : Fin 5,
    affine5 a d (i + k) = affine5 a d i + d * k := by
  decide +kernel

theorem affine5_start : ∀ a b : Fin 5, a ≠ b →
    ∃ d : Fin 5, d ≠ 0 ∧ affine5 a d 0 = a ∧ affine5 a d 1 = b := by
  decide +kernel

noncomputable def affineEquiv (a d : Fin 5) (hd : d ≠ 0) : Fin 5 ≃ Fin 5 :=
  Equiv.ofBijective (affine5 a d) (affine5_bijective a d hd)

theorem sum5_affine (a d : Fin 5) (hd : d ≠ 0) (w : Fin 5 → ℤ) :
    sum5 (w ∘ affine5 a d) = sum5 w := by
  simp only [sum5_eq_sum]
  exact (affineEquiv a d hd).sum_comp w

theorem corr5_affine (a d : Fin 5) (hd : d ≠ 0) (w : Fin 5 → ℤ) (k : Fin 5) :
    corr5 (w ∘ affine5 a d) k = corr5 w (d * k) := by
  simp only [corr5, sum5_eq_sum, Function.comp_apply, affine5_step]
  exact (affineEquiv a d hd).sum_comp (fun i => w i * w (i + d * k))

theorem factor5_affine (a d : Fin 5) (hd : d ≠ 0) (w : Fin 5 → ℤ) :
    factor5 (w ∘ affine5 a d) = factor5 w := by
  have hsq : sq5 (w ∘ affine5 a d) = sq5 w :=
    sum5_affine a d hd (fun i => w i ^ 2)
  have h3 : corr5 w 3 = corr5 w 2 := by
    simp only [corr5, sum5]
    ring!
  have h4 : corr5 w 4 = corr5 w 1 := by
    simp only [corr5, sum5]
    ring!
  have hp :
      (corr5 w (d * 1) = corr5 w 1 ∧ corr5 w (d * 2) = corr5 w 2) ∨
      (corr5 w (d * 1) = corr5 w 2 ∧ corr5 w (d * 2) = corr5 w 1) := by
    fin_cases d
    · exact False.elim (hd rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, h4⟩
    · exact Or.inr ⟨h3, rfl⟩
    · exact Or.inl ⟨h4, h3⟩
  rcases hp with ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩ <;>
    simp only [factor5, size5, hsq, gap5, corr5_affine a d hd, hfirst, hsecond]
  ring

theorem determinant16_affine (a d : Fin 5) (hd : d ≠ 0) (x y : Fin 5 → ℤ) :
    determinant16 (x ∘ affine5 a d) (y ∘ affine5 a d) = determinant16 x y := by
  change sum5 ((x + y) ∘ affine5 a d) * sum5 ((x - y) ∘ affine5 a d) *
    factor5 ((x + y) ∘ affine5 a d) * factor5 ((x - y) ∘ affine5 a d) = _
  simp only [sum5_affine a d hd, factor5_affine a d hd, determinant16]

theorem dot5_affine (a d : Fin 5) (hd : d ≠ 0) (x y : Fin 5 → ℤ) :
    dot5 (x ∘ affine5 a d) (y ∘ affine5 a d) = dot5 x y :=
  sum5_affine a d hd (fun i => x i * y i)

-- Put the smallest two values in slots zero and one using the same affine map
-- for both rows.
theorem affine5_normalize (x : Fin 5 → Fin 10) (hx : Function.Injective x) :
    ∃ a d : Fin 5, d ≠ 0 ∧
      (∀ i : Fin 5, i ≠ 0 → x (affine5 a d 0) < x (affine5 a d i)) ∧
      (∀ i : Fin 5, i ≠ 0 → i ≠ 1 → x (affine5 a d 1) < x (affine5 a d i)) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hne : (Finset.univ.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (Finset.univ.erase a) x hne
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  obtain ⟨d, hd, h0, h1⟩ := affine5_start a b hba.symm
  have hi := (affine5_bijective a d hd).1
  refine ⟨a, d, hd, ?_, ?_⟩
  · intro i hi0
    have hle : x (affine5 a d 0) ≤ x (affine5 a d i) := by
      rw [h0]
      exact ha _ (Finset.mem_univ _)
    exact lt_of_le_of_ne hle (fun he => hi0 (hi (hx he)).symm)
  · intro i hi0 hi1
    have hmem : affine5 a d i ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨fun he => hi0 (hi (he.trans h0.symm)), Finset.mem_univ _⟩
    have hle : x (affine5 a d 1) ≤ x (affine5 a d i) := by
      rw [h1]
      exact hmin _ hmem
    exact lt_of_le_of_ne hle (fun he => hi1 (hi (hx he)).symm)

end OMA.S_oeis_a328030

-- The finite search checks one five-element subset at a time.

namespace OMA.S_oeis_a328030


def indexOrder (r : List (Fin 5)) (i : Fin 5) : Fin 5 := r[i.val]?.getD 0

def tailOrders : List (List (Fin 5)) :=
  ([2, 3, 4] : List (Fin 5)).permutations'.map fun r => 0 :: 1 :: r

def allOrders : List (List (Fin 5)) := (List.finRange 5).permutations'

def validDot (p : ℤ) : Bool := p == 146 || p == 147 || p == 148

def checkPair (x y : Fin 5 → ℤ) : Bool :=
  allOrders.all fun pairing =>
    let y' := y ∘ indexOrder pairing
    if validDot (dot5 x y') then
      tailOrders.all fun order =>
        decide (|determinant16 (x ∘ indexOrder order) (y' ∘ indexOrder order)| <
          16 * target10)
    else true


end OMA.S_oeis_a328030

namespace OMA.S_oeis_a328030

def subsetRows : Fin 14 → (Fin 5 → Fin 10) × (Fin 5 → Fin 10) :=
  ![
  (![0, 3, 7, 8, 9], ![1, 2, 4, 5, 6]),
  (![0, 4, 6, 8, 9], ![1, 2, 3, 5, 7]),
  (![0, 5, 6, 7, 9], ![1, 2, 3, 4, 8]),
  (![1, 2, 7, 8, 9], ![0, 3, 4, 5, 6]),
  (![1, 3, 6, 8, 9], ![0, 2, 4, 5, 7]),
  (![1, 4, 5, 8, 9], ![0, 2, 3, 6, 7]),
  (![1, 4, 6, 7, 9], ![0, 2, 3, 5, 8]),
  (![1, 5, 6, 7, 8], ![0, 2, 3, 4, 9]),
  (![2, 3, 5, 8, 9], ![0, 1, 4, 6, 7]),
  (![2, 3, 6, 7, 9], ![0, 1, 4, 5, 8]),
  (![2, 4, 5, 7, 9], ![0, 1, 3, 6, 8]),
  (![2, 4, 6, 7, 8], ![0, 1, 3, 5, 9]),
  (![3, 4, 5, 6, 9], ![0, 1, 2, 7, 8]),
  (![3, 4, 5, 7, 8], ![0, 1, 2, 6, 9])
  ]

def checkSubset (k : Fin 14) : Bool :=
  checkPair (label ∘ (subsetRows k).1) (label ∘ (subsetRows k).2)

set_option maxHeartbeats 1000000 in
theorem checkSubset_0 : checkSubset 0 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_1 : checkSubset 1 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_2 : checkSubset 2 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_3 : checkSubset 3 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_4 : checkSubset 4 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_5 : checkSubset 5 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_6 : checkSubset 6 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_7 : checkSubset 7 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_8 : checkSubset 8 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_9 : checkSubset 9 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_10 : checkSubset 10 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_11 : checkSubset 11 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_12 : checkSubset 12 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem checkSubset_13 : checkSubset 13 = true := by decide +kernel

theorem checkSubset_all (k : Fin 14) : checkSubset k = true := by
  fin_cases k
  · exact checkSubset_0
  · exact checkSubset_1
  · exact checkSubset_2
  · exact checkSubset_3
  · exact checkSubset_4
  · exact checkSubset_5
  · exact checkSubset_6
  · exact checkSubset_7
  · exact checkSubset_8
  · exact checkSubset_9
  · exact checkSubset_10
  · exact checkSubset_11
  · exact checkSubset_12
  · exact checkSubset_13

end OMA.S_oeis_a328030

namespace OMA.S_oeis_a328030

open Finset

set_option maxHeartbeats 3000000 in
theorem subsetRows_cover :
    ∀ X : Finset (Fin 10), X.card = 5 → (∑ i ∈ X, label i) = 32 →
      ∃ k : Fin 14, univ.image (subsetRows k).1 = X ∧ univ.image (subsetRows k).2 = Xᶜ := by
  decide +kernel

theorem subsetRows_ordered :
    ∀ k : Fin 14, ∀ i j : Fin 5, i < j → (subsetRows k).1 i < (subsetRows k).1 j := by
  decide +kernel

theorem indexOrder_ofFn (p : Fin 5 → Fin 5) (i : Fin 5) :
    indexOrder (List.ofFn p) i = p i := by
  simp only [indexOrder, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

theorem allOrders_contains (p : Equiv.Perm (Fin 5)) : List.ofFn p ∈ allOrders := by
  apply List.mem_permutations'.mpr
  rw [List.ofFn_eq_map]
  exact p.map_finRange_perm

theorem tailOrders_contains :
    ∀ a b c : Fin 5, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → c ≠ 0 → c ≠ 1 →
      a ≠ b → a ≠ c → b ≠ c → [0, 1, a, b, c] ∈ tailOrders := by
  decide +kernel

theorem tailOrders_contains_ofFn (p : Equiv.Perm (Fin 5)) (h0 : p 0 = 0) (h1 : p 1 = 1) :
    List.ofFn p ∈ tailOrders := by
  have hp (i j : Fin 5) (h : i ≠ j) : p i ≠ p j := fun he => h (p.injective he)
  have h : List.ofFn p = [p 0, p 1, p 2, p 3, p 4] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [h, h0, h1]
  apply tailOrders_contains
  all_goals
    first
    | rw [← h0]; apply hp; decide
    | rw [← h1]; apply hp; decide
    | apply hp; decide

theorem index_of_values (basis w : Fin 5 → Fin 10) (hw : Function.Injective w)
    (hmem : ∀ i, w i ∈ univ.image basis) :
    ∃ p : Equiv.Perm (Fin 5), ∀ i, basis (p i) = w i := by
  have hp (i : Fin 5) : ∃ j, basis j = w i := by simpa using hmem i
  choose p hp using hp
  have hinj : Function.Injective p := by
    intro i j hij
    apply hw
    rw [← hp i, ← hp j, hij]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), hp⟩

theorem ordered_seed_agrees (a x : Fin 5 → Fin 10) (p : Equiv.Perm (Fin 5))
    (ha : StrictMono a) (hp : ∀ i, a (p i) = x i)
    (h0 : ∀ i : Fin 5, i ≠ 0 → x 0 < x i)
    (h1 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → x 1 < x i) :
    p 0 = 0 ∧ p 1 = 1 := by
  have hp0 : p 0 = 0 := by
    by_contra h
    obtain ⟨j, hj⟩ := p.surjective 0
    have hj0 : j ≠ 0 := fun he => h (he ▸ hj)
    have hlt : (0 : Fin 5) < p 0 := by omega
    have hs : a (p j) < a (p 0) := ha (by rw [hj]; exact hlt)
    rw [hp j, hp 0] at hs
    exact (not_lt_of_ge (h0 j hj0).le) hs
  refine ⟨hp0, ?_⟩
  by_contra h
  obtain ⟨j, hj⟩ := p.surjective 1
  have hj0 : j ≠ 0 := by
    intro he
    subst j
    rw [hp0] at hj
    contradiction
  have hj1 : j ≠ 1 := fun he => h (he ▸ hj)
  have hp10 : p 1 ≠ 0 := by
    rw [← hp0]
    exact fun he => by have := p.injective he; contradiction
  have hlt : (1 : Fin 5) < p 1 := by omega
  have hs : a (p j) < a (p 1) := ha (by rw [hj]; exact hlt)
  rw [hp j, hp 1] at hs
  exact (not_lt_of_ge (h1 j hj0 hj1).le) hs

theorem checkPair_sound (a b : Fin 5 → ℤ)
    (hcheck : checkPair a b = true)
    (pairing order : List (Fin 5)) (hp : pairing ∈ allOrders) (ho : order ∈ tailOrders)
    (hP : validDot (dot5 a (b ∘ indexOrder pairing)) = true) :
    |determinant16 (a ∘ indexOrder order) (b ∘ indexOrder pairing ∘ indexOrder order)| <
      16 * target10 := by
  unfold checkPair at hcheck
  have h := List.all_eq_true.mp hcheck pairing hp
  dsimp only at h
  rw [if_pos hP] at h
  exact of_decide_eq_true (List.all_eq_true.mp h order ho)

theorem normalized_certificate (x y : Fin 5 → Fin 10)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hdis : ∀ i j, x i ≠ y j)
    (h0 : ∀ i : Fin 5, i ≠ 0 → x 0 < x i)
    (h1 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → x 1 < x i)
    (hSum : sum5 (label ∘ x) = 32)
    (hP : dot5 (label ∘ x) (label ∘ y) = 146 ∨
      dot5 (label ∘ x) (label ∘ y) = 147 ∨ dot5 (label ∘ x) (label ∘ y) = 148) :
    |determinant16 (label ∘ x) (label ∘ y)| < 16 * target10 := by
  let X := univ.image x
  have hcard : X.card = 5 := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hSumX : (∑ i ∈ X, label i) = 32 := by
    rw [Finset.sum_image (fun i _ j _ h => hx h)]
    rw [sum5_eq_sum] at hSum
    exact hSum
  obtain ⟨k, hkx, hky⟩ := subsetRows_cover X hcard hSumX
  let a := (subsetRows k).1
  let b := (subsetRows k).2
  obtain ⟨p, hp⟩ := index_of_values a x hx (by
    intro i
    rw [show univ.image a = X from hkx]
    exact mem_image_of_mem x (mem_univ i))
  obtain ⟨q, hq⟩ := index_of_values b y hy (by
    intro i
    rw [show univ.image b = Xᶜ from hky]
    simp only [mem_compl, X, mem_image, mem_univ, true_and, not_exists]
    exact fun j => hdis j i)
  obtain ⟨hp0, hp1⟩ := ordered_seed_agrees a x p (subsetRows_ordered k) hp h0 h1
  let paired := p.symm.trans q
  let pairing := List.ofFn paired
  let order := List.ofFn (p : Fin 5 → Fin 5)
  have ha : label ∘ a ∘ indexOrder order = label ∘ x := by
    funext i
    simp only [Function.comp_apply, order, indexOrder_ofFn, hp]
  have hb : label ∘ b ∘ indexOrder pairing ∘ indexOrder order = label ∘ y := by
    funext i
    simp only [Function.comp_apply, order, pairing, indexOrder_ofFn, paired,
      Equiv.trans_apply, Equiv.symm_apply_apply, hq]
  have hd : dot5 (label ∘ a) (label ∘ b ∘ indexOrder pairing) =
      dot5 (label ∘ x) (label ∘ y) := by
    rw [← ha, ← hb]
    simp only [dot5, sum5_eq_sum]
    exact (Equiv.sum_comp p (fun i => (label ∘ a) i * (label ∘ b ∘ indexOrder pairing) i)).symm
  have hvalid : validDot (dot5 (label ∘ a) (label ∘ b ∘ indexOrder pairing)) = true := by
    rw [hd]
    rcases hP with h | h | h <;> rw [h] <;> decide
  have ht := checkPair_sound _ _ (checkSubset_all k) pairing order
    (allOrders_contains paired) (tailOrders_contains_ofFn p hp0 hp1) hvalid
  rw [show (label ∘ a) ∘ indexOrder order = label ∘ x from ha,
    show (label ∘ b) ∘ indexOrder pairing ∘ indexOrder order = label ∘ y from hb] at ht
  exact ht

end OMA.S_oeis_a328030

-- Moura’s witness with the first two rows swapped, and its integer elimination certificate.

namespace OMA.S_oeis_a328030

def witness : Matrix (Fin 10) (Fin 10) (Fin 10) :=
  !![8, 4, 2, 7, 9, 6, 3, 1, 5, 0;
    0, 8, 4, 2, 7, 9, 6, 3, 1, 5;
    4, 1, 7, 9, 6, 3, 2, 5, 0, 8;
    2, 7, 9, 6, 3, 1, 5, 0, 8, 4;
    7, 9, 6, 4, 1, 5, 0, 8, 3, 2;
    9, 6, 3, 1, 5, 0, 8, 4, 2, 7;
    6, 3, 1, 5, 0, 8, 4, 2, 7, 9;
    3, 2, 5, 0, 8, 4, 1, 7, 9, 6;
    1, 5, 0, 8, 4, 2, 7, 9, 6, 3;
    5, 0, 8, 3, 2, 7, 9, 6, 4, 1]

def elimination : Matrix (Fin 10) (Fin 10) (ℤ) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 9, 0, 0, 0, 0, 0, 0, 0, 0;
    -43, 7, 76, 0, 0, 0, 0, 0, 0, 0;
    54, -212, -209, 257, 0, 0, 0, 0, 0, 0;
    -1197, 1271, 1727, -2351, 990, 0, 0, 0, 0, 0;
    2085, -1850, -2878, 4091, -2361, 409, 0, 0, 0, 0;
    -56593, 14674, -53946, 125297, -200747, 96587, 146944, 0, 0, 0;
    1173653, -1030094, -1925031, 1849172, -736553, -849934, 742504, 934773, 0, 0;
    4060546, -10641366, -14767865, 11243025, -3355594, -6886021, 6703384, 13217587, 5058814, 0;
    6741566, -1600469, -5501059, 424481, 3051911, -3603844, -6600059, -2218934, 1839631, 5029711]

def upper : Matrix (Fin 10) (Fin 10) (ℤ) :=
  !![9, 5, 3, 8, 10, 7, 4, 2, 6, 1;
    0, 76, 42, 19, 62, 83, 59, 34, 12, 53;
    0, 0, 514, 437, 158, 73, 105, 398, -168, 683;
    0, 0, 0, -495, -1591, -2064, -353, -1737, 2004, -1814;
    0, 0, 0, 0, 2863, 12477, -3826, 19611, -20112, 13187;
    0, 0, 0, 0, 0, -20992, 12622, -35611, 34534, -18273;
    0, 0, 0, 0, 0, 0, 1869546, -1135825, 1425842, 1812317;
    0, 0, 0, 0, 0, 0, 0, -12647035, 29490995, -8127010;
    0, 0, 0, 0, 0, 0, 0, 0, 276634105, -21846055;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -134038575]

end OMA.S_oeis_a328030

namespace OMA.S_oeis_a328030

open Matrix

theorem witness_isLatin : IsLatin witness := by
  have hrows : ∀ i : Fin 10, (List.ofFn (fun j : Fin 10 => witness i j)).Nodup := by
    decide +kernel
  have hcolumns : ∀ j : Fin 10, (List.ofFn (fun i : Fin 10 => witness i j)).Nodup := by
    decide +kernel
  exact ⟨fun i => Finite.injective_iff_bijective.mp (List.nodup_ofFn.mp (hrows i)),
    fun j => Finite.injective_iff_bijective.mp (List.nodup_ofFn.mp (hcolumns j))⟩

def checkEliminationEntry (i j : Fin 10) : Bool :=
  (elimination * witness.map label) i j == upper i j

set_option maxHeartbeats 1000000 in
theorem elimination_mul_witness : elimination * witness.map label = upper := by
  have h : ∀ i j : Fin 10, checkEliminationEntry i j = true := by
    decide +kernel
  exact Matrix.ext fun i j => beq_iff_eq.mp (h i j)

theorem elimination_isLower : elimination.IsLowerTriangular := by
  decide +kernel

theorem upper_isUpper : upper.IsUpperTriangular := by
  decide +kernel

theorem witness_det : (witness.map label).det = target10 := by
  have h := congrArg Matrix.det elimination_mul_witness
  rw [det_mul, det_of_isLowerTriangular _ elimination_isLower,
    det_of_isUpperTriangular upper_isUpper] at h
  have hdiag : (∏ i, upper i i) = (∏ i, elimination i i) * target10 := by
    decide +kernel
  have hnonzero : (∏ i, elimination i i) ≠ 0 := by
    decide +kernel
  exact mul_left_cancel₀ hnonzero (h.trans hdiag)

end OMA.S_oeis_a328030

namespace OMA.S_oeis_a328030

open Matrix

theorem parity_totals (x y : Fin 5 → Fin 10) (hb : Function.Bijective (Sum.elim x y)) :
    sum5 (label ∘ x) + sum5 (label ∘ y) = 55 ∧
      sq5 (label ∘ x) + sq5 (label ∘ y) = 385 := by
  let e := Equiv.ofBijective (Sum.elim x y) hb
  have h (f : Fin 10 → ℤ) : sum5 (f ∘ x) + sum5 (f ∘ y) = ∑ i, f i := by
    simp only [sum5_eq_sum]
    calc
      _ = ∑ i, f (e i) := (Fintype.sum_sum_type (fun i => f (e i))).symm
      _ = _ := e.sum_comp f
  exact ⟨(h label).trans (by decide +kernel), (h (fun i => label i ^ 2)).trans (by decide +kernel)⟩

theorem determinant16_lt_positive (x y : Fin 5 → Fin 10)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hdis : ∀ i j, x i ≠ y j)
    (hSum : sum5 (label ∘ x) + sum5 (label ∘ y) = 55)
    (hSq : sq5 (label ∘ x) + sq5 (label ∘ y) = 385)
    (hs : 0 < sum5 ((label ∘ x) - (label ∘ y))) :
    |determinant16 (label ∘ x) (label ∘ y)| < 16 * target10 := by
  by_contra! hbig
  obtain ⟨hsum, hP⟩ := determinant16_prune _ _ hSum hSq hs hbig
  obtain ⟨a, d, hd, h0, h1⟩ := affine5_normalize x hx
  let e := affine5 a d
  have he := (affine5_bijective a d hd).1
  have hsum' : sum5 (label ∘ (x ∘ e)) = 32 := (sum5_affine a d hd _).trans hsum
  have hdot := dot5_affine a d hd (label ∘ x) (label ∘ y)
  have hP' : dot5 (label ∘ (x ∘ e)) (label ∘ (y ∘ e)) = 146 ∨
      dot5 (label ∘ (x ∘ e)) (label ∘ (y ∘ e)) = 147 ∨
      dot5 (label ∘ (x ∘ e)) (label ∘ (y ∘ e)) = 148 := by
    change dot5 ((label ∘ x) ∘ e) ((label ∘ y) ∘ e) = 146 ∨
      dot5 ((label ∘ x) ∘ e) ((label ∘ y) ∘ e) = 147 ∨
      dot5 ((label ∘ x) ∘ e) ((label ∘ y) ∘ e) = 148
    rwa [hdot]
  have h := normalized_certificate (x ∘ e) (y ∘ e) (hx.comp he) (hy.comp he)
    (fun i j => hdis (e i) (e j)) h0 h1 hsum' hP'
  change |determinant16 ((label ∘ x) ∘ e) ((label ∘ y) ∘ e)| < _ at h
  rw [determinant16_affine a d hd] at h
  exact (not_lt_of_ge hbig) h

theorem determinant16_lt (x y : Fin 5 → Fin 10) (hb : Function.Bijective (Sum.elim x y)) :
    |determinant16 (label ∘ x) (label ∘ y)| < 16 * target10 := by
  have hx : Function.Injective x := fun _ _ h =>
    Sum.inl.inj (hb.1 (show Sum.elim x y (Sum.inl _) = Sum.elim x y (Sum.inl _) from h))
  have hy : Function.Injective y := fun _ _ h =>
    Sum.inr.inj (hb.1 (show Sum.elim x y (Sum.inr _) = Sum.elim x y (Sum.inr _) from h))
  have hdis (i j : Fin 5) : x i ≠ y j :=
    fun h => Sum.inl_ne_inr (hb.1 (show Sum.elim x y (Sum.inl i) = Sum.elim x y (Sum.inr j) from h))
  obtain ⟨hSum, hSq⟩ := parity_totals x y hb
  by_cases hs : 0 < sum5 ((label ∘ x) - (label ∘ y))
  · exact determinant16_lt_positive x y hx hy hdis hSum hSq hs
  · have hs' : 0 < sum5 ((label ∘ y) - (label ∘ x)) := by
      rw [sum5_sub] at hs ⊢
      omega
    have h := determinant16_lt_positive y x hy hx (fun i j => (hdis j i).symm)
      ((add_comm _ _).trans hSum) ((add_comm _ _).trans hSq) hs'
    rwa [determinant16_swap, abs_neg] at h

theorem all_circulants_lt (p : Equiv.Perm (Fin 10)) :
    (circulant (fun i => label (p i))).det < target10 := by
  let w := label ∘ p
  have h : Sum.elim ((p : Fin 10 → Fin 10) ∘ evenPlace) (p ∘ oddPlace) =
      p ∘ parityPlace := by
    funext i
    cases i <;> rfl
  have hb := determinant16_lt ((p : Fin 10 → Fin 10) ∘ evenPlace) (p ∘ oddPlace)
    (h ▸ p.bijective.comp parity_bijective)
  change |determinant16 (w ∘ evenPlace) (w ∘ oddPlace)| < _ at hb
  rw [← scaled_det_circulant_ten, abs_mul,
    abs_of_nonneg (show (0 : ℤ) ≤ 16 by decide)] at hb
  change (circulant w).det < target10
  linarith only [hb, le_abs_self (circulant w).det]

theorem circulantMax_lt_target : circulantMax 10 < target10 := by
  suffices h : circulantMax 10 ≤ target10 - 1 by omega
  apply csSup_le
  · exact ⟨_, ⟨Equiv.refl _, rfl⟩⟩
  · rintro _ ⟨p, rfl⟩
    have h := all_circulants_lt p
    omega

theorem target_le_latinMax : target10 ≤ latinMax 10 := by
  apply le_csSup
  · apply Set.Finite.bddAbove
    exact (Set.finite_range (fun M : Matrix (Fin 10) (Fin 10) (Fin 10) =>
      (M.map label).det)).subset (by
        rintro d ⟨M, _, h⟩
        exact ⟨M, h⟩)
  · exact ⟨witness, witness_isLatin, witness_det⟩

theorem maxima_differ : ¬ (∀ n : ℕ, circulantMax n = latinMax n) := by
  intro h
  have hlt := circulantMax_lt_target
  rw [h 10] at hlt
  exact not_lt_of_ge target_le_latinMax hlt

end OMA.S_oeis_a328030

theorem OMA.solution : type_of% @OMA.S_oeis_a328030.main :=
  OMA.S_oeis_a328030.maxima_differ
