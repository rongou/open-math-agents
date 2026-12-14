import OMAStatements.S_mo_131481
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/- Based on @alireza-karimi #173187 and @science-prince #269948.
   Hybrid multiplication: classical through 8×8, Strassen above.
   Use transpose symmetry twice in Schur inversion: V = Uᵀ and W·V = Qᵀ.
   The resulting uniform constant drops from 30 to 15. -/

open Matrix
open scoped Matrix

namespace OMA.S_mo_131481

private abbrev Coord : ℕ → Type
  | 0 => Unit
  | k + 1 => Coord k ⊕ Coord k

private instance coordFin (k : ℕ) : Fintype (Coord k) :=
  match k with
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := coordFin k
    inferInstanceAs (Fintype (Coord k ⊕ Coord k))

private instance coordEq (k : ℕ) : DecidableEq (Coord k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := coordEq k
    inferInstanceAs (DecidableEq (Coord k ⊕ Coord k))

private def firstIdx : (k : ℕ) → Coord k
  | 0 => ()
  | k + 1 => Sum.inl (firstIdx k)

private theorem coord_card (k : ℕ) : Fintype.card (Coord k) = 2 ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (Coord k ⊕ Coord k) = 2 ^ (k + 1)
    rw [Fintype.card_sum, ih, pow_succ]
    omega

private theorem coord_card_sq (k : ℕ) : Fintype.card (Coord k) ^ 2 = 4 ^ k := by
  rw [coord_card, ← pow_mul, mul_comm k, pow_mul]
  rfl

private abbrev Square (k : ℕ) := Matrix (Coord k) (Coord k) ℝ

private theorem Circuit.append {X Y Z : Type} {f : X → Y} {g : X × Y → Z} {c d : ℕ}
    (hf : Circuit f c) (hg : Circuit g d) :
    Circuit (fun x => g (x, f x)) (c + d) := by
  simpa only [zero_add] using Circuit.comp (pair Circuit.id hf) hg

private theorem Circuit.count_eq {X Y : Type} {f : X → Y} {c d : ℕ}
    (h : Circuit f c) (hc : c = d) : Circuit f d :=
  hc ▸ h

open Circuit

private def mulCost : ℕ → ℕ
  | 0 => 1
  | k + 1 => if k < 3 then 8 * mulCost k + 4 * 4 ^ k
             else 7 * mulCost k + 18 * 4 ^ k

private theorem mul_bound (k : ℕ) : 49 * (mulCost k + 4 ^ k) ≤ 192 * 7 ^ k := by
  have h (n : ℕ) : 49 * (mulCost (n+3) + 6 * 4 ^ (n+3)) = 192 * 7 ^ (n+3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+3 = n+3+1 by rfl, mulCost, if_neg (by omega), pow_succ 4 (n+3), pow_succ 7 (n+3)]
      omega
  match k with
  | 0 | 1 | 2 => decide
  | n+3 => have := h n; omega

private abbrev Products (k : ℕ) :=
  Square k × Square k × Square k × Square k × Square k × Square k × Square k

private noncomputable def strassen (k : ℕ) :
    Square (k + 1) × Square (k + 1) → Products k :=
  fun p =>
    let A := p.1
    let B := p.2
    ((A.toBlocks₁₁ + A.toBlocks₂₂) * (B.toBlocks₁₁ + B.toBlocks₂₂),
     (A.toBlocks₂₁ + A.toBlocks₂₂) * B.toBlocks₁₁,
     A.toBlocks₁₁ * (B.toBlocks₁₂ - B.toBlocks₂₂),
     A.toBlocks₂₂ * (B.toBlocks₂₁ - B.toBlocks₁₁),
     (A.toBlocks₁₁ + A.toBlocks₁₂) * B.toBlocks₂₂,
     (A.toBlocks₂₁ - A.toBlocks₁₁) * (B.toBlocks₁₁ + B.toBlocks₁₂),
     (A.toBlocks₁₂ - A.toBlocks₂₂) * (B.toBlocks₂₁ + B.toBlocks₂₂))

private def assemble7 (k : ℕ) (p : Products k) : Square (k + 1) :=
  fromBlocks
    (p.1 + p.2.2.2.1 - p.2.2.2.2.1 + p.2.2.2.2.2.2)
    (p.2.2.1 + p.2.2.2.2.1)
    (p.2.1 + p.2.2.2.1)
    (p.1 - p.2.1 + p.2.2.1 + p.2.2.2.2.2.1)

private theorem strassen_eq (k : ℕ) :
    (fun p : Square (k + 1) × Square (k + 1) => p.1 * p.2) =
      fun p => assemble7 k (strassen k p) := by
  funext p
  rcases p with ⟨A, B⟩
  change A * B = assemble7 k (strassen k (A, B))
  conv_lhs =>
    rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply]
  simp only [assemble7, strassen, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

set_option maxHeartbeats 800000 in
private theorem mulCircuit (k : ℕ) :
    Circuit (fun p : Square k × Square k => p.1 * p.2) (mulCost k) := by
  induction k with
  | zero => exact scalarMul
  | succ k ih =>
    let Input := Square (k + 1) × Square (k + 1)
    have mult {f g : Input → Square k} {c d : ℕ} (hf : Circuit f c) (hg : Circuit g d) :
        Circuit (fun x => f x * g x) (c + d + mulCost k) :=
      comp (pair hf hg) ih
    have ha := fst (Circuit.id (X := Input))
    have hb := snd (Circuit.id (X := Input))
    have a₁₁ := block₁₁ ha
    have a₁₂ := block₁₂ ha
    have a₂₁ := block₂₁ ha
    have a₂₂ := block₂₂ ha
    have b₁₁ := block₁₁ hb
    have b₁₂ := block₁₂ hb
    have b₂₁ := block₂₁ hb
    have b₂₂ := block₂₂ hb
    by_cases h : k < 3
    · have prod := blocks
        (add (mult a₁₁ b₁₁) (mult a₁₂ b₂₁))
        (add (mult a₁₁ b₁₂) (mult a₁₂ b₂₂))
        (add (mult a₂₁ b₁₁) (mult a₂₂ b₂₁))
        (add (mult a₂₁ b₁₂) (mult a₂₂ b₂₂))
      rw [mulCost, if_pos h]
      convert prod using 1
      · funext p
        conv_lhs =>
          rw [← fromBlocks_toBlocks p.1, ← fromBlocks_toBlocks p.2, fromBlocks_multiply]
      · simp only [coord_card_sq, zero_add, add_zero]
        ring
    rw [strassen_eq]
    have products :=
      pair (mult (add a₁₁ a₂₂) (add b₁₁ b₂₂))
        (pair (mult (add a₂₁ a₂₂) b₁₁)
        (pair (mult a₁₁ (sub b₁₂ b₂₂))
        (pair (mult a₂₂ (sub b₂₁ b₁₁))
        (pair (mult (add a₁₁ a₁₂) b₂₂)
        (pair (mult (sub a₂₁ a₁₁) (add b₁₁ b₁₂))
          (mult (sub a₁₂ a₂₂) (add b₂₁ b₂₂)))))))
    have wires := Circuit.id (X := Products k)
    have p₁ := fst wires
    have p₂ := fst (snd wires)
    have p₃ := fst (snd (snd wires))
    have p₄ := fst (snd (snd (snd wires)))
    have p₅ := fst (snd (snd (snd (snd wires))))
    have p₆ := fst (snd (snd (snd (snd (snd wires)))))
    have p₇ := snd (snd (snd (snd (snd (snd wires)))))
    have assemble := blocks (add (sub (add p₁ p₄) p₅) p₇)
      (add p₃ p₅) (add p₂ p₄)
      (add (add (sub p₁ p₂) p₃) p₆)
    refine count_eq (comp products assemble) ?_
    simp only [mulCost, if_neg h, coord_card_sq, zero_add, add_zero]
    ring


private theorem Circuit.multiply {X : Type} {k : ℕ} {f g : X → Square k} {c d : ℕ}
    (hf : Circuit f c) (hg : Circuit g d) :
    Circuit (fun x => f x * g x) (c + d + mulCost k) :=
  comp (pair hf hg) (mulCircuit k)

private noncomputable def stepInv (k : ℕ) (inv : Square k → Square k)
    (P : Square (k + 1)) : Square (k + 1) :=
  let E := inv P.toBlocks₁₁
  let U := E * P.toBlocks₁₂
  let W := inv (P.toBlocks₂₂ - P.toBlocks₂₁ * U)
  let Q := U * W
  fromBlocks (E + Q * Uᵀ) (-Q) (-Qᵀ) W

private noncomputable def fastInverse : (k : ℕ) → Square k → Square k
  | 0 => fun P => Matrix.of fun _ _ => (P () ())⁻¹
  | k + 1 => stepInv k (fastInverse k)

private def invCost : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * invCost k + 4 * mulCost k + 4 * 4 ^ k

private theorem invCost_bound (k : ℕ) : 245 * invCost k ≤ 768 * 7 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := mul_bound k
    simp only [invCost, pow_succ]
    omega

set_option maxHeartbeats 800000 in
private theorem inverseCircuit (k : ℕ) : Circuit (fastInverse k) (invCost k) := by
  induction k with
  | zero => exact scalarInv
  | succ k ih =>
    let Initial := Square (k + 1)
    let WithE := Initial × Square k
    let WithU := WithE × Square k
    let WithW := WithU × Square k
    let WithQ := WithW × Square k
    have computeE := comp (block₁₁ (Circuit.id (X := Initial))) ih
    have inputE := Circuit.id (X := WithE)
    have computeU := multiply (snd inputE) (block₁₂ (fst inputE))
    have inputU := Circuit.id (X := WithU)
    have original := fst (fst inputU)
    have schur := sub (block₂₂ original)
      (multiply (block₂₁ original) (snd inputU))
    have computeW := comp schur ih
    have inputW := Circuit.id (X := WithW)
    have computeQ := multiply (snd (fst inputW))
      (snd inputW)
    have inputQ := Circuit.id (X := WithQ)
    have e := snd (fst (fst (fst inputQ)))
    have v := transpose (snd (fst (fst inputQ)))
    have w := snd (fst inputQ)
    have q := snd inputQ
    have assemble := blocks (add e (multiply q v))
      (neg q) (neg (transpose q)) w
    refine count_eq (append computeE
      (append computeU (append computeW (append computeQ assemble)))) ?_
    simp only [invCost, coord_card_sq, zero_add, add_zero]
    ring

private theorem schur_posDef {i : Type} [Fintype i] [DecidableEq i]
    {A B D : Matrix i i ℝ} (hA : A.PosDef) (h : (fromBlocks A B Bᴴ D).PosDef) :
    (D - Bᴴ * A⁻¹ * B).PosDef := by
  let := hA.isUnit.invertible
  have hs := (PosDef.fromBlocks₁₁ B D hA).mp h.posSemidef
  refine PosDef.of_dotProduct_mulVec_pos hs.isHermitian ?_
  intro y hy
  let x := -((A⁻¹ * B) *ᵥ y)
  have hv : (x ⊕ᵥ y) ≠ 0 := by
    intro hv
    exact hy (funext fun a => congrFun hv (Sum.inr a))
  have hq := h.dotProduct_mulVec_pos hv
  rw [dotProduct_mulVec, schur_complement_eq₁₁ B D x y hA.isHermitian] at hq
  simpa [x, dotProduct_mulVec] using hq

private theorem stepInv_correct (k : ℕ) {inv : Square k → Square k}
    (ih : ∀ P, P.PosDef → inv P = P⁻¹)
    (P : Square (k + 1)) (h : P.PosDef) : stepInv k inv P = P⁻¹ := by
  let A := P.toBlocks₁₁
  let B := P.toBlocks₁₂
  let C := P.toBlocks₂₁
  let D := P.toBlocks₂₂
  have hP : fromBlocks A B C D = P := fromBlocks_toBlocks P
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  have hC : C = Bᴴ := by
    ext i j
    exact congrFun (congrFun h.isHermitian.eq (Sum.inr i)) (Sum.inl j) |>.symm
  have hS : (D - C * A⁻¹ * B).PosDef := by
    rw [hC]
    apply schur_posDef hA
    rwa [← hC, hP]
  let := hA.isUnit.invertible
  let : Invertible (D - C * ⅟A * B) := by
    rw [invOf_eq_nonsing_inv]
    exact hS.isUnit.invertible
  let : Invertible (fromBlocks A B C D) := by
    rw [hP]
    exact h.isUnit.invertible
  have hinv := invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at hinv
  rw [hP] at hinv
  change fromBlocks
    (inv A + (inv A * B * inv (D - C * (inv A * B))) * (inv A * B)ᵀ)
    (-(inv A * B * inv (D - C * (inv A * B))))
    (-(inv A * B * inv (D - C * (inv A * B)))ᵀ)
    (inv (D - C * (inv A * B))) = P⁻¹
  rw [ih A hA, ← mul_assoc C, ih _ hS, hinv]
  simp only [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul,
    hA.inv.isHermitian.eq, hS.inv.isHermitian.eq, ← hC]
  simp only [mul_assoc]

private theorem fastInverse_correct (k : ℕ) (P : Square k) (h : P.PosDef) :
    fastInverse k P = P⁻¹ := by
  induction k with
  | zero =>
    have hmul : P * fastInverse 0 P = 1 := by
      change (P * Matrix.of (fun (_ _ : Unit) => (P () ())⁻¹) : Matrix Unit Unit ℝ) = 1
      ext i j
      cases i
      cases j
      simp [mul_apply, ne_of_gt (h.diag_pos (i := ()))]
    exact (inv_eq_right_inv hmul).symm
  | succ k ih => exact stepInv_correct k ih P h

private theorem pad_gram {i t j : Type} [Fintype i] [Fintype t] [Fintype j]
    [DecidableEq t] (e : i ⊕ t ≃ j) (L M : Matrix i i ℝ) :
    (padMatrix e 1 L)ᵀ * padMatrix e 1 L + (padMatrix e 0 M)ᵀ * padMatrix e 0 M =
      padMatrix e 1 (Lᵀ * L + Mᵀ * M) := by
  simp only [padMatrix, diagonal_one, diagonal_zero,
    transpose_submatrix, submatrix_mul_equiv,
    fromBlocks_transpose, transpose_zero, transpose_one,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    add_zero, zero_add]
  change ((fromBlocks (Lᵀ * L) 0 0 (1 : Matrix t t ℝ) +
    fromBlocks (Mᵀ * M) 0 0 0).submatrix e.symm e.symm) = _
  rw [fromBlocks_add, add_zero, add_zero, add_zero]

private theorem pad_posDef {i t j : Type} [Fintype i] [Fintype t] [Fintype j]
    [DecidableEq t] (e : i ⊕ t ≃ j) {A : Matrix i i ℝ} (hA : A.PosDef) :
    (padMatrix e 1 A).PosDef := by
  simp only [padMatrix, diagonal_one]
  apply PosDef.submatrix _ e.symm.injective
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq]
    simp
  · intro x hx
    let u : i → ℝ := x ∘ Sum.inl
    let v : t → ℝ := x ∘ Sum.inr
    have hquad :
        star x ⬝ᵥ (fromBlocks A 0 0 1 *ᵥ x) =
          star u ⬝ᵥ (A *ᵥ u) + star v ⬝ᵥ ((1 : Matrix t t ℝ) *ᵥ v) := by
      simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
        u, v, Function.comp_def]
    rw [hquad]
    have h₁ := (posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 u
    have h₂ := (posSemidef_iff_dotProduct_mulVec.mp
      (PosDef.one (n := t) (R := ℝ)).posSemidef).2 v
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply hx
        funext a
        cases a with
        | inl a => exact congrFun hu a
        | inr a => exact congrFun hv a
      exact add_pos_of_nonneg_of_pos h₁ (PosDef.one.dotProduct_mulVec_pos hv)
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu) h₂

private abbrev SolverInput (i : Type) := Matrix i i ℝ × Matrix i i ℝ × (i → ℝ)

private noncomputable def paddedSolve {i t : Type} [DecidableEq t] (k : ℕ)
    (e : i ⊕ t ≃ Coord k) (p : SolverInput i) : i → ℝ :=
  let L := padMatrix e 1 p.1
  let M := padMatrix e 0 p.2.1
  let G := Lᵀ * L + Mᵀ * M
  let Y : Square k := Matrix.of fun a _ => padVector e p.2.2 a
  let X := fastInverse k G * Y
  fun a => X (e (Sum.inl a)) (firstIdx k)

private theorem paddedSolve_circuit {i t : Type} [DecidableEq t] (k : ℕ)
    (e : i ⊕ t ≃ Coord k) :
    ∃ cost ≤ 15 * 7 ^ k, Circuit (paddedSolve k e) cost := by
  let L := fun p : SolverInput i => padMatrix e 1 p.1
  let M := fun p : SolverInput i => padMatrix e 0 p.2.1
  have hL : Circuit L 0 := padMat e true (fst Circuit.id)
  have hM : Circuit M 0 := padMat e false (fst (snd Circuit.id))
  have hGram := add (multiply (transpose hL) hL)
    (multiply (transpose hM) hM)
  have hInv := comp hGram (inverseCircuit k)
  have hRhs := repeatCol (padVec e (snd (snd (Circuit.id (X := SolverInput i)))))
  have hc := unpadVec e (takeCol (firstIdx k) (multiply hInv hRhs))
  refine ⟨_, ?_, hc⟩
  simp only [coord_card_sq, zero_add, add_zero]
  have hm := mul_bound k
  have hi := invCost_bound k
  have := Nat.zero_le (4 ^ k)
  omega

private theorem paddedSolve_correct {i t : Type} [Fintype i] [Fintype t]
    [DecidableEq t] (k : ℕ) (e : i ⊕ t ≃ Coord k)
    (L M : Matrix i i ℝ) (y : i → ℝ) (h : (Lᵀ * L + Mᵀ * M).PosDef) :
    (Lᵀ * L + Mᵀ * M) *ᵥ paddedSolve k e (L, M, y) = y := by
  let G := Lᵀ * L + Mᵀ * M
  let P := padMatrix e 1 G
  have hP : P.PosDef := pad_posDef e h
  have hSolve : P *ᵥ (P⁻¹ *ᵥ padVector e y) = padVector e y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit),
      one_mulVec]
  have hx : paddedSolve k e (L, M, y) = fun a => (P⁻¹ *ᵥ padVector e y) (e (Sum.inl a)) := by
    unfold paddedSolve
    dsimp only [Prod.fst, Prod.snd]
    rw [pad_gram, fastInverse_correct k P hP]
    rfl
  rw [hx]
  funext a
  have ha := congrFun hSolve (e (Sum.inl a))
  change ((fromBlocks G 0 0 (diagonal fun _ : t => (1 : ℝ))).submatrix e.symm e.symm *ᵥ
    (P⁻¹ *ᵥ padVector e y)) (e (Sum.inl a)) = padVector e y (e (Sum.inl a)) at ha
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec] at ha
  simpa [Function.comp_def, padVector, G] using ha

end OMA.S_mo_131481

open OMA.S_mo_131481 in
theorem OMA.solution : type_of% @OMA.S_mo_131481.main := by
  refine ⟨15, fun n => ?_⟩
  let k := Nat.clog 2 n
  have hn : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  let e : Fin n ⊕ Fin (2 ^ k - n) ≃ Coord k :=
    finSumFinEquiv.trans ((finCongr (by omega)).trans
      (Fintype.equivFinOfCardEq (coord_card k)).symm)
  refine ⟨paddedSolve k e, paddedSolve_circuit k e, ?_⟩
  intro A B L M y _ _ hA hB h
  subst A B
  exact paddedSolve_correct k e L M y h
