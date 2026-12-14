import OMAStatements.S_mo_460860

/-!
# Proof of MO-460860: The double quotient of SU(N) by its diagonal maximal torus

Constructive proof (zero `Classical.choice`, zero `structure`/`class`) of the MO-460860 main theorem.
-/

namespace OMA.P_mo_460860

open OMA.S_mo_460860

section RingHelpers

variable {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R)

private theorem radd_zero (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x : R) :
    radd x rzero = x := by
  rw [hR.2.1, hR.2.2.1]

private theorem radd_neg (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x : R) :
    radd x (rneg x) = rzero := by
  rw [hR.2.1, hR.2.2.2.1]

private theorem rmul_one (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x : R) :
    rmul x rone = x := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private theorem radd_left_cancel (hR : IsConjCommRing R radd rmul rneg conj rzero rone)
    {a b c : R} (h : radd a b = radd a c) : b = c := by
  have h1 : radd (rneg a) (radd a b) = radd (rneg a) (radd a c) := congrArg (radd (rneg a)) h
  rw [← hR.1, ← hR.1, hR.2.2.2.1, hR.2.2.1, hR.2.2.1] at h1
  exact h1

private theorem rmul_zero (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x : R) :
    rmul x rzero = rzero := by
  apply radd_left_cancel radd rmul rneg conj rzero rone hR (a := rmul x rzero)
  calc
    radd (rmul x rzero) (rmul x rzero) = rmul x (radd rzero rzero) := (hR.2.2.2.2.2.2.2.1 x rzero rzero).symm
    _ = rmul x rzero := by rw [hR.2.2.1]
    _ = radd (rmul x rzero) rzero := (radd_zero radd rmul rneg conj rzero rone hR _).symm

private theorem rmul_neg (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x y : R) :
    rmul x (rneg y) = rneg (rmul x y) := by
  apply radd_left_cancel radd rmul rneg conj rzero rone hR (a := rmul x y)
  calc
    radd (rmul x y) (rmul x (rneg y)) = rmul x (radd y (rneg y)) := (hR.2.2.2.2.2.2.2.1 x y (rneg y)).symm
    _ = rmul x rzero := by rw [radd_neg radd rmul rneg conj rzero rone hR]
    _ = rzero := rmul_zero radd rmul rneg conj rzero rone hR x
    _ = radd (rmul x y) (rneg (rmul x y)) := (radd_neg radd rmul rneg conj rzero rone hR _).symm

private theorem neg_rmul (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x y : R) :
    rmul (rneg x) y = rneg (rmul x y) := by
  rw [hR.2.2.2.2.2.1, rmul_neg radd rmul rneg conj rzero rone hR, hR.2.2.2.2.2.1]

private theorem rneg_rneg (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (x : R) :
    rneg (rneg x) = x := by
  apply radd_left_cancel radd rmul rneg conj rzero rone hR (a := rneg x)
  rw [radd_neg radd rmul rneg conj rzero rone hR, hR.2.2.2.1]

private theorem rmul_four (hR : IsConjCommRing R radd rmul rneg conj rzero rone) (a b c d : R) :
    rmul (rmul a b) (rmul c d) = rmul (rmul a c) (rmul b d) := by
  have hassoc := hR.2.2.2.2.1
  have hcomm := hR.2.2.2.2.2.1
  calc
    rmul (rmul a b) (rmul c d) = rmul a (rmul b (rmul c d)) := hassoc a b (rmul c d)
    _ = rmul a (rmul (rmul b c) d) := by rw [hassoc b c d]
    _ = rmul a (rmul (rmul c b) d) := by rw [hcomm b c]
    _ = rmul a (rmul c (rmul b d)) := by rw [hassoc c b d]
    _ = rmul (rmul a c) (rmul b d) := (hassoc a c (rmul b d)).symm

private theorem finSumR_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSumR radd rzero n f = finSumR radd rzero n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change radd (finSumR radd rzero k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩) =
      radd (finSumR radd rzero k (fun i => g i.castSucc)) (g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumR_cast {m n : Nat} (hmn : m = n) (f : Fin m → R) (g : Fin n → R)
    (hfg : ∀ (i : Nat) (hi : i < m), f ⟨i, hi⟩ = g ⟨i, hmn ▸ hi⟩) :
    finSumR radd rzero m f = finSumR radd rzero n g := by
  subst hmn
  exact finSumR_congr radd rzero (fun i => hfg i.val i.isLt)

end RingHelpers

section Part1

private theorem part1_modSq_torus {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R)
    (hR : IsConjCommRing R radd rmul rneg conj rzero rone)
    {N : Nat} (U : Fin N → Fin N → R) (d₁ d₂ : Fin N → R)
    (hd₁ : IsTorusDiag rmul conj rone N d₁) (hd₂ : IsTorusDiag rmul conj rone N d₂)
    (i j : Fin N) :
    modSqMat rmul conj (torusAct rmul d₁ d₂ U) i j = modSqMat rmul conj U i j := by
  unfold modSqMat torusAct
  have hcmul := hR.2.2.2.2.2.2.2.2.2.1
  rw [hcmul, hcmul]
  have h4 := rmul_four radd rmul rneg conj rzero rone hR
  rw [h4 (rmul (d₁ i) (U i j)) (d₂ j) (rmul (conj (d₁ i)) (conj (U i j))) (conj (d₂ j))]
  rw [h4 (d₁ i) (U i j) (conj (d₁ i)) (conj (U i j))]
  rw [hd₁ i, hd₂ j, hR.2.2.2.2.2.2.1, rmul_one radd rmul rneg conj rzero rone hR]

private theorem part1_jarlskog_torus {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R)
    (hR : IsConjCommRing R radd rmul rneg conj rzero rone)
    {N : Nat} (U : Fin N → Fin N → R) (d₁ d₂ : Fin N → R)
    (hd₁ : IsTorusDiag rmul conj rone N d₁) (hd₂ : IsTorusDiag rmul conj rone N d₂)
    (i₁ i₂ j₁ j₂ : Fin N) :
    jarlskog rmul conj (torusAct rmul d₁ d₂ U) i₁ i₂ j₁ j₂ =
      jarlskog rmul conj U i₁ i₂ j₁ j₂ := by
  unfold jarlskog torusAct
  have hcmul := hR.2.2.2.2.2.2.2.2.2.1
  have h4 := rmul_four radd rmul rneg conj rzero rone hR
  have hcomm := hR.2.2.2.2.2.1
  have honeL := hR.2.2.2.2.2.2.1
  have honeR := rmul_one radd rmul rneg conj rzero rone hR
  rw [hcmul, hcmul, hcmul, hcmul]
  rw [h4 (rmul (d₁ i₁) (U i₁ j₁)) (d₂ j₁) (rmul (d₁ i₂) (U i₂ j₂)) (d₂ j₂)]
  rw [h4 (d₁ i₁) (U i₁ j₁) (d₁ i₂) (U i₂ j₂)]
  rw [h4 (rmul (conj (d₁ i₁)) (conj (U i₁ j₂))) (conj (d₂ j₂))
         (rmul (conj (d₁ i₂)) (conj (U i₂ j₁))) (conj (d₂ j₁))]
  rw [h4 (conj (d₁ i₁)) (conj (U i₁ j₂)) (conj (d₁ i₂)) (conj (U i₂ j₁))]
  rw [h4 (rmul (rmul (d₁ i₁) (d₁ i₂)) (rmul (U i₁ j₁) (U i₂ j₂))) (rmul (d₂ j₁) (d₂ j₂))
         (rmul (rmul (conj (d₁ i₁)) (conj (d₁ i₂))) (rmul (conj (U i₁ j₂)) (conj (U i₂ j₁))))
         (rmul (conj (d₂ j₂)) (conj (d₂ j₁)))]
  rw [h4 (rmul (d₁ i₁) (d₁ i₂)) (rmul (U i₁ j₁) (U i₂ j₂))
         (rmul (conj (d₁ i₁)) (conj (d₁ i₂))) (rmul (conj (U i₁ j₂)) (conj (U i₂ j₁)))]
  rw [h4 (d₁ i₁) (d₁ i₂) (conj (d₁ i₁)) (conj (d₁ i₂))]
  rw [hd₁ i₁, hd₁ i₂, honeL, honeL]
  rw [hcomm (conj (d₂ j₂)) (conj (d₂ j₁))]
  rw [h4 (d₂ j₁) (d₂ j₂) (conj (d₂ j₁)) (conj (d₂ j₂))]
  rw [hd₂ j₁, hd₂ j₂, honeL, honeR]

private theorem part1_proof {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R)
    (hR : IsConjCommRing R radd rmul rneg conj rzero rone)
    (N : Nat) (U : Fin N → Fin N → R)
    (hU : IsUnitaryMat radd rmul conj rzero rone N U) :
    (∀ d₁ d₂ : Fin N → R,
      IsTorusDiag rmul conj rone N d₁ → IsTorusDiag rmul conj rone N d₂ →
      (∀ i j, modSqMat rmul conj (torusAct rmul d₁ d₂ U) i j = modSqMat rmul conj U i j) ∧
      (∀ i₁ i₂ j₁ j₂,
        jarlskog rmul conj (torusAct rmul d₁ d₂ U) i₁ i₂ j₁ j₂ =
          jarlskog rmul conj U i₁ i₂ j₁ j₂)) ∧
    (∀ i : Fin N, finSumR radd rzero N (fun j => modSqMat rmul conj U i j) = rone) ∧
    (∀ j : Fin N, finSumR radd rzero N (fun i => modSqMat rmul conj U i j) = rone) ∧
    (∀ i j : Fin N, modSqMat rmul conj (conjMat conj U) i j = modSqMat rmul conj U i j) ∧
    (∀ i₁ i₂ j₁ j₂ : Fin N,
      jarlskog rmul conj (conjMat conj U) i₁ i₂ j₁ j₂ =
        conj (jarlskog rmul conj U i₁ i₂ j₁ j₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₂
    exact ⟨part1_modSq_torus radd rmul rneg conj rzero rone hR U d₁ d₂ hd₁ hd₂,
           part1_jarlskog_torus radd rmul rneg conj rzero rone hR U d₁ d₂ hd₁ hd₂⟩
  · intro i
    have h := hU.1 i i
    simp only [if_true] at h
    exact h
  · intro j
    have h := hU.2 j j
    simp only [if_true] at h
    rw [← h]
    apply finSumR_congr
    intro i
    exact hR.2.2.2.2.2.1 (U i j) (conj (U i j))
  · intro i j
    unfold modSqMat conjMat
    rw [hR.2.2.2.2.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.2.1]
  · intro i₁ i₂ j₁ j₂
    unfold jarlskog conjMat
    have hcmul := hR.2.2.2.2.2.2.2.2.2.1
    rw [hcmul, hcmul, hcmul]

end Part1

section Part2

private theorem finSumR_two {R : Type} (radd : R → R → R) (rzero : R)
    (hzero : ∀ x, radd rzero x = x) (f : Fin 2 → R) :
    finSumR radd rzero 2 f = radd (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  change radd (radd rzero (f ⟨0, by decide⟩)) (f ⟨1, by decide⟩) = _
  rw [hzero]

private theorem part2_unitary {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R)
    (hR : IsConjCommRing R radd rmul rneg conj rzero rone)
    (a b : R) (hab : radd (rmul a (conj a)) (rmul b (conj b)) = rone) :
    IsUnitaryMat radd rmul conj rzero rone 2 (su2Mat rneg conj a b) := by
  have hzero := hR.2.2.1
  have hcommA := hR.2.1
  have hcommM := hR.2.2.2.2.2.1
  have hcneg := hR.2.2.2.2.2.2.2.2.2.2.1
  have hcc := hR.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnegM := neg_rmul radd rmul rneg conj rzero rone hR
  have hMneg := rmul_neg radd rmul rneg conj rzero rone hR
  have hnn := rneg_rneg radd rmul rneg conj rzero rone hR
  have haddNeg := radd_neg radd rmul rneg conj rzero rone hR
  constructor
  · intro i j
    rw [finSumR_two radd rzero hzero]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [su2Mat, if_true]
      rw [hcneg, hcc, hnegM, hMneg, hnn, hcommM (conj b) b, hab]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [su2Mat]
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      rw [if_neg hne, hcc, hnegM, hcommM (conj b) a, haddNeg]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [su2Mat]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      rw [if_neg hne, hcneg, hcc, hMneg, hcommM (conj a) b, haddNeg]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [su2Mat, if_true]
      rw [hcc, hcommM (conj a) a, hcommA, hab]
  · intro i j
    rw [finSumR_two radd rzero hzero]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [su2Mat, if_true]
      rw [hcommM (conj a) a, hcommM (conj b) b, hab]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [su2Mat]
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      rw [if_neg hne, hMneg, hcommA, hcommM (conj b) (conj a), haddNeg]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [su2Mat]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      rw [if_neg hne, hcneg, hcc, hnegM, hcommM b a, hcommA, hcc, haddNeg]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [su2Mat, if_true]
      rw [hcneg, hcc, hnegM, hMneg, hnn, hcc, hcommA, hab]

private theorem part2_proof {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R)
    (hR : IsConjCommRing R radd rmul rneg conj rzero rone) :
    (∀ a b : R, radd (rmul a (conj a)) (rmul b (conj b)) = rone →
      IsUnitaryMat radd rmul conj rzero rone 2 (su2Mat rneg conj a b) ∧
      jarlskog rmul conj (su2Mat rneg conj a b) ⟨0, by decide⟩ ⟨1, by decide⟩
        ⟨0, by decide⟩ ⟨1, by decide⟩ =
        rneg (rmul (rmul a (conj a)) (rmul b (conj b)))) ∧
    (∀ a₁ b₁ a₂ b₂ z w : R,
      rmul z (conj z) = rone → rmul w (conj w) = rone →
      rmul (rmul z a₁) w = a₂ → rmul (rmul (conj z) b₁) w = b₂ →
      let d₁ : Fin 2 → R := fun i => if i.val = 0 then z else conj z
      let d₂ : Fin 2 → R := fun i => if i.val = 0 then w else conj w
      IsTorusDiag rmul conj rone 2 d₁ ∧ IsTorusDiag rmul conj rone 2 d₂ ∧
      ∀ i j : Fin 2, torusAct rmul d₁ d₂ (su2Mat rneg conj a₁ b₁) i j = su2Mat rneg conj a₂ b₂ i j) := by
  have hcmul := hR.2.2.2.2.2.2.2.2.2.1
  have hcneg := hR.2.2.2.2.2.2.2.2.2.2.1
  have hcc := hR.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcommM := hR.2.2.2.2.2.1
  have hnegM := neg_rmul radd rmul rneg conj rzero rone hR
  have hMneg := rmul_neg radd rmul rneg conj rzero rone hR
  constructor
  · intro a b hab
    refine ⟨part2_unitary radd rmul rneg conj rzero rone hR a b hab, ?_⟩
    unfold jarlskog
    simp only [su2Mat]
    rw [hcneg, hcc, hnegM, hMneg]
  · intro a₁ b₁ a₂ b₂ z w hz hw ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ => exact hz
      | ⟨1, _⟩ =>
        change rmul (conj z) (conj (conj z)) = rone
        rw [hcc, hcommM, hz]
    · intro i
      match i with
      | ⟨0, _⟩ => exact hw
      | ⟨1, _⟩ =>
        change rmul (conj w) (conj (conj w)) = rone
        rw [hcc, hcommM, hw]
    · intro i j
      unfold torusAct
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact ha
      | ⟨0, _⟩, ⟨1, _⟩ =>
        change rmul (rmul z (rneg (conj b₁))) (conj w) = rneg (conj b₂)
        rw [hMneg, hnegM, ← hb, hcmul, hcmul, hcc]
      | ⟨1, _⟩, ⟨0, _⟩ => exact hb
      | ⟨1, _⟩, ⟨1, _⟩ =>
        change rmul (rmul (conj z) (conj a₁)) (conj w) = conj a₂
        rw [← ha, hcmul, hcmul]

end Part2

section Part3

private theorem gi_isConjCommRing :
    IsConjCommRing (Int × Int) giAdd giMul (fun x => (-x.1, -x.2)) giConj (0, 0) (1, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; unfold giAdd; ext <;> dsimp <;> omega
  · intro ⟨a, b⟩ ⟨c, d⟩; unfold giAdd; ext <;> dsimp <;> omega
  · intro ⟨a, b⟩; unfold giAdd; ext <;> dsimp <;> omega
  · intro ⟨a, b⟩; unfold giAdd; ext <;> dsimp <;> omega
  · intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    unfold giMul
    ext
    · dsimp
      have h1 := Int.mul_sub a (c * e) (d * f)
      have h2 := Int.mul_add b (c * f) (d * e)
      have h3 := Int.sub_mul (a * c) (b * d) e
      have h4 := Int.add_mul (a * d) (b * c) f
      have ha1 := Int.mul_assoc a c e
      have ha2 := Int.mul_assoc a d f
      have ha3 := Int.mul_assoc b c f
      have ha4 := Int.mul_assoc b d e
      omega
    · dsimp
      have h1 := Int.mul_add a (c * f) (d * e)
      have h2 := Int.mul_sub b (c * e) (d * f)
      have h3 := Int.sub_mul (a * c) (b * d) f
      have h4 := Int.add_mul (a * d) (b * c) e
      have ha1 := Int.mul_assoc a c f
      have ha2 := Int.mul_assoc a d e
      have ha3 := Int.mul_assoc b c e
      have ha4 := Int.mul_assoc b d f
      omega
  · intro ⟨a, b⟩ ⟨c, d⟩
    unfold giMul
    ext
    · dsimp; rw [Int.mul_comm a c, Int.mul_comm b d]
    · dsimp; rw [Int.mul_comm a d, Int.mul_comm b c, Int.add_comm]
  · intro ⟨a, b⟩
    unfold giMul
    ext <;> dsimp <;> omega
  · intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    unfold giAdd giMul
    ext
    · dsimp
      have h1 := Int.mul_add a c e
      have h2 := Int.mul_add b d f
      omega
    · dsimp
      have h1 := Int.mul_add a d f
      have h2 := Int.mul_add b c e
      omega
  · intro ⟨a, b⟩ ⟨c, d⟩; unfold giAdd giConj; ext <;> dsimp <;> omega
  · intro ⟨a, b⟩ ⟨c, d⟩
    unfold giMul giConj
    ext
    · dsimp
      have h1 : (-b) * (-d) = b * d := Int.neg_mul_neg b d
      omega
    · dsimp
      have h1 : a * (-d) = -(a * d) := Int.mul_neg a d
      have h2 : (-b) * c = -(b * c) := Int.neg_mul b c
      omega
  · intro ⟨a, b⟩; rfl
  · rfl
  · rfl
  · intro ⟨a, b⟩; unfold giConj; ext; rfl; exact Int.neg_neg b

private theorem giMul_real (r s : Int) : giMul (r, 0) (s, 0) = (r * s, 0) := by
  unfold giMul
  ext
  · dsimp; rw [Int.sub_zero]
  · dsimp; rw [Int.mul_zero, Int.zero_mul, Int.add_zero]

private theorem part3_no_torus :
    ¬ ∃ (q₁ q₂ : Int) (d₁ d₂ : Fin 3 → Int × Int),
      q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      (∀ i : Fin 3, giMul (d₁ i) (giConj (d₁ i)) = (q₁ * q₁, 0)) ∧
      (∀ j : Fin 3, giMul (d₂ j) (giConj (d₂ j)) = (q₂ * q₂, 0)) ∧
      (∀ i j : Fin 3,
        torusAct giMul d₁ d₂ u9Mat i j = giMul (q₁ * q₂, 0) (conjMat giConj u9Mat i j)) := by
  rintro ⟨q₁, q₂, d₁, d₂, hq₁, hq₂, hd₁, hd₂, hact⟩
  have hR := gi_isConjCommRing
  have hcmul := hR.2.2.2.2.2.2.2.2.2.1
  have h4 := rmul_four giAdd giMul (fun x => (-x.1, -x.2)) giConj (0, 0) (1, 0) hR
  have hcomm := hR.2.2.2.2.2.1
  have hassoc := hR.2.2.2.2.1
  let i₀ : Fin 3 := ⟨0, by decide⟩
  let i₁ : Fin 3 := ⟨1, by decide⟩
  have hJ1 : jarlskog giMul giConj u9Mat i₀ i₁ i₀ i₁ = (-296, 288) := by decide
  have hJ2 : jarlskog giMul giConj (conjMat giConj u9Mat) i₀ i₁ i₀ i₁ = (-296, -288) := by decide
  let s : Int := (q₁ * q₁ * (q₁ * q₁)) * (q₂ * q₂ * (q₂ * q₂))
  have hLHS : jarlskog giMul giConj (torusAct giMul d₁ d₂ u9Mat) i₀ i₁ i₀ i₁ =
      giMul (s, 0) (-296, 288) := by
    unfold jarlskog torusAct
    rw [hcmul, hcmul, hcmul, hcmul]
    rw [h4 (giMul (d₁ i₀) (u9Mat i₀ i₀)) (d₂ i₀) (giMul (d₁ i₁) (u9Mat i₁ i₁)) (d₂ i₁)]
    rw [h4 (d₁ i₀) (u9Mat i₀ i₀) (d₁ i₁) (u9Mat i₁ i₁)]
    rw [h4 (giMul (giConj (d₁ i₀)) (giConj (u9Mat i₀ i₁))) (giConj (d₂ i₁))
           (giMul (giConj (d₁ i₁)) (giConj (u9Mat i₁ i₀))) (giConj (d₂ i₀))]
    rw [h4 (giConj (d₁ i₀)) (giConj (u9Mat i₀ i₁)) (giConj (d₁ i₁)) (giConj (u9Mat i₁ i₀))]
    rw [h4 (giMul (giMul (d₁ i₀) (d₁ i₁)) (giMul (u9Mat i₀ i₀) (u9Mat i₁ i₁))) (giMul (d₂ i₀) (d₂ i₁))
           (giMul (giMul (giConj (d₁ i₀)) (giConj (d₁ i₁))) (giMul (giConj (u9Mat i₀ i₁)) (giConj (u9Mat i₁ i₀))))
           (giMul (giConj (d₂ i₁)) (giConj (d₂ i₀)))]
    rw [h4 (giMul (d₁ i₀) (d₁ i₁)) (giMul (u9Mat i₀ i₀) (u9Mat i₁ i₁))
           (giMul (giConj (d₁ i₀)) (giConj (d₁ i₁))) (giMul (giConj (u9Mat i₀ i₁)) (giConj (u9Mat i₁ i₀)))]
    rw [h4 (d₁ i₀) (d₁ i₁) (giConj (d₁ i₀)) (giConj (d₁ i₁))]
    rw [hd₁ i₀, hd₁ i₁, giMul_real]
    rw [hcomm (giConj (d₂ i₁)) (giConj (d₂ i₀))]
    rw [h4 (d₂ i₀) (d₂ i₁) (giConj (d₂ i₀)) (giConj (d₂ i₁))]
    rw [hd₂ i₀, hd₂ i₁, giMul_real]
    change giMul (giMul (q₁ * q₁ * (q₁ * q₁), 0) (jarlskog giMul giConj u9Mat i₀ i₁ i₀ i₁))
      (q₂ * q₂ * (q₂ * q₂), 0) = _
    rw [hJ1, hcomm (q₁ * q₁ * (q₁ * q₁), 0) (-296, 288), hassoc, hcomm (-296, 288),
        hcomm (q₁ * q₁ * (q₁ * q₁), 0), giMul_real, Int.mul_comm (q₂ * q₂ * (q₂ * q₂))]
  have hRHS : jarlskog giMul giConj (torusAct giMul d₁ d₂ u9Mat) i₀ i₁ i₀ i₁ =
      giMul (s, 0) (-296, -288) := by
    have hEq : jarlskog giMul giConj (torusAct giMul d₁ d₂ u9Mat) i₀ i₁ i₀ i₁ =
        jarlskog giMul giConj (fun i j => giMul (q₁ * q₂, 0) (conjMat giConj u9Mat i j)) i₀ i₁ i₀ i₁ := by
      unfold jarlskog
      rw [hact i₀ i₀, hact i₁ i₁, hact i₀ i₁, hact i₁ i₀]
    rw [hEq]
    unfold jarlskog
    have hcq : giConj (q₁ * q₂, 0) = (q₁ * q₂, 0) := by unfold giConj; ext <;> dsimp
    rw [hcmul, hcmul, hcq]
    rw [h4 (q₁ * q₂, 0) (conjMat giConj u9Mat i₀ i₀) (q₁ * q₂, 0) (conjMat giConj u9Mat i₁ i₁)]
    rw [h4 (q₁ * q₂, 0) (giConj (conjMat giConj u9Mat i₀ i₁)) (q₁ * q₂, 0) (giConj (conjMat giConj u9Mat i₁ i₀))]
    rw [h4 (giMul (q₁ * q₂, 0) (q₁ * q₂, 0))
           (giMul (conjMat giConj u9Mat i₀ i₀) (conjMat giConj u9Mat i₁ i₁))
           (giMul (q₁ * q₂, 0) (q₁ * q₂, 0))
           (giMul (giConj (conjMat giConj u9Mat i₀ i₁)) (giConj (conjMat giConj u9Mat i₁ i₀)))]
    change giMul (giMul (giMul (q₁ * q₂, 0) (q₁ * q₂, 0)) (giMul (q₁ * q₂, 0) (q₁ * q₂, 0)))
      (jarlskog giMul giConj (conjMat giConj u9Mat) i₀ i₁ i₀ i₁) = _
    rw [hJ2, giMul_real, giMul_real]
    have hcoeff : q₁ * q₂ * (q₁ * q₂) * (q₁ * q₂ * (q₁ * q₂)) = s := by
      have hint4 : ∀ a b c d : Int, a * b * (c * d) = a * c * (b * d) := fun a b c d => by
        calc
          a * b * (c * d) = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
          _ = a * ((b * c) * d) := by rw [Int.mul_assoc b c d]
          _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
          _ = a * (c * (b * d)) := by rw [Int.mul_assoc c b d]
          _ = a * c * (b * d) := (Int.mul_assoc a c (b * d)).symm
      change q₁ * q₂ * (q₁ * q₂) * (q₁ * q₂ * (q₁ * q₂)) =
        q₁ * q₁ * (q₁ * q₁) * (q₂ * q₂ * (q₂ * q₂))
      rw [hint4 q₁ q₂ q₁ q₂, hint4 (q₁ * q₁) (q₂ * q₂) (q₁ * q₁) (q₂ * q₂)]
    rw [hcoeff]
  have hEq : giMul (s, 0) (-296, 288) = giMul (s, 0) (-296, -288) := hLHS.symm.trans hRHS
  have hIm : s * 288 + 0 * (-296) = s * (-288) + 0 * (-296) := congrArg Prod.snd hEq
  have hs0 : s = 0 := by omega
  have hq1_2 : q₁ * q₁ ≠ 0 := Int.mul_ne_zero hq₁ hq₁
  have hq2_2 : q₂ * q₂ ≠ 0 := Int.mul_ne_zero hq₂ hq₂
  have hsne : s ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hq1_2 hq1_2) (Int.mul_ne_zero hq2_2 hq2_2)
  exact hsne hs0

private theorem part3_proof :
    (∀ i j : Fin 3,
      finSumR giAdd (0, 0) 3 (fun k => giMul (u9Mat i k) (giConj (u9Mat j k))) =
        if i = j then (81, 0) else (0, 0)) ∧
    (∀ i j : Fin 3,
      finSumR giAdd (0, 0) 3 (fun k => giMul (giConj (u9Mat k i)) (u9Mat k j)) =
        if i = j then (81, 0) else (0, 0)) ∧
    giDet3 u9Mat = (729, 0) ∧
    (∀ i j : Fin 3, modSqMat giMul giConj (conjMat giConj u9Mat) i j = modSqMat giMul giConj u9Mat i j) ∧
    jarlskog giMul giConj u9Mat ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = (-296, 288) ∧
    jarlskog giMul giConj (conjMat giConj u9Mat) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = (-296, -288) ∧
    ¬ ∃ (q₁ q₂ : Int) (d₁ d₂ : Fin 3 → Int × Int),
      q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      (∀ i : Fin 3, giMul (d₁ i) (giConj (d₁ i)) = (q₁ * q₁, 0)) ∧
      (∀ j : Fin 3, giMul (d₂ j) (giConj (d₂ j)) = (q₂ * q₂, 0)) ∧
      (∀ i j : Fin 3,
        torusAct giMul d₁ d₂ u9Mat i j = giMul (q₁ * q₂, 0) (conjMat giConj u9Mat i j)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, part3_no_torus⟩

end Part3

section Part4

private theorem part4_peter_weyl {R T : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R)
    (d : Nat) (wt : Fin d → Int) (chi : Int → T → R) (tid : T)
    (hadd_assoc : ∀ x y z, radd (radd x y) z = radd x (radd y z))
    (hadd_comm : ∀ x y, radd x y = radd y x)
    (hzero_add : ∀ x, radd rzero x = x)
    (hneg_add : ∀ x, radd (rneg x) x = rzero)
    (hmul_comm : ∀ x y, rmul x y = rmul y x)
    (hone_mul : ∀ x, rmul rone x = x)
    (hmul_add : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
    (hdom : ∀ x y, rmul x y = rzero → x = rzero ∨ y = rzero)
    (htid : ∀ m : Int, chi m tid = rone)
    (hchi0 : ∀ t : T, chi 0 t = rone)
    (hsep : ∀ m : Int, m ≠ 0 → ∃ t : T, chi m t ≠ rone)
    (c : Fin d → Fin d → R) :
    (∀ (t₁ t₂ : T) (a b : Fin d),
      rmul (rmul (chi (wt a) t₁) (chi (wt b) t₂)) (c a b) = c a b) ↔
    (∀ a b : Fin d, (wt a ≠ 0 ∨ wt b ≠ 0) → c a b = rzero) := by
  have hadd_zero : ∀ x, radd x rzero = x := fun x => by rw [hadd_comm, hzero_add]
  have hadd_neg : ∀ x, radd x (rneg x) = rzero := fun x => by rw [hadd_comm, hneg_add]
  have hmul_one : ∀ x, rmul x rone = x := fun x => by rw [hmul_comm, hone_mul]
  have hcancel : ∀ a b c : R, radd a b = radd a c → b = c := fun a b c h => by
    have h1 := congrArg (radd (rneg a)) h
    rw [← hadd_assoc, ← hadd_assoc, hneg_add, hzero_add, hzero_add] at h1
    exact h1
  have hmul_zero : ∀ x, rmul x rzero = rzero := fun x => by
    apply hcancel (rmul x rzero)
    calc
      radd (rmul x rzero) (rmul x rzero) = rmul x (radd rzero rzero) := (hmul_add x rzero rzero).symm
      _ = rmul x rzero := by rw [hzero_add]
      _ = radd (rmul x rzero) rzero := (hadd_zero _).symm
  have hmul_neg_one : ∀ x, rmul x (rneg rone) = rneg x := fun x => by
    apply hcancel x
    calc
      radd x (rmul x (rneg rone)) = radd (rmul x rone) (rmul x (rneg rone)) := by rw [hmul_one]
      _ = rmul x (radd rone (rneg rone)) := (hmul_add x rone (rneg rone)).symm
      _ = rmul x rzero := by rw [hadd_neg]
      _ = rzero := hmul_zero x
      _ = radd x (rneg x) := (hadd_neg x).symm
  have hfix : ∀ u v : R, u ≠ rone → rmul u v = v → v = rzero := fun u v hu huv => by
    have hprod : rmul (radd u (rneg rone)) v = rzero := by
      calc
        rmul (radd u (rneg rone)) v = rmul v (radd u (rneg rone)) := hmul_comm _ _
        _ = radd (rmul v u) (rmul v (rneg rone)) := hmul_add v u (rneg rone)
        _ = radd (rmul u v) (rneg v) := by rw [hmul_comm v u, hmul_neg_one]
        _ = radd v (rneg v) := by rw [huv]
        _ = rzero := hadd_neg v
    rcases hdom _ _ hprod with h0 | hv
    · exfalso
      apply hu
      apply hcancel (rneg rone)
      rw [hadd_comm (rneg rone) u, h0, hneg_add]
    · exact hv
  constructor
  · intro hinv a b hne
    rcases hne with ha | hb
    · rcases hsep (wt a) ha with ⟨t₁, ht₁⟩
      have h := hinv t₁ tid a b
      rw [htid (wt b), hmul_one] at h
      exact hfix _ _ ht₁ h
    · rcases hsep (wt b) hb with ⟨t₂, ht₂⟩
      have h := hinv tid t₂ a b
      rw [htid (wt a), hone_mul] at h
      exact hfix _ _ ht₂ h
  · intro hzero_c t₁ t₂ a b
    by_cases ha : wt a = 0
    · by_cases hb : wt b = 0
      · rw [ha, hb, hchi0 t₁, hchi0 t₂, hone_mul, hone_mul]
      · rw [hzero_c a b (Or.inr hb), hmul_zero]
    · rw [hzero_c a b (Or.inl ha), hmul_zero]

private theorem finSumR_nat_sub_int (n : Nat) (lam : Fin n → Nat) (k : Nat) :
    finSumR (· + ·) (0 : Int) n (fun i => (lam i : Int) - (k : Int)) =
      ((finSumR (· + ·) (0 : Nat) n lam : Nat) : Int) - (n : Int) * (k : Int) := by
  induction n with
  | zero =>
    change (0 : Int) = (0 : Int) - 0 * (k : Int)
    omega
  | succ m ih =>
    change finSumR (· + ·) (0 : Int) m (fun i => (lam i.castSucc : Int) - (k : Int)) +
        ((lam ⟨m, Nat.lt_succ_self m⟩ : Int) - (k : Int)) =
      ((finSumR (· + ·) (0 : Nat) m (fun i => lam i.castSucc) + lam ⟨m, Nat.lt_succ_self m⟩ : Nat) : Int) -
        ((m + 1 : Nat) : Int) * (k : Int)
    rw [ih (fun i => lam i.castSucc)]
    have hmul : ((m + 1 : Nat) : Int) * (k : Int) = (m : Int) * (k : Int) + (k : Int) := by
      have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    omega

private theorem finSumR_telescope {N : Nat} (c : Fin N → Int) :
    ∀ (m : Nat) (hm : m < N),
      finSumR (· + ·) (0 : Int) (m + 1)
        (fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ -
          (if _ : 0 < i.val then c ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le i.isLt hm)⟩ else 0)) =
      c ⟨m, hm⟩
  | 0, hm => by
    change (0 : Int) + (c ⟨0, hm⟩ - 0) = c ⟨0, hm⟩
    omega
  | m + 1, hm => by
    have hm' : m < N := Nat.lt_of_succ_lt hm
    have ih := finSumR_telescope c m hm'
    change finSumR (· + ·) (0 : Int) (m + 1)
        (fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm'⟩ -
          (if _ : 0 < i.val then c ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le i.isLt hm')⟩ else 0)) +
      (c ⟨m + 1, hm⟩ - (if _ : 0 < m + 1 then c ⟨(m + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm⟩ else 0)) =
      c ⟨m + 1, hm⟩
    have hpos : 0 < m + 1 := Nat.zero_lt_succ m
    simp only [hpos, dite_true]
    have hsub : (⟨(m + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm⟩ : Fin N) = ⟨m, hm'⟩ := by
      apply Fin.ext
      rfl
    rw [ih, hsub]
    omega

private theorem part4_root_lattice (N : Nat) (hN : 0 < N) (lam : Fin N → Nat) (k : Nat) :
    finSumR (· + ·) 0 N lam = N * k ↔
    ∃ c : Fin N → Int,
      c ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0 ∧
      ∀ i : Fin N,
        (lam i : Int) - (k : Int) =
          c i - (if _ : 0 < i.val then c ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) := by
  constructor
  · intro hsum
    let c : Fin N → Int := fun i =>
      finSumR (· + ·) (0 : Int) (i.val + 1) (fun j => (lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩ : Int) - (k : Int))
    refine ⟨c, ?_, ?_⟩
    · have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
      have hcast := finSumR_nat_sub_int N lam k
      have hclast : c ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ =
          finSumR (· + ·) (0 : Int) N (fun j => (lam j : Int) - (k : Int)) :=
        finSumR_cast (· + ·) (0 : Int) hN1 _ _ (fun _ _ => rfl)
      rw [hclast, hcast, hsum]
      have hNk : ((N * k : Nat) : Int) = (N : Int) * (k : Int) := Int.natCast_mul N k
      omega
    · intro i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        change (lam ⟨0, hiv⟩ : Int) - (k : Int) = (0 + ((lam ⟨0, hiv⟩ : Int) - (k : Int))) - 0
        omega
      | succ m =>
        have hpos : 0 < m + 1 := Nat.zero_lt_succ m
        simp only [hpos, dite_true]
        have hprev : (⟨(m + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiv⟩ : Fin N) =
            ⟨m, Nat.lt_of_succ_lt hiv⟩ := Fin.ext rfl
        rw [hprev]
        change (lam ⟨m + 1, hiv⟩ : Int) - (k : Int) =
          (c ⟨m, Nat.lt_of_succ_lt hiv⟩ + ((lam ⟨m + 1, hiv⟩ : Int) - (k : Int))) - c ⟨m, Nat.lt_of_succ_lt hiv⟩
        omega
  · rintro ⟨c, hclast, hdiff⟩
    have htel := finSumR_telescope c (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)
    have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    have hsum_int : finSumR (· + ·) (0 : Int) N (fun i => (lam i : Int) - (k : Int)) = 0 := by
      have h1 : finSumR (· + ·) (0 : Int) ((N - 1) + 1)
          (fun i => (lam ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_lt hN Nat.zero_lt_one)⟩ : Int) - (k : Int)) =
          c ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
        rw [← htel]
        apply finSumR_congr
        intro i
        exact hdiff ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_lt hN Nat.zero_lt_one)⟩
      have h2 : finSumR (· + ·) (0 : Int) N (fun i => (lam i : Int) - (k : Int)) =
          finSumR (· + ·) (0 : Int) ((N - 1) + 1)
            (fun i => (lam ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_lt hN Nat.zero_lt_one)⟩ : Int) - (k : Int)) :=
        finSumR_cast (· + ·) (0 : Int) hN1.symm _ _ (fun _ _ => rfl)
      rw [h2, h1, hclast]
    rw [finSumR_nat_sub_int N lam k] at hsum_int
    have hNk : ((N * k : Nat) : Int) = (N : Int) * (k : Int) := Int.natCast_mul N k
    omega

private theorem part4_su2_mult (n : Nat) :
    (∃ j : Nat, j ≤ n ∧ 2 * j = n) ↔ su2ZeroWeightMult n = 1 := by
  unfold su2ZeroWeightMult
  constructor
  · rintro ⟨j, _, hj⟩
    have hmod : n % 2 = 0 := by omega
    rw [if_pos hmod]
  · intro h
    split at h
    · rename_i hmod
      exact ⟨n / 2, by omega, by omega⟩
    · contradiction

private theorem part4_ssyt21 (a b c : Fin 3) :
    IsSSYT21 a b c ↔
      (a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩ ∧ c = ⟨2, by decide⟩) ∨
      (a = ⟨0, by decide⟩ ∧ b = ⟨2, by decide⟩ ∧ c = ⟨1, by decide⟩) := by
  unfold IsSSYT21
  revert a b c
  decide

end Part4

end OMA.P_mo_460860

theorem OMA.solution : type_of% @OMA.S_mo_460860.main :=
  ⟨fun radd rmul rneg conj rzero rone hR N U hU =>
      OMA.P_mo_460860.part1_proof radd rmul rneg conj rzero rone hR N U hU,
   fun radd rmul rneg conj rzero rone hR =>
      OMA.P_mo_460860.part2_proof radd rmul rneg conj rzero rone hR,
   OMA.P_mo_460860.part3_proof,
   ⟨fun radd rmul rneg rzero rone d wt chi tid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 c =>
      OMA.P_mo_460860.part4_peter_weyl radd rmul rneg rzero rone d wt chi tid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 c,
    OMA.P_mo_460860.part4_su2_mult,
    OMA.P_mo_460860.part4_root_lattice,
    OMA.P_mo_460860.part4_ssyt21⟩⟩
