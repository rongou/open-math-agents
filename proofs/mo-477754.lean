import OMAStatements.S_mo_477754

/-!
Disproof of `mo-477754`: Does the Kendall Gram matrix determine a finite group?

We construct two non-isomorphic groups of order 6 on `Fin 6`:
- `G6`: the cyclic group `Z_6` transferred along the permutation `![5, 2, 4, 0, 3, 1]`
  (identity `5`, abelian).
- `H6`: the symmetric group `S_3` on `Fin 6` (identity `0`, non-abelian).

Both groups have the exact same Kendall Gram matrix (with `p = Equiv.refl (Fin 6)`),
verified by direct finite computation of the integer signed-comparison inner products,
yet `G6` and `H6` are not isomorphic because `G6` is commutative and `H6` is not.
-/

def permFun : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩

def invPermFun : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨0, by decide⟩

def gMul (a b : Fin 6) : Fin 6 :=
  permFun ⟨((invPermFun a).val + (invPermFun b).val) % 6, Nat.mod_lt _ (by decide)⟩

def gInv (a : Fin 6) : Fin 6 :=
  permFun ⟨(6 - (invPermFun a).val) % 6, Nat.mod_lt _ (by decide)⟩

def G6 : Group (Fin 6) where
  mul := gMul
  mul_assoc := by decide
  one := ⟨5, by decide⟩
  one_mul := by decide
  mul_one := by decide
  inv := gInv
  div := fun a b => gMul a (gInv b)
  div_eq_mul_inv := fun _ _ => rfl
  npow := @npowRec (Fin 6) ⟨⟨5, by decide⟩⟩ ⟨gMul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  zpow := @zpowRec (Fin 6) ⟨⟨5, by decide⟩⟩ ⟨gMul⟩ ⟨gInv⟩
    (@npowRec (Fin 6) ⟨⟨5, by decide⟩⟩ ⟨gMul⟩)
  zpow_zero' := fun _ => rfl
  zpow_succ' := fun _ _ => rfl
  zpow_neg' := fun _ _ => rfl
  inv_mul_cancel := by decide

def hMul (x y : Fin 6) : Fin 6 :=
  let a := x.val % 3
  let b := x.val / 3
  let c := y.val % 3
  let d := y.val / 3
  let r := if b = 0 then (a + c) % 3 else (a + 3 - c) % 3
  let s := (b + d) % 2
  ⟨r + 3 * s, by
    have hr : r < 3 := by
      dsimp only [r]
      split_ifs <;> exact Nat.mod_lt _ (by decide)
    have hs : s < 2 := Nat.mod_lt _ (by decide)
    omega⟩

def hInv (x : Fin 6) : Fin 6 :=
  let a := x.val % 3
  let b := x.val / 3
  if b = 0 then ⟨(3 - a) % 3, by have := Nat.mod_lt (3 - a) (by decide : 0 < 3); omega⟩ else x

def H6 : Group (Fin 6) where
  mul := hMul
  mul_assoc := by decide
  one := ⟨0, by decide⟩
  one_mul := by decide
  mul_one := by decide
  inv := hInv
  div := fun a b => hMul a (hInv b)
  div_eq_mul_inv := fun _ _ => rfl
  npow := @npowRec (Fin 6) ⟨⟨0, by decide⟩⟩ ⟨hMul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  zpow := @zpowRec (Fin 6) ⟨⟨0, by decide⟩⟩ ⟨hMul⟩ ⟨hInv⟩
    (@npowRec (Fin 6) ⟨⟨0, by decide⟩⟩ ⟨hMul⟩)
  zpow_zero' := fun _ => rfl
  zpow_succ' := fun _ _ => rfl
  zpow_neg' := fun _ _ => rfl
  inv_mul_cancel := by decide

def intGram (G : Group (Fin 6)) (a b : Fin 6) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    OMA.S_mo_477754.comparison G a i j * OMA.S_mo_477754.comparison G b i j

lemma intGram_eq : ∀ a b : Fin 6, intGram G6 a b = intGram H6 a b := by
  decide

lemma gram_eq_intGram (G : Group (Fin 6)) (a b : Fin 6) :
    OMA.S_mo_477754.gram G a b =
      (intGram G a b : ℝ) * (1 / (Real.sqrt ((6 : ℝ) * (6 - 1)) * Real.sqrt ((6 : ℝ) * (6 - 1)))) := by
  unfold OMA.S_mo_477754.gram OMA.S_mo_477754.feature intGram
  simp only [Nat.cast_ofNat, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm, mul_one_div]

lemma gram_eq (a b : Fin 6) :
    OMA.S_mo_477754.gram G6 a b = OMA.S_mo_477754.gram H6 a b := by
  rw [gram_eq_intGram G6, gram_eq_intGram H6, intGram_eq a b]

lemma gMul_comm : ∀ a b : Fin 6, G6.mul a b = G6.mul b a := by
  decide

lemma not_iso : ¬ OMA.S_mo_477754.Isomorphic G6 H6 := by
  rintro ⟨e, he⟩
  have hcomm : ∀ x y : Fin 6, H6.mul x y = H6.mul y x := by
    intro x y
    have h1 := he (e.symm x) (e.symm y)
    have h2 := he (e.symm y) (e.symm x)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, gMul_comm]
  have hbad : H6.mul ⟨1, by decide⟩ ⟨3, by decide⟩ = H6.mul ⟨3, by decide⟩ ⟨1, by decide⟩ :=
    hcomm ⟨1, by decide⟩ ⟨3, by decide⟩
  revert hbad
  decide


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477754.main) := by
  intro h
  have hiso := h 6 G6 H6 (by decide)
    ⟨Equiv.refl (Fin 6), fun a b => gram_eq a b⟩
  exact not_iso hiso
