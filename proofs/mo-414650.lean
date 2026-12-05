import OMAStatements.S_mo_414650
import Mathlib

open OMA.S_mo_414650

def OMA.sg (x : ℚ) : ℚ := if x = -1 then -1 else 1

def OMA.enc (x : ℚ) : Fin 3 := if x = 0 then 0 else if x = 1 then 1 else 2

def OMA.code (n : ℕ) (A : OrthogonalTernary (n + 1)) :
    (Fin (n + 1) → Bool) × (Fin n → Fin (n + 1) → Fin 3) :=
  (fun j => decide (A.val 0 j = 0), fun i j => OMA.enc (A.val i.succ j * OMA.sg (A.val 0 j)))

lemma OMA.enc_inj (x y : ℚ) (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (h : OMA.enc x = OMA.enc y) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; norm_num [OMA.enc] <;> decide)

lemma OMA.tern_sg (x y : ℚ) (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    x * OMA.sg y = -1 ∨ x * OMA.sg y = 0 ∨ x * OMA.sg y = 1 := by
  unfold OMA.sg
  rcases hx with rfl | rfl | rfl <;> split_ifs <;> norm_num

lemma OMA.sg_sq (y : ℚ) : OMA.sg y * OMA.sg y = 1 := by
  unfold OMA.sg
  split_ifs <;> norm_num

lemma OMA.sg_pm (y : ℚ) : OMA.sg y = 1 ∨ OMA.sg y = -1 := by
  unfold OMA.sg
  split_ifs <;> norm_num

lemma OMA.code_rel (n : ℕ) (A B : OrthogonalTernary (n + 1)) (h : OMA.code n A = OMA.code n B) :
    SignedPermutation A B := by
  have hA := A.property.1
  have hB := B.property.1
  have h1 : ∀ j, (A.val 0 j = 0 ↔ B.val 0 j = 0) := by
    intro j
    have := congrFun (congrArg Prod.fst h) j
    simpa [OMA.code] using this
  have h2 : ∀ (i : Fin n) j,
      A.val i.succ j * OMA.sg (A.val 0 j) = B.val i.succ j * OMA.sg (B.val 0 j) := by
    intro i j
    have := congrFun (congrFun (congrArg Prod.snd h) i) j
    exact OMA.enc_inj _ _ (OMA.tern_sg _ _ (hA _ _)) (OMA.tern_sg _ _ (hB _ _)) this
  refine ⟨1, 1, fun _ => 1, fun j => OMA.sg (A.val 0 j) * OMA.sg (B.val 0 j),
    fun _ => Or.inl rfl, ?_, ?_⟩
  · intro j
    rcases OMA.sg_pm (A.val 0 j) with a | a <;> rcases OMA.sg_pm (B.val 0 j) with b | b <;>
      simp [a, b]
  · intro i j
    simp only [Equiv.Perm.coe_one, id_eq, one_mul]
    refine Fin.cases ?_ (fun i => ?_) i
    · have := h1 j
      rcases hA 0 j with b | b | b <;> rcases hB 0 j with d | d | d <;>
        first | (norm_num [b, d] at this; done) | norm_num [b, d, OMA.sg]
    · rw [← mul_assoc, h2, mul_assoc, OMA.sg_sq, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  have hinj : Function.Injective
      (fun c : Quot (@SignedPermutation (n + 1)) => OMA.code n c.out) := by
    intro c d h
    have := Quot.sound (OMA.code_rel n _ _ h)
    rwa [Quot.out_eq, Quot.out_eq] at this
  have h := Nat.card_le_card_of_injective _ hinj
  have hc : Nat.card ((Fin (n + 1) → Bool) × (Fin n → Fin (n + 1) → Fin 3)) =
      2 ^ (n + 1) * 3 ^ (n * (n + 1)) := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, mul_comm (n + 1) n]
  rw [hc] at h
  exact h
