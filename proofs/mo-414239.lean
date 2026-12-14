import OMAStatements.S_mo_414239
import Mathlib

-- Problem: mo-414239
-- Upstream: https://mathoverflow.net/questions/414239
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_414239

open OMA.S_mo_414239

theorem mul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul]
  congr 1 <;> ring

theorem mul_id (A : Mat2) : matMul A matId = A := by
  cases A
  simp [matMul, matId]

theorem id_mul (A : Mat2) : matMul matId A = A := by
  cases A
  simp [matMul, matId]

def inverse (A : Mat2) : Mat2 := ⟨A.d, -A.b, -A.c, A.a⟩

theorem inverse_mul (A : Mat2) (h : IsSL2 A) :
    matMul (inverse A) A = matId := by
  cases A
  simp only [IsSL2, matDet] at h
  simp only [inverse, matMul, matId]
  congr 1 <;> first | (linear_combination h) | ring

theorem mul_inverse (A : Mat2) (h : IsSL2 A) :
    matMul A (inverse A) = matId := by
  cases A
  simp only [IsSL2, matDet] at h
  simp only [inverse, matMul, matId]
  congr 1 <;> first | (linear_combination h) | ring

theorem trace_comm (A B : Mat2) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  ring

theorem trace_eq (P A B : Mat2) (hP : IsSL2 P) (h : matMul P A = matMul B P) :
    matTrace A = matTrace B := by
  calc
    matTrace A = matTrace (matMul (matMul (inverse P) P) A) := by
      rw [inverse_mul P hP, id_mul]
    _ = matTrace (matMul (inverse P) (matMul P A)) := by rw [mul_assoc]
    _ = matTrace (matMul (inverse P) (matMul B P)) := by rw [h]
    _ = matTrace (matMul (matMul B P) (inverse P)) := trace_comm _ _
    _ = matTrace B := by rw [mul_assoc, mul_inverse P hP, mul_id]

theorem part1 : Part1 := by
  refine ⟨?_, trace_eq, ?_⟩
  · intro F
    cases F with
    | iso f => cases f <;> unfold IsSL2 <;> decide
    | In n => simp [IsSL2, matDet, kodairaMonodromy]
    | InStar n => simp [IsSL2, matDet, kodairaMonodromy]
  · intro f
    dsimp
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases f <;> decide
    · intro k hk hk'
      cases f <;> simp only [isoOrder] at hk' <;> interval_cases k <;> decide
    · cases f <;> decide
    · rintro ⟨P, hP, h⟩
      have he := trace_eq P _ _ hP h
      cases f <;> contradiction

theorem part2 : Part2 := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · cases f <;> decide
  · cases f <;> decide
  · intro g h
    cases f <;> cases g <;> first | rfl | exact False.elim (by revert h; decide)

theorem eval_append (u v : SL2Word) :
    evalWord (u ++ v) = matMul (evalWord u) (evalWord v) := by
  induction u with
  | nil => simp [evalWord, id_mul]
  | cons g u ih =>
    simp only [List.cons_append, evalWord, ih, mul_assoc]

theorem abel_append (u v : SL2Word) :
    abelWord (u ++ v) = abelWord u + abelWord v := by
  induction u with
  | nil => simp [abelWord]
  | cons g u ih => simp [abelWord, ih, add_assoc]

theorem rel_eval (u v : SL2Word) (h : SL2Rel u v) :
    evalWord u = evalWord v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [eval_append, eval_append, ih1, ih2]
  | cancel_S => decide
  | cancel_SInv => decide
  | cancel_T => decide
  | cancel_TInv => decide
  | rel_S4 => decide
  | rel_S2_ST3 => decide

theorem rel_abel (u v : SL2Word) (h : SL2Rel u v) :
    abelWord u % 12 = abelWord v % 12 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 =>
    rw [abel_append, abel_append]
    omega
  | cancel_S => decide
  | cancel_SInv => decide
  | cancel_T => decide
  | cancel_TInv => decide
  | rel_S4 => decide
  | rel_S2_ST3 => decide

theorem abel_inv (u : SL2Word) :
    (abelWord u + abelWord (invWord u)) % 12 = 0 := by
  induction u with
  | nil => decide
  | cons g u ih =>
    simp only [invWord, abel_append, abelWord]
    cases g <;> simp only [invGen, abelGen, add_zero] <;> omega

theorem abel_conj (u w : SL2Word) :
    abelWord (u ++ w ++ invWord u) % 12 = abelWord w % 12 := by
  rw [abel_append, abel_append]
  have h := abel_inv u
  omega

theorem eval_replicate (n : Nat) :
    evalWord (List.replicate n SL2Gen.T) = ⟨1, (n : Int), 0, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, evalWord, ih]
    simp [evalGen, matT, matMul, add_comm]

theorem abel_replicate (n : Nat) :
    abelWord (List.replicate n SL2Gen.T) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, abelWord, ih]
    simp [abelGen, add_comm]

theorem word_correct (F : KodairaFiber) :
    evalWord (kodairaWord F) = kodairaMonodromy F ∧
      (kodairaEuler F : Int) % 12 = abelWord (kodairaWord F) % 12 := by
  cases F with
  | iso f =>
    cases f <;> constructor <;> decide
  | In n =>
    simp only [kodairaWord, kodairaEuler, kodairaMonodromy, eval_replicate,
      abel_replicate, and_self]
  | InStar n =>
    constructor
    · rw [kodairaWord, eval_append, eval_replicate]
      simp [evalWord, evalGen, matS, matMul, matId, kodairaMonodromy]
    · rw [kodairaWord, abel_append, abel_replicate]
      simp only [kodairaEuler, Nat.cast_add, Nat.cast_ofNat, abelWord, abelGen]
      omega

theorem list_abel (fs : List KodairaFiber) :
    (listNatSum (fs.map kodairaEuler) : Int) % 12 =
        abelWord (fs.flatMap kodairaWord) % 12 := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    simp only [List.map_cons, listNatSum, Nat.cast_add, List.flatMap_cons, abel_append]
    have h := (word_correct f).2
    omega

theorem part3 : Part3 := by
  refine ⟨rel_eval, rel_abel, abel_conj, word_correct, ?_⟩
  intro fs h
  have h₁ := rel_abel _ _ h
  have h₂ := list_abel fs
  change abelWord (fs.flatMap kodairaWord) % 12 = 0 at h₁
  omega

theorem part4 : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro f
    cases f <;> decide

end OMA.Aux_mo_414239

theorem OMA.solution : type_of% @OMA.S_mo_414239.main := by
  exact ⟨OMA.Aux_mo_414239.part1, OMA.Aux_mo_414239.part2,
    OMA.Aux_mo_414239.part3, OMA.Aux_mo_414239.part4⟩
