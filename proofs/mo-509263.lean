import OMAStatements.S_mo_509263
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_509263

namespace OMA.P_mo_509263

lemma length_succ (m : Nat) :
    (upperPairsAux (m + 1)).length = (upperPairsAux m).length + m := by
  simp [upperPairsAux]

lemma double_length_succ (m : Nat) :
    2 * (upperPairsAux (m + 1)).length = m * (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [length_succ, Nat.mul_add, ih]
    ring

lemma pair_bounds (m : Nat) (p : Nat × Nat) (h : p ∈ upperPairsAux m) :
    p.1 < p.2 ∧ p.2 < m := by
  induction m with
  | zero => simp [upperPairsAux] at h
  | succ m ih =>
    simp only [upperPairsAux, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨a, ha, rfl⟩
    · exact ⟨(ih h).1, Nat.lt.step (ih h).2⟩
    · exact ⟨ha, Nat.lt_succ_self m⟩

lemma length_eq_skew (m : Nat) : (upperPairsAux m).length = skewDim m := by
  cases m with
  | zero => decide
  | succ m =>
    have h := double_length_succ m
    rw [Nat.mul_comm m (m + 1)] at h
    unfold skewDim
    rw [Nat.succ_sub_one]
    omega

def asRing (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

lemma killing_double (R : CommRingData) (Idx : Type) (K : KillingJetData R Idx)
    (i j k : Idx) : R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) := by
  letI := asRing R
  have r (a b c : Idx) : K.T a b c + -K.T b a c = K.C a b c := K.ricci_comm a b c
  have s (a b c : Idx) : K.T a b c + K.T a c b = 0 := K.killing_skew a b c
  have b : K.C i j k + K.C j k i + K.C k i j = 0 := K.bianchi1 i j k
  have c : K.C j k i + K.C k j i = 0 := K.curv_skew j k i
  change K.T i j k + K.T i j k = K.C k j i + K.C k j i
  linear_combination r i j k - r j k i + r k i j + s i j k + s j k i - s k i j + b - 2 * c

lemma sum_zero {n : Nat} (m : Nat) (hm : m ≤ n) :
    intSumAux (fun _ : Fin n => 0) m hm = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [intSumAux, ih]

lemma sum_delta {n : Nat} (f : Fin n → Int) (j : Fin n) (m : Nat) (hm : m ≤ n) :
    intSumAux (fun a => f a * (if a = j then 1 else 0)) m hm =
      if j.val < m then f j else 0 := by
  induction m with
  | zero => simp [intSumAux]
  | succ m ih =>
    rw [intSumAux, ih]
    by_cases h : j.val = m
    · have e : (⟨m, hm⟩ : Fin n) = j := Fin.ext h.symm
      simp [e, h]
    · have e : (⟨m, hm⟩ : Fin n) ≠ j := fun eq => h (congrArg Fin.val eq).symm
      have t : j.val < m + 1 ↔ j.val < m := by omega
      simp [e, t]

lemma periodic_iff {m : Nat} (K : AffineKilling m) :
    IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0 := by
  constructor
  · intro h i j
    have e := h (fun _ => 0) (fun a => if a = j then 1 else 0) i
    simp only [evalAffineKilling, zero_add, mul_zero] at e
    rw [sum_delta, if_pos j.isLt, sum_zero, add_zero] at e
    omega
  · intro h x v i
    simp only [evalAffineKilling, h, zero_mul, sum_zero]

end OMA.P_mo_509263

open OMA.P_mo_509263

theorem OMA.solution : type_of% @OMA.S_mo_509263.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have h := double_length_succ m
    have hm : (upperPairsAux (m + 1)).length = maxSymDim m := by
      unfold maxSymDim
      omega
    refine ⟨length_eq_skew m, pair_bounds m, ?_, hm ▸ h, ?_⟩
    · rw [← length_eq_skew, ← hm, length_succ, Nat.add_comm]
    · intro hm2
      rw [← hm, length_succ]
      cases m with
      | zero => omega
      | succ m =>
        rw [length_succ]
        omega
  · intro R Idx K i j k
    exact ⟨killing_double R Idx K i j k, fun h => h _ _ (killing_double R Idx K i j k)⟩
  · intro R Idx g hg k0 i j k l
    letI := asRing R
    let r (a b c d : Idx) : R.Carrier :=
      k0 * (g a c * g b d + -(g a d * g b c))
    change r i j k l + r j i k l = 0 ∧ r i j k l + r i j l k = 0 ∧
      r i j k l = r k l i j ∧ r i j k l + r i k l j + r i l j k = 0 ∧
      r i j i j = k0 * (g i i * g j j + -(g i j * g i j))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [r]; ring
    · dsimp [r]; ring
    · dsimp [r]; rw [hg k i, hg l j, hg k j, hg l i]; ring
    · dsimp [r]; rw [hg k j, hg l k, hg l j]; ring
    · dsimp [r]; rw [hg j i]
  · intro m
    refine ⟨periodic_iff, ?_⟩
    intro hm
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    have ab : a ≠ b := by
      intro e
      have := congrArg Fin.val e
      contradiction
    let rot (i j : Fin m) : Int :=
      (if i = a ∧ j = b then 1 else 0) - (if j = a ∧ i = b then 1 else 0)
    let K : AffineKilling m := ⟨fun _ => 0, rot, fun i j => by dsimp [rot]; omega⟩
    refine ⟨K, fun h => ?_⟩
    have e : rot a b = 0 := (periodic_iff K).mp h a b
    simp [rot, ab, Ne.symm ab] at e
