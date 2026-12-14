import OMAStatements.S_mo_430689
import Mathlib

open OMA.S_mo_430689
open Finset

namespace OMA.P_mo_430689

lemma fs (n : Nat) (f : Fin n → Nat) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma radBound {a b : Nat} (ha : a ≠ 0)
    (h : ∀ p, IsPrimeNat p → p ∣ a → p ∣ b) : a ∣ b ^ a := by
  by_cases hb : b = 0
  · simp [hb, zero_pow ha]
  apply (Nat.dvd_pow_self_iff ha hb).2
  intro p hp
  obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact hpp.mem_primeFactors (h p (Nat.prime_def.mp hpp) hd) hb

lemma wfRad (R : IntFusionRing) : IsWeaklyFrobenius R ↔ SatisfiesPrimeRadical R := by
  constructor
  · intro h i p hp hd
    obtain ⟨n, _, hn⟩ := h i
    exact (Nat.prime_def.mpr hp).dvd_of_dvd_pow (hd.trans hn)
  · intro h i
    exact ⟨R.fpdim i, R.fpdim_pos i, radBound (by have := R.fpdim_pos i; omega) (h i)⟩

lemma wfBound (R : IntFusionRing) : IsWeaklyFrobenius R ↔ SatisfiesBoundedWeakFrob R := by
  constructor
  · intro h i
    exact radBound (by have := R.fpdim_pos i; omega) ((wfRad R).1 h i)
  · intro h i
    exact ⟨R.fpdim i, R.fpdim_pos i, h i⟩

abbrev e (a b : Nat) : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
abbrev L {a b : Nat} (x : Fin (a*b)) := ((e a b).symm x).1
abbrev T {a b : Nat} (x : Fin (a*b)) := ((e a b).symm x).2

@[simp] lemma le {a b : Nat} (i : Fin a) (j : Fin b) : L (e a b (i,j)) = i := by
  unfold L
  rw [Equiv.symm_apply_apply]

@[simp] lemma te {a b : Nat} (i : Fin a) (j : Fin b) : T (e a b (i,j)) = j := by
  unfold T
  rw [Equiv.symm_apply_apply]

lemma ep {a b : Nat} (i : Fin a) (j : Fin b) : e a b (i,j) = prodIdx i j := by
  apply Fin.ext
  simp [e, finProdFinEquiv, prodIdx, Nat.mul_comm, Nat.add_comm]

lemma sumTensor {a b : Nat} (f : Fin a → Nat) (g : Fin b → Nat) :
    finSum (a*b) (fun x => f (L x) * g (T x)) = finSum a f * finSum b g := by
  simp only [fs]
  rw [← (e a b).sum_comp (fun x => f (L x) * g (T x))]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp [Finset.mul_sum]

lemma sumTensor4 {a b : Nat} (f h : Fin a → Nat) (g k : Fin b → Nat) :
    finSum (a*b) (fun x => (f (L x) * g (T x)) * (h (L x) * k (T x))) =
      finSum a (fun i => f i * h i) * finSum b (fun j => g j * k j) := by
  rw [← sumTensor]
  congr 1
  funext x
  ac_rfl

lemma indicator {a b : Nat} (x y : Fin (a*b)) :
    (if L x = L y then (1:Nat) else 0) * (if T x = T y then 1 else 0) =
      (if x = y then 1 else 0) := by
  by_cases h : L x = L y <;> by_cases k : T x = T y
  · have xy : x = y := (e a b).symm.injective (Prod.ext h k)
    simp [h,k,xy]
  all_goals
    have xy : x ≠ y := by intro eq; subst y; contradiction
    simp [h,k,xy]

set_option maxHeartbeats 1000000 in
def tensor (A B : IntFusionRing) : IntFusionRing where
  rank := A.rank * B.rank
  rank_pos := Nat.mul_pos A.rank_pos B.rank_pos
  unitIdx := e A.rank B.rank (A.unitIdx,B.unitIdx)
  dual x := e A.rank B.rank (A.dual (L x),B.dual (T x))
  dual_unit := by simp [A.dual_unit,B.dual_unit]
  dual_invol x := by
    simp only [le,te,A.dual_invol,B.dual_invol]
    exact (e A.rank B.rank).apply_symm_apply x
  N x y z := A.N (L x) (L y) (L z) * B.N (T x) (T y) (T z)
  left_unit x y := by simpa [A.left_unit,B.left_unit] using indicator x y
  right_unit x y := by simpa [A.right_unit,B.right_unit] using indicator x y
  rigid_unit x y := by simpa [A.rigid_unit,B.rigid_unit] using indicator y (e A.rank B.rank (A.dual (L x),B.dual (T x)))
  frob_left x y z := by simp [← A.frob_left, ← B.frob_left]
  frob_right x y z := by simp [← A.frob_right, ← B.frob_right]
  assoc x y z w := by
    rw [sumTensor4 (A.N (L x) (L y)) (fun m => A.N m (L z) (L w))
      (B.N (T x) (T y)) (fun m => B.N m (T z) (T w)),
      sumTensor4 (fun m => A.N (L x) m (L w)) (A.N (L y) (L z))
        (fun m => B.N (T x) m (T w)) (B.N (T y) (T z)),
      A.assoc,B.assoc]
  fpdim x := A.fpdim (L x) * B.fpdim (T x)
  fpdim_pos x := Nat.mul_pos (A.fpdim_pos _) (B.fpdim_pos _)
  fpdim_unit := by simp [A.fpdim_unit,B.fpdim_unit]
  fpdim_dual x := by simp [A.fpdim_dual,B.fpdim_dual]
  fpdim_mul x y := by
    rw [sumTensor4,← A.fpdim_mul,← B.fpdim_mul]
    ac_rfl

lemma tensorTotal (A B : IntFusionRing) :
    totalFPdim (tensor A B) = totalFPdim A * totalFPdim B := by
  unfold totalFPdim
  change finSum (A.rank*B.rank) _ = _
  exact sumTensor4 A.fpdim A.fpdim B.fpdim B.fpdim

lemma tensorFrob (A B : IntFusionRing) (hA : IsFrobeniusType A) (hB : IsFrobeniusType B) :
    IsFrobeniusType (tensor A B) := by
  intro x
  rw [tensorTotal]
  exact mul_dvd_mul (hA (L x)) (hB (T x))

lemma tensorWf (A B : IntFusionRing) (hA : IsWeaklyFrobenius A) (hB : IsWeaklyFrobenius B) :
    IsWeaklyFrobenius (tensor A B) := by
  intro x
  obtain ⟨m,hm,hd⟩ := hA (L x)
  obtain ⟨n,hn,he⟩ := hB (T x)
  refine ⟨m+n, by omega, ?_⟩
  rw [tensorTotal,mul_pow]
  exact mul_dvd_mul (hd.trans (pow_dvd_pow _ (by omega))) (he.trans (pow_dvd_pow _ (by omega)))

def coeff (g a b c d : Nat) (i j k : Nat) : Nat :=
  if i < g then
    if j < g then if k = (i+j)%g then 1 else 0
    else if k = j then 1 else 0
  else if j < g then if k = i then 1 else 0
  else if i = g then
    if j = g then if k < g then 1 else if k = g then a else b
    else if k < g then 0 else if k = g then b else c
  else if j = g then if k < g then 0 else if k = g then b else c
  else if k < g then 1 else if k = g then c else d

set_option maxHeartbeats 0 in
def r3 : IntFusionRing where
  rank := 3
  rank_pos := by decide
  unitIdx := 0
  dual := ![0,1,2]
  N i j k := coeff 2 1 0 0 0 i.val j.val k.val
  fpdim := ![1,1,2]
  dual_unit := by decide +kernel
  dual_invol := by decide +kernel
  left_unit := by decide +kernel
  right_unit := by decide +kernel
  rigid_unit := by decide +kernel
  frob_left := by decide +kernel
  frob_right := by decide +kernel
  assoc := by decide +kernel
  fpdim_pos := by decide +kernel
  fpdim_unit := by decide +kernel
  fpdim_dual := by decide +kernel
  fpdim_mul := by decide +kernel

set_option maxHeartbeats 0 in
def r5 : IntFusionRing where
  rank := 5
  rank_pos := by decide
  unitIdx := 0
  dual := ![0,2,1,3,4]
  N i j k := coeff 3 1 3 4 6 i.val j.val k.val
  fpdim := ![1,1,1,6,9]
  dual_unit := by decide +kernel
  dual_invol := by decide +kernel
  left_unit := by decide +kernel
  right_unit := by decide +kernel
  rigid_unit := by decide +kernel
  frob_left := by decide +kernel
  frob_right := by decide +kernel
  assoc := by decide +kernel
  fpdim_pos := by decide +kernel
  fpdim_unit := by decide +kernel
  fpdim_dual := by decide +kernel
  fpdim_mul := by decide +kernel

set_option maxHeartbeats 0 in
def r4 : IntFusionRing where
  rank := 4
  rank_pos := by decide
  unitIdx := 0
  dual := ![0,1,2,3]
  N i j k := coeff 2 1 0 2 1 i.val j.val k.val
  fpdim := ![1,1,2,3]
  dual_unit := by decide +kernel
  dual_invol := by decide +kernel
  left_unit := by decide +kernel
  right_unit := by decide +kernel
  rigid_unit := by decide +kernel
  frob_left := by decide +kernel
  frob_right := by decide +kernel
  assoc := by decide +kernel
  fpdim_pos := by decide +kernel
  fpdim_unit := by decide +kernel
  fpdim_dual := by decide +kernel
  fpdim_mul := by decide +kernel

set_option maxHeartbeats 0 in
def r2 : IntFusionRing where
  rank := 2
  rank_pos := by decide
  unitIdx := 0
  dual := ![0,1]
  N i j k := coeff 2 0 0 0 0 i.val j.val k.val
  fpdim := ![1,1]
  dual_unit := by decide +kernel
  dual_invol := by decide +kernel
  left_unit := by decide +kernel
  right_unit := by decide +kernel
  rigid_unit := by decide +kernel
  frob_left := by decide +kernel
  frob_right := by decide +kernel
  assoc := by decide +kernel
  fpdim_pos := by decide +kernel
  fpdim_unit := by decide +kernel
  fpdim_dual := by decide +kernel
  fpdim_mul := by decide +kernel

end OMA.P_mo_430689

open OMA.P_mo_430689

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_430689.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    refine ⟨wfRad R,wfBound R,?_,?_⟩
    · intro h i
      exact ⟨1,le_rfl,by simpa using h i⟩
    · intro h
      exact ⟨by simp [totalFPdim,fs,show ∀ i, R.fpdim i = 1 from h], fun i => by simp [h i]⟩
  · intro A B
    refine ⟨tensor A B,rfl,?_,tensorTotal A B,tensorFrob A B,tensorWf A B⟩
    intro i j
    rw [← ep]
    simp [tensor]
  · refine ⟨r3,r5,r4,r2,tensor r4 r2,⟨rfl,by decide,?_,by unfold IsFrobeniusType; decide +kernel⟩,
      ⟨rfl,by decide,?_,by unfold IsFrobeniusType; decide +kernel⟩,⟨rfl,by decide,?_⟩,
      ⟨rfl,by unfold IsPointed; decide +kernel,by decide⟩,⟨rfl,tensorTotal r4 r2,?_⟩⟩
    · intro h
      have := h (2 : Fin 3)
      change 2 = 1 at this
      omega
    · apply (wfBound r5).2
      unfold SatisfiesBoundedWeakFrob
      decide +kernel
    · intro h
      have := (wfRad r4).1 h (2 : Fin 4) 2 (Nat.prime_def.mp Nat.prime_two) (by decide)
      change 2 ∣ 15 at this
      omega
    · unfold IsFrobeniusType
      decide +kernel
