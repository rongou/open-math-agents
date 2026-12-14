import OMAStatements.S_mo_374875
import Mathlib

open OMA.S_mo_374875
open scoped BigOperators

namespace OMA.P_mo_374875

variable {r : Nat}
abbrev Z (r : Nat) := Fin r → ℤ
def u (i : Fin r) : Z r := fun p => if p = i then 1 else 0
def shift (i j : Fin r) (z : Z r) := z - u i + u j
def T (i j : Fin r) (f : Z r → ℤ) (z : Z r) :=
  (z j - u i j + 1) * f (shift i j z)
def ext (f : (Fin r → Nat) → ℤ) (z : Z r) :=
  if ∀ p, 0 ≤ z p then f (fun p => (z p).toNat) else 0
def liftNat (α : Fin r → Nat) : Z r := fun p => α p

@[simp] theorem ext_lift (f : (Fin r → Nat) → ℤ) (α : Fin r → Nat) :
    ext f (liftNat α) = f α := by simp [ext, liftNat, Int.natCast_nonneg]

theorem shift_lift (i j : Fin r) (α : Fin r → Nat) (hi : α i ≠ 0) :
    shift i j (liftNat α) = liftNat (incAt (decAt α i) j) := by
  funext p
  by_cases hp : p = i <;> by_cases hq : p = j
  all_goals simp [shift, u, liftNat, decAt, incAt, hp, hq] at *
  all_goals first | omega | subst p; omega

theorem bridge (i j : Fin r) (f : (Fin r → Nat) → ℤ) :
    T i j (ext f) = ext (eulerOp i j f) := by
  funext z
  by_cases hz : ∀ p, 0 ≤ z p
  · let α : Fin r → Nat := fun p => (z p).toNat
    have hα : liftNat α = z := funext fun p => Int.toNat_of_nonneg (hz p)
    rw [← hα, ext_lift]
    by_cases hi : α i = 0
    · rw [eulerOp, if_pos hi]
      by_cases hij : j = i
      · subst j
        simp [T, u, liftNat, hi]
      · have hn : ¬ ∀ p, 0 ≤ shift i j (liftNat α) p := by
          intro h
          have hh := h i
          simp [shift, u, liftNat, hi, Ne.symm hij] at hh
        simp [T, ext, hn]
    · rw [T, shift_lift i j α hi, ext_lift, eulerOp, if_neg hi]
      congr 1
      by_cases h : j = i
      · subst j
        simp [u, liftNat, decAt]
        omega
      · simp [u, liftNat, decAt, h]
  · rw [ext, if_neg hz, T]
    by_cases hs : ∀ p, 0 ≤ shift i j z p
    · push_neg at hz
      obtain ⟨p, hp⟩ := hz
      have hh := hs p
      simp only [shift, Pi.sub_apply, Pi.add_apply, u] at hh
      by_cases hpj : p = j
      · subst p
        simp only [if_pos rfl] at hh
        have hc : z j - u i j + 1 = 0 := by
          unfold u
          omega
        rw [hc, zero_mul]
      · simp only [if_neg hpj, add_zero] at hh
        split_ifs at hh <;> omega
    · simp [ext, hs]

def N (a c b d : Fin r) (f : Z r → ℤ) (z : Z r) :=
  let s := z - u a - u c
  (s b + 1) * (s d + u b d + 1) * f (s + u b + u d)

theorem normal (a b c d : Fin r) (f : Z r → ℤ) (z : Z r) :
    T a b (T c d f) z = N a c b d f z + (if b = c then T a d f z else 0) := by
  have harg : shift c d (shift a b z) = z - u a - u c + u b + u d := by
    unfold shift
    abel
  have hc : z b - u a b + 1 = (z - u a - u c) b + 1 + u c b := by
    simp only [Pi.sub_apply]
    ring
  have hd : shift a b z d - u c d + 1 = (z - u a - u c) d + u b d + 1 := by
    simp only [shift, Pi.sub_apply, Pi.add_apply]
    ring
  rw [T, T, harg, hc, hd]
  by_cases h : b = c
  · subst c
    have hu : z - u a - u b + u b + u d = shift a d z := by unfold shift; abel
    simp only [if_pos rfl, N, u, Pi.sub_apply, hu]
    simp only [T, u, if_pos rfl, if_true]
    ring
  · simp only [N, if_neg h, u, Pi.sub_apply, add_zero]
    ring

theorem N_left (a c b d : Fin r) (f : Z r → ℤ) (z : Z r) :
    N a c b d f z = N c a b d f z := by
  have h : z - u a - u c = z - u c - u a := by abel
  simp only [N, h]

theorem N_right (a c b d : Fin r) (f : Z r → ℤ) (z : Z r) :
    N a c b d f z = N a c d b f z := by
  by_cases h : b = d
  · subst d
    rfl
  · have ha : z - u a - u c + u b + u d = z - u a - u c + u d + u b := by abel
    simp only [N, u, if_neg h, if_neg (Ne.symm h), add_zero, ha]
    ring

theorem sumNat (f : Fin r → Nat) : finNatSum r f = ∑ i, f i := by
  induction r with
  | zero => simp [finNatSum]
  | succ r ih => rw [finNatSum, ih, Fin.sum_univ_castSucc]; rfl

theorem sumInt (f : Fin r → ℤ) : finIntSum r f = ∑ i, f i := by
  induction r with
  | zero => simp [finIntSum]
  | succ r ih => rw [finIntSum, ih, Fin.sum_univ_castSucc]; rfl

theorem castShift (i j : Fin r) (α : Fin r → Nat) (hi : α i ≠ 0) :
    finNatSum r (incAt (decAt α i) j) = finNatSum r α := by
  rw [sumNat, sumNat]
  have h : (∑ p, (liftNat (incAt (decAt α i) j)) p) = ∑ p, (liftNat α) p := by
    rw [← shift_lift i j α hi]
    simp [shift, Finset.sum_add_distrib, Finset.sum_sub_distrib, u]
  simp only [liftNat, ← Nat.cast_sum] at h
  exact_mod_cast h

theorem partOne : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r a b c d f α
    have h := congrArg id (show T a b (T c d (ext f)) (liftNat α) -
        T c d (T a b (ext f)) (liftNat α) =
        (if b = c then T a d (ext f) (liftNat α) else 0) -
        (if d = a then T c b (ext f) (liftNat α) else 0) by
          rw [normal, normal, N_left a c b d, N_right c a b d]
          ring)
    simpa only [id, bridge, ext_lift, eq_comm (a := d) (b := a)] using h
  · intro r i j k l f α
    have h : T k i (T l j (ext f)) (liftNat α) - T l i (T k j (ext f)) (liftNat α) -
        (if i = l then T k j (ext f) (liftNat α) else 0) +
        (if i = k then T l j (ext f) (liftNat α) else 0) = 0 := by
          rw [normal, normal, N_left k l i j]
          ring
    simpa only [bridge, ext_lift] using h
  · intro r f α
    have h (p : Fin r) : eulerOp p p f α = (α p : ℤ) * f α := by
      rw [← ext_lift (eulerOp p p f) α, ← bridge]
      simp [T, shift, u, ext_lift, liftNat]
    simp only [sumInt, sumNat, h, Nat.cast_sum, Finset.sum_mul]
  · intro r n i j f hf α hα
    by_cases hi : α i = 0
    · simp [eulerOp, hi]
    · rw [eulerOp, if_neg hi, hf _ (by rwa [castShift i j α hi]), mul_zero]

instance instRing (A : AssocRing) : Ring A.R :=
  letI : Add A.R := ⟨A.add⟩
  letI : Neg A.R := ⟨A.neg⟩
  letI : Mul A.R := ⟨A.mul⟩
  letI : Zero A.R := ⟨A.zero⟩
  letI : One A.R := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add (fun x => (A.add_comm _ _).trans (A.add_neg x))
    A.mul_assoc A.one_mul A.mul_one A.left_distrib A.right_distrib

theorem rsum (A : AssocRing) (f : Fin r → A.R) : rFinSum A r f = ∑ i, f i := by
  induction r with
  | zero => exact (Finset.sum_empty (f := f)).symm
  | succ r ih => rw [rFinSum, ih, Fin.sum_univ_castSucc]; rfl

theorem rnat (A : AssocRing) (n : Nat) (x : A.R) : rNatMul A n x = n • x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rNatMul, ih, succ_nsmul]; rfl

theorem rNatOne (A : AssocRing) (n : Nat) : rNatMul A n A.one = (n : A.R) := by
  rw [rnat]
  change n • (1 : A.R) = _
  simp

theorem partTwo : Part2 := by
  intro A m n e hs hm
  simp only [rsum, rNatOne] at hs ⊢
  have h (a b : Fin (m + 1)) :
      e a b * e b a = e b b * e a a + (e a a - if b = a then e a a else 0) := by
    have hh := hm a b b a
    change e a b * e b a - e b b * e a a =
      (if b = b then e a a else 0) - (if b = a then e b a else 0) at hh
    rw [sub_eq_iff_eq_add.mp hh, add_comm]
    by_cases hba : b = a
    · subst b
      simp
    · simp [hba]
  have inner (a : Fin (m + 1)) :
      (∑ b, e a b * e b a) = ((n : A.R) + m) * e a a := by
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, nsmul_eq_mul, Nat.cast_succ]
    noncomm_ring
  change (∑ a, ∑ b, e a b * e b a) = _
  simp only [inner, ← Finset.mul_sum, hs, Nat.cast_mul, Nat.cast_add]
  exact (Nat.cast_commute n ((n : A.R) + m)).symm.eq

theorem casimir {R : Type} [Ring R] (x e f y t : R)
    (hc : x * y = y * x) (he : e * f - f * e = x - y) (hs : x + y = t) :
    4 * (x * y - f * e + y) = t * (t + 2) -
      ((x - y) * (x - y) + 2 * (e * f + f * e)) := by
  rw [← hs, sub_eq_iff_eq_add.mp he]
  noncomm_ring [hc]

theorem partThree : Part3 := by
  intro A n x e f y hc he hs
  change x * y = y * x at hc
  change e * f - f * e = x - y at he
  change x + y = rNatMul A n A.one at hs
  change rNatMul A 4 (x * y - f * e + y) =
    rNatMul A (n * (n + 2)) A.one -
      ((x - y) * (x - y) + rNatMul A 2 (e * f + f * e))
  simp only [rNatOne, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hs
  simp only [rNatOne, rnat, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hu : ∀ a : A.R, a * A.one = a := A.mul_one
  simpa only [hu] using casimir x e f y (n : A.R) hc he hs

theorem partFour : Part4 := by
  have h (r : Nat) (x ξ : Fin r → ℤ) (a b : Fin r) :
      finIntSum r (fun p => symMat x ξ a p * symMat x ξ p b) =
        finIntSum r (fun p => symMat x ξ p p) * symMat x ξ a b := by
    rw [sumInt, sumInt, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold symMat
    ring
  refine ⟨?_, h, ?_⟩
  · intros
    unfold symMat
    ring
  · intro r x ξ hz a b
    rw [h, hz, zero_mul]

end OMA.P_mo_374875

theorem OMA.solution : type_of% @OMA.S_mo_374875.main :=
  ⟨OMA.P_mo_374875.partOne, OMA.P_mo_374875.partTwo,
    OMA.P_mo_374875.partThree, OMA.P_mo_374875.partFour⟩
