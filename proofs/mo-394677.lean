import OMAStatements.S_mo_394677
import Mathlib.Data.Finsupp.Multiset

open Multiplicative Finsupp

private lemma isUnit_iff_one {α : Type} (x : Multiplicative (α →₀ ℕ)) :
    IsUnit x ↔ x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : toAdd u.1 + toAdd u.2 = 0 := by
      rw [← toAdd_mul, u.val_inv, toAdd_one]
    have h0 : toAdd u.1 = 0 := by
      ext a
      have ha := congrArg (fun f => f a) h
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at ha ⊢
      omega
    exact ofAdd_toAdd u.1 ▸ h0 ▸ rfl
  · rintro rfl
    exact isUnit_one

private lemma prod_map_single {α : Type} [DecidableEq α] (s : Multiset α) :
    (s.map fun a => ofAdd (single a (1 : ℕ))).prod = ofAdd (Multiset.toFinsupp s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← ofAdd_add]
    congr 1
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_394677.main := by
  intro α
  classical
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro u
    apply Units.ext
    exact (isUnit_iff_one u.1).mp u.isUnit
  · intro x
    constructor
    · intro hx
      have hne : toAdd x ≠ 0 := by
        intro h0
        apply hx.not_isUnit
        rw [isUnit_iff_one, ← ofAdd_toAdd x, h0]
        rfl
      obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hpos : 0 < toAdd x a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      let r : α →₀ ℕ := (toAdd x).update a (toAdd x a - 1)
      have hdecomp : x = ofAdd (single a 1) * ofAdd r := by
        rw [← ofAdd_add]
        apply toAdd.injective
        rw [toAdd_ofAdd]
        ext b
        by_cases hba : b = a
        · subst hba
          simp only [Finsupp.add_apply, r, Finsupp.coe_update, Function.update_self,
            Finsupp.single_eq_same]
          omega
        · simp only [Finsupp.add_apply, r, Finsupp.coe_update, Function.update_of_ne hba,
            Finsupp.single_eq_of_ne hba, zero_add]
      rcases hx.isUnit_or_isUnit hdecomp with hu | hu
      · rw [isUnit_iff_one] at hu
        have h1 : single a (1 : ℕ) = 0 := by
          have := congrArg toAdd hu
          simpa using this
        have := congrArg (fun f => f a) h1
        simp at this
      · rw [isUnit_iff_one] at hu
        refine ⟨a, ?_⟩
        rw [hdecomp, hu, mul_one]
    · rintro ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [isUnit_iff_one]
        intro h
        have h1 : single a (1 : ℕ) = 0 := by
          have := congrArg toAdd h
          simpa using this
        have := congrArg (fun f => f a) h1
        simp at this
      · intro y z hyz
        have hadd : single a (1 : ℕ) = toAdd y + toAdd z := by
          have := congrArg toAdd hyz
          simpa using this
        have hsum : toAdd y a + toAdd z a = 1 := by
          have := congrArg (fun f => f a) hadd
          simpa using this.symm
        have hother : ∀ b ≠ a, toAdd y b = 0 ∧ toAdd z b = 0 := by
          intro b hba
          have := congrArg (fun f => f b) hadd
          simp [Ne.symm hba] at this
          omega
        rcases (by omega : toAdd y a = 0 ∨ toAdd z a = 0) with hy0 | hz0
        · left
          rw [isUnit_iff_one]
          apply toAdd.injective
          rw [toAdd_one]
          ext b
          by_cases hba : b = a
          · subst hba; exact hy0
          · exact (hother b hba).1
        · right
          rw [isUnit_iff_one]
          apply toAdd.injective
          rw [toAdd_one]
          ext b
          by_cases hba : b = a
          · subst hba; exact hz0
          · exact (hother b hba).2
  · intro x
    refine ⟨Multiset.toFinsupp.symm (toAdd x), ?_, ?_⟩
    · dsimp only
      rw [prod_map_single, Multiset.toFinsupp.apply_symm_apply, ofAdd_toAdd]
    · intro s hs
      rw [prod_map_single] at hs
      have h1 : toAdd x = Multiset.toFinsupp s := by
        have := congrArg toAdd hs
        simpa using this
      rw [h1]
      exact (Multiset.toFinsupp.symm_apply_apply s).symm
