import OMAStatements.S_mo_380812
import Mathlib

open OMA.S_mo_380812
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

open ZeroObject

namespace OMA.P_mo_380812

variable {C : Type} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] {G : Type} [AddCommGroup G]

lemma val_zero (χ : AdditiveInvariant C G) : χ.val (0 : C) = 0 := by
  have h := χ.map_distTriang (contractible_distinguished (0 : C))
  change χ.val (0 : C) = χ.val (0 : C) + χ.val (0 : C) at h
  exact add_left_cancel (show χ.val (0 : C) + χ.val (0 : C) = χ.val (0 : C) + 0 by simpa using h.symm)

lemma val_iso (χ : AdditiveInvariant C G) {X Y : C} (e : X ≅ Y) :
    χ.val X = χ.val Y := by
  let T := Triangle.mk e.hom (0 : Y ⟶ (0 : C)) 0
  have hT : T ∈ distTriang C := (Triangle.distinguished_iff_of_isZero₃ T (isZero_zero C)).2
    (by change IsIso e.hom; infer_instance)
  have h := χ.map_distTriang hT
  change χ.val Y = χ.val X + χ.val (0 : C) at h
  rw [val_zero, add_zero] at h
  exact h.symm

lemma val_shift_zero (χ : AdditiveInvariant C G) (X : C) (n : ℤ) :
    χ.val (X⟦n⟧) = 0 ↔ χ.val X = 0 := by
  induction n using Int.induction_on with
  | zero =>
    rw [val_iso χ ((shiftFunctorZero C ℤ).app X)]
    rfl
  | succ n ih =>
    rw [val_iso χ ((shiftFunctorAdd C (n : ℤ) 1).app X)]
    change χ.val (X⟦(n : ℤ)⟧⟦(1 : ℤ)⟧) = 0 ↔ _
    rw [χ.map_shift_one, neg_eq_zero, ih]
  | pred n ih =>
    have h := val_iso χ ((shiftFunctorAdd' C (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by omega)).app X)
    change χ.val (X⟦(-(n : ℤ))⟧) = χ.val (X⟦(-(n : ℤ) - 1)⟧⟦(1 : ℤ)⟧) at h
    rw [χ.map_shift_one] at h
    rw [← ih, h, neg_eq_zero]

lemma vanishes (t : TStructure C) (hb : ∀ X : C, t.bounded X)
    (χ : AdditiveInvariant C G) (hh : ∀ A : C, t.heart A → χ.val A = 0)
    (X : C) : χ.val X = 0 := by
  have aux : ∀ (n : ℕ) (a : ℤ) (Y : C), t.IsGE Y a → t.IsLE Y (a + n) → χ.val Y = 0 := by
    intro n
    induction n with
    | zero =>
      intro a Y hge hle
      have hle' : t.IsLE Y a := by simpa using hle
      have hs : t.heart (Y⟦a⟧) := (t.mem_heart_iff _).2
        ⟨t.isLE_shift Y a a 0, t.isGE_shift Y a a 0⟩
      exact (val_shift_zero χ Y a).1 (hh _ hs)
    | succ n ih =>
      intro a Y hge hle
      let L := (t.truncLT (a + 1)).obj Y
      let R := (t.truncGE (a + 1)).obj Y
      have hl : χ.val L = 0 := by
        apply ih a L
        · dsimp [L]; infer_instance
        · exact t.isLE_truncLT_obj Y (a + 1) (a + n) (by omega)
      have hr : χ.val R = 0 := by
        apply ih (a + 1) R
        · dsimp [R]; infer_instance
        · haveI : t.IsLE Y (a + 1 + (n : ℤ)) := by
            convert hle using 1 <;> omega
          dsimp [R]
          infer_instance
      have h := χ.map_distTriang (t.triangleLTGE_distinguished (a + 1) Y)
      change χ.val Y = χ.val L + χ.val R at h
      rw [hl, hr, add_zero] at h
      exact h
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hb X
  by_cases hab : a ≤ b
  · apply aux (b - a).toNat a X ha
    convert hb' using 1 <;> omega
  · exact (val_iso χ (t.isZero X b a (by omega)).isoZero).trans (val_zero χ)

end OMA.P_mo_380812

open OMA.P_mo_380812

theorem OMA.solution : type_of% @OMA.S_mo_380812.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ _ _ _ _ t hb G _ χ hh X
    exact vanishes t hb χ hh X
  · intro C _ _ _ _ _ _ _ rk deg h p q hq S hS ht
    obtain ⟨t, hb, rfl⟩ := ht
    let χ : AdditiveInvariant C ℤ :=
      { val := fun X => q * deg.val X - p * rk.val X
        map_distTriang := by
          intro T hT
          rw [deg.map_distTriang hT, rk.map_distTriang hT]
          ring
        map_shift_one := by
          intro X
          rw [deg.map_shift_one, rk.map_shift_one]
          ring }
    have hz := vanishes t hb χ (fun X hX => sub_eq_zero.mpr (hS X hX))
    obtain ⟨O, L, hO, hO', hL, hL'⟩ := h
    have h₁ := hz O
    have h₂ := hz L
    change q * deg.val O - p * rk.val O = 0 at h₁
    change q * deg.val L - p * rk.val L = 0 at h₂
    rw [hO, hO'] at h₁
    rw [hL, hL'] at h₂
    simp at h₁ h₂
    omega
  · intro p q hq
    constructor
    · intro h
      let K : AddSubgroup (ℤ × ℤ) :=
        { carrier := FixedSlopeLattice p q
          zero_mem' := by simp [FixedSlopeLattice]
          add_mem' := by
            intro x y hx hy
            change q * x.2 = p * x.1 at hx
            change q * y.2 = p * y.1 at hy
            change q * (x.2 + y.2) = p * (x.1 + y.1)
            rw [mul_add, mul_add, hx, hy]
          neg_mem' := by
            intro x hx
            change q * x.2 = p * x.1 at hx
            change q * (-x.2) = p * (-x.1)
            rw [mul_neg, mul_neg, hx] }
      have hk : AddSubgroup.closure (FixedSlopeLattice p q) ≤ K :=
        (AddSubgroup.closure_le K).mpr (fun _ hx => hx)
      rw [h] at hk
      have h01 : (0, 1) ∈ K := hk (by trivial)
      change q * 1 = p * 0 at h01
      simp at h01
      omega
    · let K := AddSubgroup.closure (TiltedHeartLattice p q)
      let d : ℤ := max p 0 + 1
      have h01 : (0, 1) ∈ K := AddSubgroup.subset_closure (by simp [TiltedHeartLattice])
      have hd : (1, d) ∈ K := AddSubgroup.subset_closure (by
        left
        change 0 < (1 : ℤ) ∧ p * 1 < q * d
        have h₁ : p < d := by dsimp [d]; omega
        have h₂ : 0 < d := by dsimp [d]; omega
        have h₃ : d ≤ q * d := by nlinarith
        simp
        omega)
      have h10 : (1, 0) ∈ K := by
        have h := K.sub_mem hd (K.zsmul_mem h01 d)
        simpa using h
      apply top_unique
      intro x _
      have h := K.add_mem (K.zsmul_mem h10 x.1) (K.zsmul_mem h01 x.2)
      simpa using h
