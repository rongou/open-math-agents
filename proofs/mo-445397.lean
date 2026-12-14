import OMAStatements.S_mo_445397
import Mathlib.Tactic

open OMA.S_mo_445397

namespace OMA.P_mo_445397

theorem hom_ext {I : TerminalIndex} {M : MonoidalModelCat}
    {X Y : SimpObj I M} (f g : SimpHom X Y)
    (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f
  cases g
  congr
  funext n
  exact h n

def liftHom (I : TerminalIndex) (M : MonoidalModelCat) (X : M.Obj)
    (Y : SimpObj I M) (f : M.Hom X (ev0Obj Y)) :
    SimpHom (constObj I M X) Y where
  app n := M.comp f (Y.map (I.toZero n))
  naturality {m n} α := by
    change M.Hom X (Y.obj I.zero) at f
    change M.comp (M.id X) (M.comp f (Y.map (I.toZero m))) =
      M.comp (M.comp f (Y.map (I.toZero n))) (Y.map α)
    rw [M.id_comp, M.comp_assoc, ← Y.map_comp, I.toZero_unique (I.comp α (I.toZero n))]

theorem left_aux (F : Nat → Bool) (p n : Nat) :
    ordinalDayConvAux ordinalDayUnit F p n = F n := by
  induction p with
  | zero => simp [ordinalDayConvAux, ordinalDayUnit]
  | succ p ih => simp [ordinalDayConvAux, ordinalDayUnit, ih]

theorem right_aux (F : Nat → Bool) (p n : Nat) (h : p < n) :
    ordinalDayConvAux F ordinalDayUnit p n = false := by
  induction p with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [ordinalDayConvAux, ordinalDayUnit]
  | succ p ih =>
    have h' : p < n := by omega
    have hpos : 0 < n - (p + 1) := by omega
    have hunit : ordinalDayUnit (n - (p + 1)) = false := by
      cases he : n - (p + 1) with
      | zero => omega
      | succ k => rfl
    simp [ordinalDayConvAux, hunit, ih h']

end OMA.P_mo_445397

open OMA.P_mo_445397

theorem OMA.solution : type_of% @OMA.S_mo_445397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I M X Y
    refine ⟨{ toFun := fun f => f.app I.zero
              invFun := liftHom I M X Y
              left_inv := ?_
              right_inv := ?_ }⟩
    · intro f
      apply hom_ext
      intro n
      have h := f.naturality (I.toZero n)
      change M.comp (M.id X) (f.app n) =
        M.comp (f.app I.zero) (Y.map (I.toZero n)) at h
      exact h.symm.trans (M.id_comp (f.app n))
    · intro f
      change M.comp f (Y.map (I.toZero I.zero)) = f
      rw [← I.toZero_unique (I.id I.zero), Y.map_id]
      exact M.comp_id f
  · intro I M
    refine ⟨?_, rfl, ?_, rfl, ?_, ?_⟩
    · intro X Y
      simp [constObj, levelwiseTensor, M.tensor_id]
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
  · intro I M
    refine ⟨?_, ?_, ?_⟩
    · intro X Y f
      exact ⟨fun h => h I.zero, fun h _ => h⟩
    · intro X Y φ h
      exact h I.zero
    · intro Y₁ Z₁ Y₂ Z₂ φ ψ h₁ h₂ n
      exact M.we_tensor (h₁ n) (h₂ n)
  · refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · let f : F2MonoidalCat.Hom F2MonoidalCat.unitObj F2MonoidalCat.unitObj :=
        ⟨true, Or.inl ⟨rfl, rfl⟩⟩
      let g : F2MonoidalCat.Hom F2MonoidalCat.unitObj F2MonoidalCat.unitObj :=
        ⟨false, Or.inr rfl⟩
      refine ⟨constHom DeltaIndex F2MonoidalCat f, constHom DeltaIndex F2MonoidalCat g, ?_⟩
      intro h
      have h' := congrArg (fun φ : SimpHom (levelwiseUnit DeltaIndex F2MonoidalCat)
          (levelwiseUnit DeltaIndex F2MonoidalCat) => (φ.app DeltaIndex.zero).val) h
      change true = false at h'
      contradiction
    · intro F
      funext n
      exact left_aux F n n
    · intro F
      funext n
      cases n with
      | zero => simp [ordinalDayConv, ordinalDayConvAux, ordinalDayUnit]
      | succ n =>
        change ordinalDayConvAux F ordinalDayUnit (n + 1) (n + 1) = F (n + 1)
        rw [ordinalDayConvAux]
        simp [right_aux F n (n + 1) (Nat.lt_succ_self n), ordinalDayUnit]
    · intro h
      have h' := congrFun h 1
      change true = false at h'
      contradiction
