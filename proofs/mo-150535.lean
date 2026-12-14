import OMAStatements.S_mo_150535
import Mathlib

-- Problem: mo-150535
-- Upstream: https://mathoverflow.net/questions/150535
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_150535
open OMA.S_mo_150535

theorem cancel (C : PreadditiveCat) {X Y : C.Obj} (x : C.Hom X Y) (h : C.addMor x x = x) :
    x = C.zeroMor X Y := by
  calc x = C.addMor x (C.zeroMor X Y) := (C.add_zero x).symm
    _ = C.addMor x (C.addMor x (C.negMor x)) := by rw [C.add_neg]
    _ = C.addMor (C.addMor x x) (C.negMor x) := (C.add_assoc _ _ _).symm
    _ = C.zeroMor X Y := by rw [h, C.add_neg]

theorem part1 (C : PreadditiveCat) (A B D : C.Obj) (iota : C.Hom A B) (kappa : C.Hom B D) :
    (∀ (p : C.Hom B A) (s : C.Hom D B),
        IsCompletedSplitting C A B D iota kappa p s →
        IsOrderTwo C A B D iota kappa ∧ C.comp p s = C.zeroMor D A ∧
        IsShortExact C A B D iota kappa) ∧
      (IsShortExact C A B D iota kappa →
        IsExactAt C A B D iota kappa ∧ IsOrderTwo C A B D iota kappa) ∧
      (IsExactAt C A B D iota kappa → IsOrderTwo C A B D iota kappa) := by
  refine ⟨fun p s ⟨hpi, hks, hsum⟩ => ?_, fun h => ?_, fun h => h.1⟩
  · have hpi' : ∀ {X} (f : C.Hom X A), C.comp p (C.comp iota f) = f := fun f => by
      rw [← C.comp_assoc, hpi, C.id_comp]
    have hks' : ∀ {X} (f : C.Hom X D), C.comp kappa (C.comp s f) = f := fun f => by
      rw [← C.comp_assoc, hks, C.id_comp]
    have hko : C.comp kappa iota = C.zeroMor A D := by
      apply cancel
      symm
      calc C.comp kappa iota = C.comp kappa (C.comp (C.id B) iota) := by rw [C.id_comp]
        _ = C.comp kappa (C.comp (C.addMor (C.comp iota p) (C.comp s kappa)) iota) := by rw [hsum]
        _ = C.addMor (C.comp kappa iota) (C.comp kappa iota) := by
          rw [C.add_comp, C.comp_add, C.comp_assoc, C.comp_assoc, hpi, C.comp_id, hks']
    have hps : C.comp p s = C.zeroMor D A := by
      apply cancel
      symm
      calc C.comp p s = C.comp p (C.comp (C.id B) s) := by rw [C.id_comp]
        _ = C.comp p (C.comp (C.addMor (C.comp iota p) (C.comp s kappa)) s) := by rw [hsum]
        _ = C.addMor (C.comp p s) (C.comp p s) := by
          rw [C.add_comp, C.comp_add, C.comp_assoc, C.comp_assoc, hks, C.comp_id, hpi']
    refine ⟨hko, hps, ?_, ?_, ⟨hko, fun h hh => ⟨C.comp p h, ?_, fun v hv => ?_⟩⟩,
      ⟨hko, fun h hh => ⟨C.comp h s, ?_, fun v hv => ?_⟩⟩⟩
    · intro W g1 g2 hg
      rw [← hpi' g1, hg, hpi']
    · intro Z h1 h2 hh
      have := congrArg (fun t => C.comp t s) hh
      simp only [C.comp_assoc, hks, C.comp_id] at this
      exact this
    · calc C.comp iota (C.comp p h) = C.addMor (C.comp iota (C.comp p h)) (C.comp s (C.comp kappa h)) := by
            rw [hh, C.comp_zero, C.add_zero]
        _ = C.comp (C.addMor (C.comp iota p) (C.comp s kappa)) h := by
            rw [C.add_comp, C.comp_assoc, C.comp_assoc]
        _ = h := by rw [hsum, C.id_comp]
    · rw [← hv, hpi']
    · calc C.comp (C.comp h s) kappa = C.addMor (C.comp (C.comp h iota) p) (C.comp (C.comp h s) kappa) := by
            rw [hh, C.zero_comp, C.zero_add]
        _ = C.comp h (C.addMor (C.comp iota p) (C.comp s kappa)) := by
            rw [C.comp_add, C.comp_assoc, C.comp_assoc]
        _ = h := by rw [hsum, C.comp_id]
    · rw [← hv, C.comp_assoc, hks, C.comp_id]
  · obtain ⟨_, _, hk, _⟩ := h
    exact ⟨⟨hk.1, A, iota, C.id A, hk, fun h1 h2 hh => by
      rw [C.comp_id, C.comp_id] at hh; exact hh, C.comp_id iota⟩, hk.1⟩

abbrev H (X Y : Fin 3) : Type := Fin (2 ^ min X.val Y.val)

def ex (i j k : Fin 3) : ℕ := j.val + min i.val k.val - min i.val j.val - min j.val k.val

def cmp {X Y Z : Fin 3} (g : H Y Z) (f : H X Y) : H X Z :=
  ⟨(g.val * f.val * 2 ^ ex X Y Z) % 2 ^ min X.val Z.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def idm (X : Fin 3) : H X X := ⟨1 % 2 ^ min X.val X.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def zm (X Y : Fin 3) : H X Y := ⟨0, Nat.two_pow_pos _⟩

def addm {X Y : Fin 3} (f g : H X Y) : H X Y :=
  ⟨(f.val + g.val) % 2 ^ min X.val Y.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def negm {X Y : Fin 3} (f : H X Y) : H X Y :=
  ⟨(2 ^ min X.val Y.val - f.val) % 2 ^ min X.val Y.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

abbrev Cat : PreadditiveCat where
  Obj := Fin 3
  Hom := H
  id := idm
  comp := cmp
  id_comp := by decide
  comp_id := by decide
  comp_assoc := by decide
  zeroMor := zm
  addMor := addm
  negMor := negm
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_neg := by decide
  add_comm := by decide
  comp_add := by decide
  add_comp := by decide
  comp_zero := by decide
  zero_comp := by decide

end OMA.Aux_mo_150535

theorem OMA.solution : type_of% @OMA.S_mo_150535.main := by
  open OMA.S_mo_150535 OMA.Aux_mo_150535 in
  refine ⟨fun C A B D iota kappa => part1 C A B D iota kappa, Cat,
    ⟨1, 1, 1, idm 1, idm 1, ?_⟩, ⟨1, 1, 1, zm 1 1, zm 1 1, ?_, ?_⟩,
    ⟨1, 2, 1, (⟨1, by decide⟩ : H 1 2), (⟨1, by decide⟩ : H 2 1), ?_, ?_⟩,
    ⟨1, 1, 0, idm 1, zm 1 0, idm 1, zm 0 1, ?_⟩⟩
  · unfold IsOrderTwo; decide
  · unfold IsOrderTwo; decide
  · unfold IsExactAt IsOrderTwo IsKernel IsEpi; decide
  · unfold IsShortExact IsMono IsEpi IsKernel IsCokernel; decide
  · unfold IsCompletedSplitting; decide
  · unfold IsCompletedSplitting; decide
