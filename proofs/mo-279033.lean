import OMAStatements.S_mo_279033
import Mathlib

open OMA.S_mo_279033

namespace OMA.P_mo_279033

inductive C where
  | pure : Nat → C
  | marked : Nat → Nat → Nat → C

def mul : C → C → C
  | .pure n, .pure m => .pure (n+m)
  | .pure n, .marked l k r => .marked (n+l) k r
  | .marked l k r, .pure n => .marked l k (r+n)
  | .marked l k r, .marked _ k' r' => .marked l (k+k'+1) r'

abbrev H : MonoidStruct where
  Carrier := C
  one := .pure 0
  mul := mul
  mul_assoc := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [mul] <;> omega
  one_mul := by intro x; cases x <;> simp [mul]
  mul_one := by intro x; cases x <;> simp [mul]

def a : C := .marked 0 0 0
def b : C := .pure 1

lemma unit_iff (x : C) : OMA.S_mo_279033.IsUnit H x ↔ x = C.pure 0 := by
  constructor
  · rintro ⟨v,h,_⟩
    change mul x v = C.pure 0 at h
    cases x <;> cases v <;> simp [mul] at h ⊢ <;> omega
  · rintro rfl
    exact ⟨C.pure 0, rfl, rfl⟩

lemma uc : IsUnitCancellative H := by
  intro x y h
  rw [unit_iff]
  change mul x y = x ∨ mul y x = x at h
  rcases h with h|h <;> cases x <;> cases y <;> simp [mul] at h ⊢ <;> omega

lemma atomA : IsAtom H a := by
  refine ⟨by simp [unit_iff, a], ?_⟩
  intro x y h
  rw [unit_iff, unit_iff]
  change C.marked 0 0 0 = mul x y at h
  cases x <;> cases y <;> simp [mul] at h ⊢ <;> omega

lemma atomB : IsAtom H b := by
  refine ⟨by simp [unit_iff, b], ?_⟩
  intro x y h
  rw [unit_iff, unit_iff]
  change C.pure 1 = mul x y at h
  cases x <;> cases y <;> simp [mul] at h ⊢ <;> omega

lemma prod_append (u v : List C) :
    listProd H (u ++ v) = H.mul (listProd H u) (listProd H v) := by
  induction u with
  | nil => exact (H.one_mul _).symm
  | cons z zs ih =>
    rw [List.cons_append, listProd, ih, listProd]
    exact (H.mul_assoc _ _ _).symm

lemma prodB (n : Nat) : listProd H (List.replicate n b) = C.pure n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, listProd, ih]
    simp [H, mul, b, Nat.add_comm]

lemma prodA (n : Nat) : listProd H (List.replicate (n+1) a) = C.marked 0 n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, listProd, ih]
    simp [H, mul, a]

lemma gen (x : C) : ∃ l : List C, (∀ z ∈ l, z = a ∨ z = b) ∧ listProd H l = x := by
  cases x with
  | pure n =>
    refine ⟨List.replicate n b, ?_, prodB n⟩
    intro z hz
    exact Or.inr (List.eq_of_mem_replicate hz)
  | marked l k r =>
    refine ⟨List.replicate l b ++ List.replicate (k+1) a ++ List.replicate r b, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_append] at hz
      rcases hz with (h|h)|h
      · exact Or.inr (List.eq_of_mem_replicate h)
      · exact Or.inl (List.eq_of_mem_replicate h)
      · exact Or.inr (List.eq_of_mem_replicate h)
    · rw [prod_append, prod_append, prodB, prodA, prodB]
      change C.marked (l+0) k (0+r) = _
      simp

lemma unit_left (x y : C) (h : OMA.S_mo_279033.IsUnit H (mul x y)) :
    OMA.S_mo_279033.IsUnit H x := by
  rw [unit_iff] at h ⊢
  cases x <;> cases y <;> simp [mul] at h ⊢ <;> omega

lemma genAtom (z : C) (h : z = a ∨ z = b) : IsAtom H z := by
  rcases h with rfl|rfl
  · exact atomA
  · exact atomB

lemma atom_gen (x : C) (hx : IsAtom H x) : x = a ∨ x = b := by
  obtain ⟨l, hl, hp⟩ := gen x
  cases l with
  | nil =>
    have h : x = C.pure 0 := hp.symm
    exact False.elim (hx.1 ((unit_iff x).2 h))
  | cons z zs =>
    have hz := hl z (by simp)
    cases zs with
    | nil =>
      have hh : z = x := by
        rw [listProd, listProd, H.mul_one] at hp
        exact hp
      exact hh ▸ hz
    | cons w ws =>
      have hh := hx.2 z (listProd H (w::ws)) hp.symm
      rcases hh with h|h
      · exact False.elim ((genAtom z hz).1 h)
      · have hu : OMA.S_mo_279033.IsUnit H w := unit_left w (listProd H ws) h
        exact False.elim ((genAtom w (hl w (by simp))).1 hu)

lemma atomic : IsAtomic H := by
  intro x hx
  obtain ⟨l, hl, hp⟩ := gen x
  have hn : l ≠ [] := by
    intro h
    subst l
    exact hx ((unit_iff x).2 hp.symm)
  refine ⟨l.length, ?_, l, rfl, ?_, hp⟩
  · cases l <;> simp_all
  · exact fun z hz => genAtom z (hl z hz)

lemma finiteAtoms : AtomsFiniteUpToAssociates H := by
  refine ⟨[a,b], ?_⟩
  intro x hx
  refine ⟨x, ?_, H.one, H.one, ⟨H.one, H.one_mul _, H.one_mul _⟩,
    ⟨H.one, H.one_mul _, H.one_mul _⟩, ?_⟩
  · change x ∈ ([a,b] : List C)
    simpa using atom_gen x hx
  · rw [H.one_mul, H.mul_one]

lemma notBF : ¬ IsBF H := by
  intro h
  obtain ⟨_, B, hB⟩ := h (C.marked 0 1 0) (by simp [unit_iff])
  have hf : HasFactorizationOfLength H (C.marked 0 1 0) (B+2) := by
    refine ⟨by omega, [a] ++ List.replicate B b ++ [a], ?_, ?_, ?_⟩
    · change ([a] ++ List.replicate B b ++ [a]).length = B+2
      simp
    · intro z hz
      apply genAtom
      change z ∈ ([a] ++ List.replicate B b ++ [a]) at hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hh|hh)|hh
      · exact Or.inl hh
      · exact Or.inr (List.eq_of_mem_replicate hh)
      · exact Or.inl hh
    · change listProd H ([a] ++ List.replicate B b ++ [a]) = _
      rw [prod_append, prod_append, prodB]
      rfl
  have := hB (B+2) hf
  omega

end OMA.P_mo_279033

theorem OMA.solution : type_of% @OMA.S_mo_279033.main := by
  exact ⟨OMA.P_mo_279033.H, OMA.P_mo_279033.atomic, OMA.P_mo_279033.uc,
    OMA.P_mo_279033.finiteAtoms, OMA.P_mo_279033.notBF⟩
