import OMAStatements.S_mo_206579
import Mathlib
open OMA.S_mo_206579
private theorem extendD {X Z : Type} (m : Model X Z) (n : ℕ) (s t : Bits) (xs : List X)
    (h : unpack m s n = some (xs,t)) (x : X) (z : Z) (u : Bits)
    (ht : t = m.prior.word z ++ ((m.obs z).word x ++ u)) :
    unpack m s (n+1) = some (x :: xs,(m.post x).word z ++ u) := by
  induction n generalizing s xs with
  | zero => simp [unpack] at h; obtain ⟨rfl,rfl⟩ := h; simp [ht,unpack,Code.undo]
  | succ n ih =>
    cases hp : m.prior.read s with
    | none => simp [unpack,hp] at h
    | some a =>
      obtain ⟨w,b⟩ := a
      cases ho : (m.obs w).read b with
      | none => simp [unpack,hp,ho] at h
      | some a =>
        obtain ⟨y,c⟩ := a
        cases hd : unpack m ((m.post y).word w ++ c) n with
        | none => simp [unpack,hp,ho,hd] at h
        | some a =>
          obtain ⟨ys,v⟩ := a
          simp [unpack,hp,ho,hd] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [unpack]
          simp [hp,ho,ih _ _ hd]

theorem OMA.solution : type_of% @OMA.S_mo_206579.main := by
  intro X Z m xs
  induction xs with
  | nil => intro s o g r h; simp [pack] at h; obtain ⟨rfl,rfl,rfl⟩ := h; simp [unpack]
  | cons x xs ih =>
    intro s o g r h
    cases hq : (m.post x).read s with
    | none => simp [pack,hq] at h
    | some a =>
      obtain ⟨z,t⟩ := a
      cases he : pack m (m.prior.word z ++ ((m.obs z).word x ++ t)) xs with
      | none => simp [pack,hq,he] at h
      | some a =>
        obtain ⟨b,k,j⟩ := a
        simp [pack,hq,he] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨hd,hl⟩ := ih _ _ _ _ he
        have hs := (m.post x).sound _ _ _ hq
        subst s
        constructor
        · exact extendD m _ _ _ _ hd x z t rfl
        · simp at hl ⊢; omega
