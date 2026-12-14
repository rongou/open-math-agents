import OMAStatements.S_mo_417221

open OMA.S_mo_417221

namespace OMA.P_mo_417221

open List DyckStep

lemma take_app_le (a r : List DyckStep) (i : ℕ) (h : i ≤ a.length) :
    (a ++ r).take i = a.take i := by
  rw [List.take_append, Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]

lemma take_app_ge (a r : List DyckStep) (i : ℕ) (h : a.length ≤ i) :
    (a ++ r).take i = a ++ r.take (i - a.length) := by
  rw [List.take_append, List.take_of_length_le h]

def IsD (l : List DyckStep) : Prop :=
  l.count U = l.count D ∧ ∀ i, (l.take i).count D ≤ (l.take i).count U

lemma isD_iff (a b : List DyckStep) (x : DyckWord) :
    IsD (a ++ x.toList ++ b) ↔ IsD (a ++ b) := by
  have hx := x.count_U_eq_count_D
  have hx' := x.count_D_le_count_U
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simp only [count_append] at h1 ⊢; omega, fun j => ?_⟩
    rcases le_or_gt j a.length with hj | hj
    · have := h2 j
      rw [List.append_assoc, take_app_le _ _ _ hj] at this
      rwa [take_app_le _ _ _ hj]
    · have := h2 (j + x.toList.length)
      rw [List.append_assoc, take_app_ge _ _ _ (by omega), take_app_ge _ _ _ (by omega)] at this
      rw [take_app_ge _ _ _ hj.le]
      have e : j + x.toList.length - a.length - x.toList.length = j - a.length := by omega
      rw [e] at this
      simp only [count_append] at this ⊢
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨by simp only [count_append] at h1 ⊢; omega, fun i => ?_⟩
    rw [List.append_assoc]
    rcases le_or_gt i a.length with hi | hi
    · have := h2 i
      rw [take_app_le _ _ _ hi] at this
      rwa [take_app_le _ _ _ hi]
    · rw [take_app_ge _ _ _ hi.le]
      rcases le_or_gt (i - a.length) x.toList.length with hk | hk
      · rw [take_app_le _ _ _ hk]
        have := h2 a.length
        rw [take_app_le _ _ _ le_rfl, List.take_of_length_le le_rfl] at this
        have := hx' (i - a.length)
        simp only [count_append]
        omega
      · rw [take_app_ge _ _ _ hk.le]
        have := h2 (i - x.toList.length)
        rw [take_app_ge _ _ _ (by omega)] at this
        have e : i - a.length - x.toList.length = i - x.toList.length - a.length := by omega
        rw [e]
        simp only [count_append] at this ⊢
        omega

lemma exD_iff (l : List DyckStep) : (∃ w : DyckWord, w.toList = l) ↔ IsD l :=
  ⟨fun ⟨w, hw⟩ => hw ▸ ⟨w.count_U_eq_count_D, w.count_D_le_count_U⟩,
   fun h => ⟨⟨l, h.1, h.2⟩, rfl⟩⟩

def mkW (l : List DyckStep) (h : IsD l) : DyckWord := ⟨l, h.1, h.2⟩

abbrev T (n m : ℕ) :=
  {w : DyckWord // w.semilength = n} × Fin (2 * n + 1) × {v : DyckWord // v.semilength = m}

lemma hD {n m : ℕ} (p : Marked n m) : IsD (p.before ++ p.after) :=
  (isD_iff _ _ _).1 ((exD_iff _).1 p.valid)

def toT (n m : ℕ) (p : Marked n m) : T n m :=
  (⟨mkW _ (hD p), by
      have := (mkW _ (hD p)).two_mul_semilength_eq_length
      have h2 : (mkW _ (hD p)).toList.length = 2 * n := by
        simp only [mkW, List.length_append, p.length_outside]
      omega⟩,
   ⟨p.before.length, by have := p.length_outside; omega⟩, p.inside)

def ofT (n m : ℕ) (t : T n m) : Marked n m where
  before := t.1.1.toList.take t.2.1.val
  inside := t.2.2
  after := t.1.1.toList.drop t.2.1.val
  valid := (exD_iff _).2 ((isD_iff _ _ _).2 (by
    rw [List.take_append_drop]; exact (exD_iff _).1 ⟨_, rfl⟩))
  length_outside := by
    rw [← List.length_append, List.take_append_drop,
      ← t.1.1.two_mul_semilength_eq_length, t.1.2]

def eqv (n m : ℕ) : Marked n m ≃ T n m where
  toFun := toT n m
  invFun := ofT n m
  left_inv p := by
    obtain ⟨b, v, a, hv, hl⟩ := p
    simp [toT, ofT, mkW]
  right_inv t := by
    obtain ⟨⟨w, hw⟩, ⟨k, hk⟩, v⟩ := t
    have hlen : w.toList.length = 2 * n := by rw [← w.two_mul_semilength_eq_length, hw]
    simp only [toT, ofT, mkW, List.take_append_drop, List.length_take]
    refine Prod.ext (Subtype.ext rfl) (Prod.ext (Fin.ext ?_) rfl)
    simp only
    omega

end OMA.P_mo_417221

theorem OMA.solution : type_of% @OMA.S_mo_417221.main := by
  intro n m
  rw [Nat.card_congr (OMA.P_mo_417221.eqv n m)]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, DyckWord.card_dyckWord_semilength_eq_catalan,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  ring
