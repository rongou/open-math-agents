import OMAStatements.S_mo_137150

namespace OMA.P_mo_137150

open OMA.S_mo_137150

section GStarProof

variable {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
  [Module (MvPolynomial (Fin n) R) C]

/-! ### Basic linearity of `M.d` and `M.ι` -/

private lemma d_zero (M : GStarModule n R C) : M.d 0 = 0 := by
  have h := M.d_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (M.d 0)).symm)

private lemma d_neg (M : GStarModule n R C) (x : C) : M.d (-x) = -M.d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← M.d_add, neg_add_cancel, d_zero]

private lemma d_sub (M : GStarModule n R C) (x y : C) : M.d (x - y) = M.d x - M.d y := by
  rw [sub_eq_add_neg, M.d_add, d_neg, ← sub_eq_add_neg]

private lemma d_zsmul (M : GStarModule n R C) (z : ℤ) (x : C) : M.d (z • x) = z • M.d x := by
  have h1 : z • x = ((z : MvPolynomial (Fin n) R)) • x := by
    rw [← Int.cast_smul_eq_zsmul (MvPolynomial (Fin n) R)]
  have h2 : z • M.d x = ((z : MvPolynomial (Fin n) R)) • M.d x := by
    rw [← Int.cast_smul_eq_zsmul (MvPolynomial (Fin n) R)]
  rw [h1, M.d_smul, ← h2]

private lemma d_sum {α : Type} (M : GStarModule n R C) (s : Finset α) (f : α → C) :
    M.d (∑ i ∈ s, f i) = ∑ i ∈ s, M.d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, M.d_add, ih, Finset.sum_insert ha]

private lemma ι_zero (M : GStarModule n R C) (a : Fin n) : M.ι a 0 = 0 := by
  have h := M.ι_add a 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (M.ι a 0)).symm)

private lemma ι_neg (M : GStarModule n R C) (a : Fin n) (x : C) : M.ι a (-x) = -M.ι a x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← M.ι_add, neg_add_cancel, ι_zero]

private lemma ι_sub (M : GStarModule n R C) (a : Fin n) (x y : C) :
    M.ι a (x - y) = M.ι a x - M.ι a y := by
  rw [sub_eq_add_neg, M.ι_add, ι_neg, ← sub_eq_add_neg]

private lemma ι_zsmul (M : GStarModule n R C) (a : Fin n) (z : ℤ) (x : C) :
    M.ι a (z • x) = z • M.ι a x := by
  have h1 : z • x = ((z : MvPolynomial (Fin n) R)) • x := by
    rw [← Int.cast_smul_eq_zsmul (MvPolynomial (Fin n) R)]
  have h2 : z • M.ι a x = ((z : MvPolynomial (Fin n) R)) • M.ι a x := by
    rw [← Int.cast_smul_eq_zsmul (MvPolynomial (Fin n) R)]
  rw [h1, M.ι_smul, ← h2]

private lemma ι_sum {α : Type} (M : GStarModule n R C) (a : Fin n) (s : Finset α) (f : α → C) :
    M.ι a (∑ i ∈ s, f i) = ∑ i ∈ s, M.ι a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ι_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, M.ι_add, ih, Finset.sum_insert hb]

private lemma ι_swap (M : GStarModule n R C) (a b : Fin n) (x : C) :
    M.ι a (M.ι b x) = - M.ι b (M.ι a x) :=
  eq_neg_of_add_eq_zero_left (M.ι_anticomm a b x)

/-! ### Part 1: Exact square of the Cartan differential -/

private lemma sum_X_ι_ι_zero (M : GStarModule n R C) (x : C) :
    (∑ a : Fin n, ∑ b : Fin n,
      (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)) = 0 := by
  have hsplit : ∀ k : ℕ, (hk : k ≤ n) →
      (∑ a : Fin n, if a.1 < k then
        ∑ b : Fin n, if b.1 < k then
          (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
        else 0
      else 0) = 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let c : Fin n := ⟨k, by omega⟩
      have houter :
          (∑ a : Fin n, if a.1 < k + 1 then
            ∑ b : Fin n, if b.1 < k + 1 then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0
          else 0) =
          (∑ a : Fin n, if a.1 < k then
            ∑ b : Fin n, if b.1 < k + 1 then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0
          else 0) +
          (∑ b : Fin n, if b.1 < k + 1 then
            (MvPolynomial.X c * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι c (M.ι b x)
          else 0) := by
        have hstep : ∀ a : Fin n,
            (if a.1 < k + 1 then
              ∑ b : Fin n, if b.1 < k + 1 then
                (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
              else 0
            else 0) =
            (if a.1 < k then
              ∑ b : Fin n, if b.1 < k + 1 then
                (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
              else 0
            else 0) +
            (if a = c then
              ∑ b : Fin n, if b.1 < k + 1 then
                (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
              else 0
            else 0) := by
          intro a
          by_cases hlt : a.1 < k
          · have hne : a ≠ c := by intro h; subst h; exact Nat.lt_irrefl k hlt
            simp [hlt, Nat.lt_succ_of_lt hlt, hne]
          · by_cases heq : a = c
            · subst heq
              simp [c]
            · have hnot : ¬ a.1 < k + 1 := by
                intro h
                apply heq
                exact Fin.ext (by dsimp [c]; omega)
              simp [hlt, heq, hnot]
        rw [Finset.sum_congr rfl (fun a _ => hstep a), Finset.sum_add_distrib]
        simp
      have hinner : ∀ a : Fin n,
          (∑ b : Fin n, if b.1 < k + 1 then
            (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
          else 0) =
          (∑ b : Fin n, if b.1 < k then
            (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
          else 0) +
          (MvPolynomial.X a * MvPolynomial.X c : MvPolynomial (Fin n) R) • M.ι a (M.ι c x) := by
        intro a
        have hstep : ∀ b : Fin n,
            (if b.1 < k + 1 then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0) =
            (if b.1 < k then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0) +
            (if b = c then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0) := by
          intro b
          by_cases hlt : b.1 < k
          · have hne : b ≠ c := by intro h; subst h; exact Nat.lt_irrefl k hlt
            simp [hlt, Nat.lt_succ_of_lt hlt, hne]
          · by_cases heq : b = c
            · subst heq
              simp [c]
            · have hnot : ¬ b.1 < k + 1 := by
                intro h
                apply heq
                exact Fin.ext (by dsimp [c]; omega)
              simp [hlt, heq, hnot]
        rw [Finset.sum_congr rfl (fun b _ => hstep b), Finset.sum_add_distrib]
        simp
      rw [houter]
      have hfirst :
          (∑ a : Fin n, if a.1 < k then
            ∑ b : Fin n, if b.1 < k + 1 then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0
          else 0) =
          (∑ a : Fin n, if a.1 < k then
            ∑ b : Fin n, if b.1 < k then
              (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)
            else 0
          else 0) +
          (∑ a : Fin n, if a.1 < k then
            (MvPolynomial.X a * MvPolynomial.X c : MvPolynomial (Fin n) R) • M.ι a (M.ι c x)
          else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases hlt : a.1 < k
        · simp [hlt, hinner a]
        · simp [hlt]
      rw [hfirst, ih (by omega), zero_add, hinner c, M.ι_sq c x, smul_zero, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      by_cases hlt : a.1 < k
      · simp only [hlt, ↓reduceIte]
        rw [mul_comm (MvPolynomial.X c) (MvPolynomial.X a), ← smul_add,
          M.ι_anticomm a c x, smul_zero]
      · simp [hlt]
  have hall := hsplit n le_rfl
  convert hall using 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [if_pos a.2]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [if_pos b.2]

private theorem dCartan_sq (M : GStarModule n R C) (x : C) :
    dCartan M (dCartan M x) =
      - ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieA M a x := by
  unfold dCartan
  rw [d_sub, M.d_sq, zero_sub, d_sum]
  have h1 :
      (∑ a : Fin n, M.d ((MvPolynomial.X a : MvPolynomial (Fin n) R) • M.ι a x)) =
        ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.d (M.ι a x) :=
    Finset.sum_congr rfl (fun a _ => M.d_smul _ _)
  have h2 :
      (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) •
          M.ι a (M.d x - ∑ b : Fin n, (MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι b x)) =
        (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.ι a (M.d x)) -
        (∑ a : Fin n, ∑ b : Fin n,
          (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) • M.ι a (M.ι b x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [ι_sub, ι_sum, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [M.ι_smul, smul_smul]
  rw [h1, h2, sum_X_ι_ι_zero M x, sub_zero, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← smul_add]
  rfl

private theorem dCartan_sq_invariant (M : GStarModule n R C) (x : C)
    (hinv : ∀ a : Fin n, lieTot M a x = 0) :
    dCartan M (dCartan M x) = 0 := by
  rw [dCartan_sq]
  have htot :
      (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieTot M a x) = 0 :=
    Finset.sum_eq_zero (fun a _ => by rw [hinv a, smul_zero])
  have hsplit :
      (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieTot M a x) =
        (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.L_sym a x) +
        (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieA M a x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold lieTot
    rw [smul_add]
  rw [hsplit, M.L_sym_coadj x, zero_add] at htot
  rw [htot, neg_zero]

/-! ### Part 2: Exterior-algebra signs and Kalkman–Mathai–Quillen automorphism -/

private lemma extSign_sq (a : Fin n) (I : Finset (Fin n)) :
    extSign a I * extSign a I = 1 := by
  unfold extSign
  rw [← mul_pow]
  norm_num

private lemma extSign_insert_self (a : Fin n) (I : Finset (Fin n)) :
    extSign a (insert a I) = extSign a I := by
  unfold extSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨hj, hlt⟩
  · rintro ⟨hj, hlt⟩
    exact ⟨Or.inr hj, hlt⟩

private lemma extSign_erase_self (a : Fin n) (I : Finset (Fin n)) :
    extSign a (I.erase a) = extSign a I := by
  unfold extSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hj⟩, hlt⟩
    exact ⟨hj, hlt⟩
  · rintro ⟨hj, hlt⟩
    exact ⟨⟨ne_of_lt hlt, hj⟩, hlt⟩

private lemma extSign_insert_of_lt {a b : Fin n} (hab : a < b) {I : Finset (Fin n)} (ha : a ∉ I) :
    extSign b (insert a I) = - extSign b I := by
  unfold extSign
  have hfilt : (insert a I).filter (fun j => j < b) = insert a (I.filter (fun j => j < b)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hj, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hj, hlt⟩
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hj, hlt⟩
  have hnot : a ∉ I.filter (fun j => j < b) := by
    simp [ha]
  rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

private lemma extSign_insert_of_gt {a b : Fin n} (hba : b < a) (I : Finset (Fin n)) :
    extSign b (insert a I) = extSign b I := by
  unfold extSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hlt⟩
    · exact (lt_asymm hba hlt).elim
    · exact ⟨hj, hlt⟩
  · rintro ⟨hj, hlt⟩
    exact ⟨Or.inr hj, hlt⟩

private lemma extSign_erase_comm {a b : Fin n} (hab : a ≠ b) {I : Finset (Fin n)}
    (ha : a ∈ I) (hb : b ∈ I) :
    extSign a I * extSign b (I.erase a) = - (extSign b I * extSign a (I.erase b)) := by
  let J := (I.erase a).erase b
  have haJ : a ∉ J := by simp [J]
  have hbJ : b ∉ J := by simp [J]
  have hIa : I.erase a = insert b J := by
    ext j
    simp only [J, Finset.mem_insert, Finset.mem_erase]
    by_cases hjb : j = b
    · subst hjb; simp [hab.symm, hb]
    · simp [hjb]
  have hIb : I.erase b = insert a J := by
    ext j
    simp only [J, Finset.mem_insert, Finset.mem_erase]
    by_cases hja : j = a
    · subst hja; simp [hab, ha]
    · simp [hja]
  have hI : I = insert a (insert b J) := by
    rw [← hIa, Finset.insert_erase ha]
  have hI' : I = insert b (insert a J) := by
    rw [← hIb, Finset.insert_erase hb]
  have h1 : extSign a I = extSign a (insert b J) := by rw [hI, extSign_insert_self]
  have h2 : extSign b I = extSign b (insert a J) := by rw [hI', extSign_insert_self]
  rw [hIa, hIb, h1, h2, extSign_insert_self, extSign_insert_self]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [extSign_insert_of_gt hlt J, extSign_insert_of_lt hlt haJ]; ring
  · rw [extSign_insert_of_lt hgt hbJ, extSign_insert_of_gt hgt J]; ring

private lemma extSign_insert_erase_comm {a b : Fin n} (hab : a ≠ b) {I : Finset (Fin n)}
    (ha : a ∉ I) (hb : b ∈ I) :
    extSign a I * extSign b (insert a I) = - (extSign b I * extSign a (I.erase b)) := by
  let J := I.erase b
  have haJ : a ∉ J := by simp [J, ha]
  have hbJ : b ∉ J := by simp [J]
  have hI : I = insert b J := (Finset.insert_erase hb).symm
  have hIa : insert a I = insert a (insert b J) := by rw [hI]
  rw [hIa]
  have h1 : extSign a (I.erase b) = extSign a J := rfl
  rw [h1, hI, extSign_insert_self]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [extSign_insert_of_lt hlt (by simp [haJ, hab]), extSign_insert_of_gt hlt J, extSign_insert_self]
    ring
  · rw [extSign_insert_of_gt hgt (insert b J), extSign_insert_of_lt hgt hbJ, extSign_insert_self]
    ring

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
  rw [← mul_pow]
  norm_num

private lemma neg_one_pow_succ_mul (k : ℕ) :
    ((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ k) = -1 := by
  calc
    (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (-1 : ℤ) := by rw [pow_succ]; ring
    _ = 1 * (-1 : ℤ) := by rw [neg_one_pow_sq]
    _ = -1 := one_mul _

private def kOp (M : GStarModule n R C) (a : Fin n) (ω : Finset (Fin n) → C) :
    Finset (Fin n) → C :=
  wedgeGen M a (contrA M a ω)

private lemma kOp_apply (M : GStarModule n R C) (a : Fin n) (ω : Finset (Fin n) → C)
    (I : Finset (Fin n)) :
    kOp M a ω I =
      if a ∈ I then
        (extSign a I * (-1 : ℤ) ^ (I.erase a).card) • M.ι a (ω (I.erase a))
      else 0 := by
  unfold kOp wedgeGen contrA
  split_ifs with h
  · rw [smul_smul]
  · rfl

private lemma kOp_add (M : GStarModule n R C) (a : Fin n) (ω₁ ω₂ : Finset (Fin n) → C) :
    kOp M a (ω₁ + ω₂) = kOp M a ω₁ + kOp M a ω₂ := by
  funext I
  simp only [Pi.add_apply, kOp_apply]
  split_ifs with h
  · rw [M.ι_add, smul_add]
  · simp

private lemma kOp_zsmul (M : GStarModule n R C) (a : Fin n) (s : ℤ) (ω : Finset (Fin n) → C) :
    kOp M a (s • ω) = s • kOp M a ω := by
  funext I
  simp only [Pi.smul_apply, kOp_apply]
  split_ifs with h
  · rw [ι_zsmul, smul_comm]
  · simp

private lemma kOp_sq (M : GStarModule n R C) (a : Fin n) (ω : Finset (Fin n) → C) :
    kOp M a (kOp M a ω) = 0 := by
  funext I
  simp only [Pi.zero_apply, kOp_apply]
  by_cases h : a ∈ I
  · simp [h, ι_zero]
  · simp [h]

private lemma kOp_comm (M : GStarModule n R C) (a b : Fin n) (ω : Finset (Fin n) → C) :
    kOp M a (kOp M b ω) = kOp M b (kOp M a ω) := by
  by_cases hab : a = b
  · subst hab; rfl
  · funext I
    simp only [kOp_apply]
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · have hb_ea : b ∈ I.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      have ha_eb : a ∈ I.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      simp only [ha, hb, hb_ea, ha_eb, ↓reduceIte]
      rw [ι_zsmul, ι_zsmul, smul_smul, smul_smul]
      have her : (I.erase a).erase b = (I.erase b).erase a := Finset.erase_right_comm
      rw [her, ι_swap M a b]
      have hcard_a : (I.erase a).card = I.card - 1 := Finset.card_erase_of_mem ha
      have hcard_b : (I.erase b).card = I.card - 1 := Finset.card_erase_of_mem hb
      rw [hcard_a, hcard_b, smul_neg, ← neg_smul]
      congr 1
      have hsign := extSign_erase_comm hab ha hb
      calc
        -(extSign a I * (-1 : ℤ) ^ (I.card - 1) *
            (extSign b (I.erase a) * (-1 : ℤ) ^ ((I.erase b).erase a).card))
            = (-(extSign a I * extSign b (I.erase a))) *
                ((-1 : ℤ) ^ (I.card - 1) * (-1 : ℤ) ^ ((I.erase b).erase a).card) := by ring
        _ = (extSign b I * extSign a (I.erase b)) *
                ((-1 : ℤ) ^ (I.card - 1) * (-1 : ℤ) ^ ((I.erase b).erase a).card) := by
              rw [hsign, neg_neg]
        _ = extSign b I * (-1 : ℤ) ^ (I.card - 1) *
              (extSign a (I.erase b) * (-1 : ℤ) ^ ((I.erase b).erase a).card) := by ring
    · have hb_ea : b ∉ I.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      simp [ha, hb, hb_ea, ι_zero]
    · have ha_eb : a ∉ I.erase b := fun h => ha (Finset.mem_of_mem_erase h)
      simp [ha, hb, ha_eb, ι_zero]
    · simp [ha, hb]

private lemma kalkmanStep_eq (M : GStarModule n R C) (a : Fin n) (s : ℤ)
    (ω : Finset (Fin n) → C) :
    kalkmanStep M a s ω = ω + s • kOp M a ω := rfl

private lemma kalkmanStep_inv (M : GStarModule n R C) (a : Fin n) (s : ℤ)
    (ω : Finset (Fin n) → C) :
    kalkmanStep M a s (kalkmanStep M a (-s) ω) = ω := by
  rw [kalkmanStep_eq, kalkmanStep_eq, kOp_add, kOp_zsmul, kOp_sq, smul_zero, add_zero,
    neg_smul, add_assoc, neg_add_cancel, add_zero]

private lemma kalkmanStep_comm (M : GStarModule n R C) (a b : Fin n) (s₁ s₂ : ℤ)
    (ω : Finset (Fin n) → C) :
    kalkmanStep M a s₁ (kalkmanStep M b s₂ ω) =
      kalkmanStep M b s₂ (kalkmanStep M a s₁ ω) := by
  rw [kalkmanStep_eq, kalkmanStep_eq, kalkmanStep_eq, kalkmanStep_eq,
    kOp_add, kOp_add, kOp_zsmul, kOp_zsmul, smul_add, smul_add,
    smul_smul, smul_smul, mul_comm s₁ s₂, kOp_comm M a b]
  abel

private lemma kalkmanFold_inv (M : GStarModule n R C) (s : ℤ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C),
      kalkmanFold M s k hk (kalkmanFold M (-s) k hk ω) = ω
  | 0, _, _ => rfl
  | k + 1, hk, ω => by
      dsimp only [kalkmanFold]
      have hcomm :
          ∀ (j : ℕ) (hj : j ≤ n) (a : Fin n) (η : Finset (Fin n) → C),
            kalkmanFold M s j hj (kalkmanStep M a (-s) η) =
              kalkmanStep M a (-s) (kalkmanFold M s j hj η) := by
        intro j
        induction j with
        | zero => intro _ _ _; rfl
        | succ j ih =>
            intro hj a η
            dsimp only [kalkmanFold]
            rw [ih (by omega) a η, kalkmanStep_comm]
      rw [hcomm k (by omega) ⟨k, by omega⟩, kalkmanFold_inv M s k (by omega) ω,
        kalkmanStep_inv]

private theorem kalkmanMap_inv (M : GStarModule n R C) (ω : Finset (Fin n) → C) :
    kalkmanMap M 1 (kalkmanMap M (-1) ω) = ω ∧
    kalkmanMap M (-1) (kalkmanMap M 1 ω) = ω := by
  refine ⟨kalkmanFold_inv M 1 n le_rfl ω, ?_⟩
  unfold kalkmanMap
  have h := kalkmanFold_inv M (-1) n le_rfl ω
  simpa using h

/-! ### Part 2b: Intertwining `derivTheta` and `horizContr` -/

private lemma derivTheta_add (M : GStarModule n R C) (a : Fin n)
    (ω₁ ω₂ : Finset (Fin n) → C) :
    derivTheta M a (ω₁ + ω₂) = derivTheta M a ω₁ + derivTheta M a ω₂ := by
  funext I
  simp only [Pi.add_apply, derivTheta]
  by_cases h : a ∉ I
  · simp [h, smul_add]
  · simp [h]

private lemma derivTheta_zsmul (M : GStarModule n R C) (a : Fin n) (s : ℤ)
    (ω : Finset (Fin n) → C) :
    derivTheta M a (s • ω) = s • derivTheta M a ω := by
  funext I
  simp only [Pi.smul_apply, derivTheta]
  by_cases h : a ∉ I
  · rw [if_pos h, if_pos h, smul_comm]
  · simp [h]

private lemma derivTheta_kalkmanStep_self (M : GStarModule n R C) (a : Fin n)
    (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanStep M a 1 ω) = kalkmanStep M a 1 (horizContr M a ω) := by
  funext I
  simp only [kalkmanStep_eq, Pi.add_apply, one_smul, derivTheta, kOp_apply, horizContr, contrA]
  by_cases ha : a ∈ I
  · simp only [ha, not_true_eq_false, ↓reduceIte, zero_add]
    have ha_ea : a ∉ I.erase a := Finset.notMem_erase a I
    simp only [ha_ea, not_false_eq_true, ↓reduceIte, Finset.insert_erase ha]
    rw [M.ι_add, ι_zsmul, ι_zsmul, M.ι_sq a, smul_zero, add_zero, smul_smul]
    have hcard : I.card = (I.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
    have hcoeff :
        extSign a I * (-1 : ℤ) ^ (I.erase a).card * extSign a (I.erase a) =
          - ((-1 : ℤ) ^ I.card) := by
      rw [extSign_erase_self, hcard, pow_succ]
      calc
        extSign a I * (-1 : ℤ) ^ (I.erase a).card * extSign a I
            = (extSign a I * extSign a I) * (-1 : ℤ) ^ (I.erase a).card := by ring
        _ = 1 * (-1 : ℤ) ^ (I.erase a).card := by rw [extSign_sq]
        _ = -((-1 : ℤ) ^ (I.erase a).card * (-1 : ℤ)) := by ring
    rw [hcoeff, neg_smul, add_neg_cancel]
  · simp only [ha, not_false_eq_true, ↓reduceIte, add_zero, Finset.mem_insert_self,
      Finset.erase_insert ha]
    rw [smul_add, smul_smul]
    congr 1
    have hcoeff :
        extSign a I * (extSign a (insert a I) * (-1 : ℤ) ^ I.card) = (-1 : ℤ) ^ I.card := by
      rw [extSign_insert_self]
      calc
        extSign a I * (extSign a I * (-1 : ℤ) ^ I.card)
            = (extSign a I * extSign a I) * (-1 : ℤ) ^ I.card := by ring
        _ = 1 * (-1 : ℤ) ^ I.card := by rw [extSign_sq]
        _ = (-1 : ℤ) ^ I.card := one_mul _
    rw [hcoeff]

private lemma derivTheta_kOp_of_ne (M : GStarModule n R C) {a b : Fin n} (hab : a ≠ b)
    (ω : Finset (Fin n) → C) :
    derivTheta M a (kOp M b ω) = kOp M b (derivTheta M a ω) := by
  funext I
  simp only [derivTheta, kOp_apply]
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
  · have hb_ea : a ∈ I.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    simp [ha, hb, hb_ea, ι_zero]
  · simp [ha, hb]
  · have hb_ia : b ∈ insert a I := Finset.mem_insert_of_mem hb
    have ha_eb : a ∉ I.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    simp only [ha, hb, hb_ia, ha_eb, not_false_eq_true, ↓reduceIte]
    rw [ι_zsmul, smul_smul, smul_smul]
    have her : (insert a I).erase b = insert a (I.erase b) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hjb, rfl | hj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hjb, hj⟩
      · rintro (rfl | ⟨hjb, hj⟩)
        · exact ⟨hab, Or.inl rfl⟩
        · exact ⟨hjb, Or.inr hj⟩
    rw [her]
    congr 1
    have hcard : (insert a (I.erase b)).card = (I.erase b).card + 1 :=
      Finset.card_insert_of_notMem ha_eb
    have hsign := extSign_insert_erase_comm hab ha hb
    rw [hcard, pow_succ]
    calc
      extSign a I * (extSign b (insert a I) * ((-1 : ℤ) ^ (I.erase b).card * (-1 : ℤ)))
          = (-(extSign a I * extSign b (insert a I))) * (-1 : ℤ) ^ (I.erase b).card := by ring
      _ = (extSign b I * extSign a (I.erase b)) * (-1 : ℤ) ^ (I.erase b).card := by
            rw [hsign, neg_neg]
      _ = extSign b I * (-1 : ℤ) ^ (I.erase b).card * extSign a (I.erase b) := by ring
  · have hb_ia : b ∉ insert a I := by simp [Ne.symm hab, hb]
    simp [ha, hb, hb_ia]

private lemma contrA_kOp_of_ne (M : GStarModule n R C) {a b : Fin n} (_hab : a ≠ b)
    (ω : Finset (Fin n) → C) :
    contrA M a (kOp M b ω) = kOp M b (contrA M a ω) := by
  funext I
  simp only [contrA, kOp_apply]
  by_cases hb : b ∈ I
  · simp only [hb, ↓reduceIte]
    rw [ι_zsmul, ι_zsmul, smul_smul, smul_smul, ι_swap M a b, smul_neg, ← neg_smul]
    congr 1
    have hcard : I.card = (I.erase b).card + 1 := (Finset.card_erase_add_one hb).symm
    rw [hcard, pow_succ]
    ring
  · simp [hb, ι_zero]

private lemma horizContr_kalkmanStep_of_ne (M : GStarModule n R C) {a b : Fin n} (hab : a ≠ b)
    (ω : Finset (Fin n) → C) :
    horizContr M a (kalkmanStep M b 1 ω) = kalkmanStep M b 1 (horizContr M a ω) := by
  have h1 : derivTheta M a (kalkmanStep M b 1 ω) = kalkmanStep M b 1 (derivTheta M a ω) := by
    rw [kalkmanStep_eq, kalkmanStep_eq, one_smul, one_smul, derivTheta_add,
      derivTheta_kOp_of_ne M hab]
  have h2 : contrA M a (kalkmanStep M b 1 ω) = kalkmanStep M b 1 (contrA M a ω) := by
    funext I
    have hc : contrA M a (ω + kOp M b ω) I = contrA M a ω I + contrA M a (kOp M b ω) I := by
      simp only [contrA, Pi.add_apply, M.ι_add, smul_add]
    rw [kalkmanStep_eq, kalkmanStep_eq, one_smul, one_smul, hc, contrA_kOp_of_ne M hab]
    rfl
  funext I
  have hka : kOp M b (horizContr M a ω) = kOp M b (derivTheta M a ω) + kOp M b (contrA M a ω) :=
    kOp_add M b (derivTheta M a ω) (contrA M a ω)
  have h1I := congrFun h1 I
  have h2I := congrFun h2 I
  simp only [horizContr, kalkmanStep_eq, Pi.add_apply, one_smul] at h1I h2I ⊢
  rw [hka, Pi.add_apply, h1I, h2I]
  abel

private lemma derivTheta_kalkmanStep_of_ne (M : GStarModule n R C) {a b : Fin n} (hab : a ≠ b)
    (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanStep M b 1 ω) = kalkmanStep M b 1 (derivTheta M a ω) := by
  rw [kalkmanStep_eq, kalkmanStep_eq, one_smul, one_smul, derivTheta_add,
    derivTheta_kOp_of_ne M hab]

private lemma derivTheta_kalkmanFold (M : GStarModule n R C) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C),
      derivTheta M a (kalkmanFold M 1 k hk ω) =
        if a.1 < k then
          kalkmanFold M 1 k hk (horizContr M a ω)
        else
          kalkmanFold M 1 k hk (derivTheta M a ω)
  | 0, _, ω => by simp [kalkmanFold]
  | k + 1, hk, ω => by
      dsimp only [kalkmanFold]
      let c : Fin n := ⟨k, by omega⟩
      by_cases hac : a = c
      · subst hac
        have hlt : c.1 < k + 1 := by simp [c]
        have hnlt : ¬ c.1 < k := by simp [c]
        rw [if_pos hlt, derivTheta_kalkmanStep_self]
        have hcomm :
            ∀ (j : ℕ) (hj : j ≤ n), j ≤ k → ∀ η : Finset (Fin n) → C,
              horizContr M c (kalkmanFold M 1 j hj η) =
                kalkmanFold M 1 j hj (horizContr M c η) := by
          intro j
          induction j with
          | zero => intro _ _ _; rfl
          | succ j ih =>
              intro hj hjk η
              dsimp only [kalkmanFold]
              have hne : c ≠ ⟨j, by omega⟩ := by
                intro h
                have hv := congrArg Fin.val h
                dsimp [c] at hv
                omega
              rw [horizContr_kalkmanStep_of_ne M hne, ih (by omega) (by omega) η]
        rw [hcomm k (by omega) le_rfl ω]
      · have hne : a ≠ c := hac
        rw [derivTheta_kalkmanStep_of_ne M hne, derivTheta_kalkmanFold M a k (by omega) ω]
        by_cases hlt : a.1 < k
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        · have hnlt : ¬ a.1 < k + 1 := by
            intro h
            apply hac
            exact Fin.ext (by dsimp [c]; omega)
          rw [if_neg hlt, if_neg hnlt]

private theorem derivTheta_kalkmanMap (M : GStarModule n R C) (a : Fin n)
    (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanMap M 1 ω) = kalkmanMap M 1 (horizContr M a ω) := by
  unfold kalkmanMap
  rw [derivTheta_kalkmanFold M a n le_rfl ω, if_pos a.2]

/-! ### Part 3: Bijection between horizontal Weil elements and `C` -/

private lemma kalkmanFold_empty (M : GStarModule n R C) (s : ℤ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C),
      kalkmanFold M s k hk ω ∅ = ω ∅
  | 0, _, _ => rfl
  | k + 1, hk, ω => by
      dsimp only [kalkmanFold]
      rw [kalkmanStep_eq, Pi.add_apply, Pi.smul_apply, kOp_apply,
        if_neg (Finset.notMem_empty _), smul_zero, add_zero]
      exact kalkmanFold_empty M s k (by omega) ω

private lemma kalkmanMap_empty (M : GStarModule n R C) (s : ℤ) (ω : Finset (Fin n) → C) :
    kalkmanMap M s ω ∅ = ω ∅ :=
  kalkmanFold_empty M s n le_rfl ω

private lemma derivTheta_pureZero (M : GStarModule n R C) (a : Fin n) (x : C) :
    derivTheta M a (pureZero M x) = 0 := by
  funext I
  simp only [Pi.zero_apply, derivTheta, pureZero, Finset.insert_ne_empty, ↓reduceIte, smul_zero, ite_self]

private lemma eq_pureZero_of_derivTheta_zero (M : GStarModule n R C)
    (η : Finset (Fin n) → C) (h : ∀ a : Fin n, derivTheta M a η = 0) :
    η = pureZero M (η ∅) := by
  funext I
  unfold pureZero
  by_cases hI : I = ∅
  · subst hI; simp
  · rw [if_neg hI]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have h0 := congrFun (h a) (I.erase a)
    simp only [Pi.zero_apply, derivTheta, Finset.notMem_erase, not_false_eq_true, ↓reduceIte,
      Finset.insert_erase ha] at h0
    have hmul := congrArg (fun v : C => extSign a (I.erase a) • v) h0
    rw [smul_smul, extSign_sq, one_smul, smul_zero] at hmul
    exact hmul

private theorem horizontal_eq_kalkmanInv_pureZero (M : GStarModule n R C)
    (ω : Finset (Fin n) → C) (hhor : ∀ a : Fin n, horizContr M a ω = 0) :
    kalkmanMap M (-1) (pureZero M (ω ∅)) = ω := by
  have hderiv : ∀ a : Fin n, derivTheta M a (kalkmanMap M 1 ω) = 0 := by
    intro a
    rw [derivTheta_kalkmanMap, hhor a]
    have h0 : ∀ (k : ℕ) (hk : k ≤ n), kalkmanFold M 1 k hk (0 : Finset (Fin n) → C) = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          dsimp only [kalkmanFold]
          rw [ih (by omega), kalkmanStep_eq, one_smul]
          funext I
          simp [kOp_apply, ι_zero]
    exact h0 n le_rfl
  have hpure : kalkmanMap M 1 ω = pureZero M (ω ∅) := by
    rw [← kalkmanMap_empty M 1 ω]
    exact eq_pureZero_of_derivTheta_zero M (kalkmanMap M 1 ω) hderiv
  rw [← hpure, (kalkmanMap_inv M ω).2]

private theorem kalkmanInv_pureZero_horizontal (M : GStarModule n R C) (x : C) :
    (∀ a : Fin n, horizContr M a (kalkmanMap M (-1) (pureZero M x)) = 0) ∧
    kalkmanMap M (-1) (pureZero M x) ∅ = x := by
  refine ⟨?_, ?_⟩
  · intro a
    have h0 : kalkmanMap M 1 (horizContr M a (kalkmanMap M (-1) (pureZero M x))) = 0 := by
      rw [← derivTheta_kalkmanMap, (kalkmanMap_inv M (pureZero M x)).1, derivTheta_pureZero]
    have hinv := congrArg (kalkmanMap M (-1)) h0
    rw [(kalkmanMap_inv M _).2] at hinv
    have hzero : ∀ (k : ℕ) (hk : k ≤ n),
        kalkmanFold M (-1) k hk (0 : Finset (Fin n) → C) = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          dsimp only [kalkmanFold]
          rw [ih (by omega), kalkmanStep_eq]
          funext I
          simp [kOp_apply, ι_zero]
    rw [hinv]
    exact hzero n le_rfl
  · rw [kalkmanMap_empty]
    simp [pureZero]

/-! ### Part 4: Weil–Cartan differential intertwining and preservation of horizontality -/

private lemma derivTheta_anticomm (M : GStarModule n R C) (a b : Fin n)
    (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    derivTheta M a (derivTheta M b ω) I + derivTheta M b (derivTheta M a ω) I = 0 := by
  simp only [derivTheta]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a ∈ I
    · simp [ha]
    · simp [ha]
  · by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · simp [ha, hb]
    · have ha_ib : a ∈ insert b I := Finset.mem_insert_of_mem ha
      simp [ha, hb, ha_ib]
    · have hb_ia : b ∈ insert a I := Finset.mem_insert_of_mem hb
      simp [ha, hb, hb_ia]
    · have hb_ia : b ∉ insert a I := by simp [Ne.symm hab, hb]
      have ha_ib : a ∉ insert b I := by simp [hab, ha]
      simp only [ha, hb, hb_ia, ha_ib, not_false_eq_true, ↓reduceIte]
      rw [smul_smul, smul_smul, Finset.insert_comm a b I, ← add_smul]
      have hsign : extSign a I * extSign b (insert a I) +
          extSign b I * extSign a (insert b I) = 0 := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [extSign_insert_of_lt hlt ha, extSign_insert_of_gt hlt I]
          ring
        · rw [extSign_insert_of_gt hgt I, extSign_insert_of_lt hgt hb]
          ring
      rw [hsign, zero_smul]

private lemma contrA_derivTheta_anticomm (M : GStarModule n R C) (a b : Fin n)
    (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    contrA M a (derivTheta M b ω) I + derivTheta M b (contrA M a ω) I = 0 := by
  simp only [contrA, derivTheta]
  by_cases hb : b ∈ I
  · simp [hb, ι_zero]
  · simp only [hb, not_false_eq_true, ↓reduceIte]
    rw [ι_zsmul, smul_smul, smul_smul, Finset.card_insert_of_notMem hb, pow_succ, ← add_smul]
    have hcoeff :
        (-1 : ℤ) ^ I.card * extSign b I + extSign b I * ((-1 : ℤ) ^ I.card * (-1 : ℤ)) = 0 := by
      ring
    rw [hcoeff, zero_smul]

private lemma horizContr_derivTheta_anticomm (M : GStarModule n R C) (a b : Fin n)
    (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    horizContr M a (derivTheta M b ω) I = - derivTheta M b (horizContr M a ω) I := by
  apply eq_neg_of_add_eq_zero_left
  have h1 := derivTheta_anticomm M a b ω I
  have h2 := contrA_derivTheta_anticomm M a b ω I
  have hsplit : derivTheta M b (horizContr M a ω) I =
      derivTheta M b (derivTheta M a ω) I + derivTheta M b (contrA M a ω) I :=
    congrFun (derivTheta_add M b (derivTheta M a ω) (contrA M a ω)) I
  rw [hsplit]
  unfold horizContr
  calc
    derivTheta M a (derivTheta M b ω) I + contrA M a (derivTheta M b ω) I +
        (derivTheta M b (derivTheta M a ω) I + derivTheta M b (contrA M a ω) I)
        = (derivTheta M a (derivTheta M b ω) I + derivTheta M b (derivTheta M a ω) I) +
          (contrA M a (derivTheta M b ω) I + derivTheta M b (contrA M a ω) I) := by abel
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := add_zero 0

private lemma derivTheta_smul (M : GStarModule n R C) (a : Fin n)
    (p : MvPolynomial (Fin n) R) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    derivTheta M a (fun J => p • ω J) I = p • derivTheta M a ω I := by
  unfold derivTheta
  by_cases h : a ∉ I
  · rw [if_pos h, if_pos h, smul_comm]
  · simp only [h, ↓reduceIte, smul_zero]

private lemma contrA_smul (M : GStarModule n R C) (a : Fin n)
    (p : MvPolynomial (Fin n) R) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    contrA M a (fun J => p • ω J) I = p • contrA M a ω I := by
  unfold contrA
  rw [M.ι_smul, smul_comm]

private lemma horizContr_smul (M : GStarModule n R C) (a : Fin n)
    (p : MvPolynomial (Fin n) R) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    horizContr M a (fun J => p • ω J) I = p • horizContr M a ω I := by
  unfold horizContr
  rw [derivTheta_smul, contrA_smul, smul_add]

private lemma horizContr_sum {α : Type} (M : GStarModule n R C) (a : Fin n)
    (s : Finset α) (f : α → Finset (Fin n) → C) (I : Finset (Fin n)) :
    horizContr M a (fun J => ∑ i ∈ s, f i J) I = ∑ i ∈ s, horizContr M a (f i) I := by
  unfold horizContr derivTheta contrA
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : a ∉ I
    · simp only [h, not_false_eq_true, ↓reduceIte, Finset.smul_sum]
    · simp [h]
  · rw [ι_sum, Finset.smul_sum]

private theorem weil_cartan_intertwining (M : GStarModule n R C)
    (ω : Finset (Fin n) → C) (hhor : ∀ a : Fin n, horizContr M a ω = 0) :
    kalkmanMap M 1 (weilDiff M ω) ∅ = dCartan M (kalkmanMap M 1 ω ∅) ∧
    ((∀ (a : Fin n) (I : Finset (Fin n)), lieA M a (ω I) = 0) →
      ∀ a : Fin n, horizContr M a (weilDiff M ω) = 0) := by
  refine ⟨?_, ?_⟩
  · rw [kalkmanMap_empty, kalkmanMap_empty]
    unfold weilDiff dCartan
    simp only [Finset.card_empty, pow_zero, one_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h0 := congrFun (hhor a) ∅
    simp only [Pi.zero_apply, horizContr, derivTheta, contrA, Finset.notMem_empty,
      not_false_eq_true, ↓reduceIte, Finset.card_empty, pow_zero, one_smul] at h0
    have hsign : extSign a (∅ : Finset (Fin n)) = 1 := by simp [extSign]
    rw [hsign, one_smul] at h0
    have hwa : ω (insert a ∅) = - M.ι a (ω ∅) := eq_neg_of_add_eq_zero_left h0
    simp only [derivTheta, Finset.notMem_empty, not_false_eq_true, ↓reduceIte, hsign, one_smul,
      hwa, smul_neg]
  · intro hlie a
    funext I
    simp only [Pi.zero_apply]
    let dPart : Finset (Fin n) → C := fun J => ((-1 : ℤ) ^ J.card) • M.d (ω J)
    let sumPart : Finset (Fin n) → C :=
      fun J => ∑ b : Fin n, (MvPolynomial.X b : MvPolynomial (Fin n) R) • derivTheta M b ω J
    have hsplit : horizContr M a (weilDiff M ω) I =
        horizContr M a dPart I + horizContr M a sumPart I := by
      have hwe : weilDiff M ω = dPart + sumPart := rfl
      rw [hwe]
      unfold horizContr
      have hd := congrFun (derivTheta_add M a dPart sumPart) I
      have hc : contrA M a (dPart + sumPart) I = contrA M a dPart I + contrA M a sumPart I := by
        simp only [contrA, Pi.add_apply, M.ι_add, smul_add]
      simp only [Pi.add_apply] at hd
      rw [hd, hc]
      abel
    have hsum0 : horizContr M a sumPart I = 0 := by
      change horizContr M a
        (fun J => ∑ b : Fin n, (MvPolynomial.X b : MvPolynomial (Fin n) R) • derivTheta M b ω J) I = 0
      rw [horizContr_sum]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [horizContr_smul, horizContr_derivTheta_anticomm, hhor a]
      have h0 : derivTheta M b (0 : Finset (Fin n) → C) I = 0 := by
        unfold derivTheta
        split_ifs <;> simp
      rw [h0, neg_zero, smul_zero]
    have hd0 : horizContr M a dPart I = 0 := by
      simp only [horizContr, derivTheta, contrA, dPart]
      by_cases ha : a ∈ I
      · simp only [ha, not_true_eq_false, ↓reduceIte, zero_add]
        rw [ι_zsmul, smul_smul, neg_one_pow_sq, one_smul]
        have hhorI := congrFun (hhor a) I
        simp only [Pi.zero_apply, horizContr, derivTheta, contrA, ha, not_true_eq_false,
          ↓reduceIte, zero_add] at hhorI
        have hι0 : M.ι a (ω I) = 0 := by
          have hm := congrArg (fun v : C => ((-1 : ℤ) ^ I.card) • v) hhorI
          rw [smul_smul, neg_one_pow_sq, one_smul, smul_zero] at hm
          exact hm
        have hl := hlie a I
        unfold lieA at hl
        rw [hι0, d_zero, zero_add] at hl
        exact hl
      · simp only [ha, not_false_eq_true, ↓reduceIte]
        rw [smul_smul, ι_zsmul, smul_smul, neg_one_pow_sq, one_smul,
          Finset.card_insert_of_notMem ha]
        have hhorI := congrFun (hhor a) I
        simp only [Pi.zero_apply, horizContr, derivTheta, contrA, ha, not_false_eq_true,
          ↓reduceIte] at hhorI
        have hωins : extSign a I • ω (insert a I) = - (((-1 : ℤ) ^ I.card) • M.ι a (ω I)) :=
          eq_neg_of_add_eq_zero_left hhorI
        have hdmul :
            (extSign a I * (-1 : ℤ) ^ (I.card + 1)) • M.d (ω (insert a I)) =
              ((-1 : ℤ) ^ (I.card + 1)) • M.d (extSign a I • ω (insert a I)) := by
          rw [d_zsmul, smul_smul, mul_comm]
        rw [hdmul, hωins, d_neg, d_zsmul, smul_neg, smul_smul, neg_one_pow_succ_mul,
          neg_smul, one_smul, neg_neg]
        exact hlie a I
    rw [hsplit, hd0, hsum0, add_zero]

end GStarProof

/-! ### Part 5: Noncompact `S¹`-manifold witness -/

private noncomputable def noncompactWitness :
    GStarModule 1 ℤ (MvPolynomial (Fin 1) ℤ) where
  d := fun _ => 0
  ι := fun _ _ => 0
  L_sym := fun _ _ => 0
  d_add := fun _ _ => (add_zero 0).symm
  d_smul := fun _ _ => (smul_zero _).symm
  d_sq := fun _ => rfl
  ι_add := fun _ _ _ => (add_zero 0).symm
  ι_smul := fun _ _ _ => (smul_zero _).symm
  ι_sq := fun _ _ => rfl
  ι_anticomm := fun _ _ _ => add_zero 0
  L_sym_coadj := fun _ => by simp

private lemma noncompactWitness_infinite :
    ∃ f : ℕ → MvPolynomial (Fin 1) ℤ, Function.Injective f := by
  refine ⟨fun k => MvPolynomial.C (k : ℤ), ?_⟩
  intro k₁ k₂ h
  have h0 := congrArg (MvPolynomial.coeff 0) h
  rw [MvPolynomial.coeff_zero_C, MvPolynomial.coeff_zero_C] at h0
  exact Int.ofNat.inj h0

end OMA.P_mo_137150

theorem OMA.solution : type_of% @OMA.S_mo_137150.main :=
  ⟨fun M =>
    ⟨OMA.P_mo_137150.dCartan_sq M,
     OMA.P_mo_137150.dCartan_sq_invariant M,
     OMA.P_mo_137150.kalkmanMap_inv M,
     OMA.P_mo_137150.derivTheta_kalkmanMap M,
     OMA.P_mo_137150.horizontal_eq_kalkmanInv_pureZero M,
     OMA.P_mo_137150.kalkmanInv_pureZero_horizontal M,
     OMA.P_mo_137150.weil_cartan_intertwining M⟩,
   ⟨OMA.P_mo_137150.noncompactWitness, OMA.P_mo_137150.noncompactWitness_infinite⟩⟩
