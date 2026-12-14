import OMAStatements.S_mo_474769

/-!
# Proof of MO-474769: Undecidability of Strictness for Computably Presented Quasi-Categories

Complete formal proof of `OMA.S_mo_474769.main`:
1. Simplicial identities for `Z2Cocycle` and `haltSSet c` via `Fin.succAbove`/`Fin.predAbove`.
2. Full Kan horn filling (`IsKanComplex` and `IsQuasiCategory`) for `haltSSet c` for every
   `c : Nat.Partrec.Code`.
3. Exact equivalences `IsStrict1Category (haltSSet c) <-> ¬ (c.eval 0).Dom` and
   `HasDiscreteHomSpaces (haltSSet c) <-> ¬ (c.eval 0).Dom`.
4. Undecidability via `ComputablePred.halting_problem 0`, plus concrete halting and diverging
   witnesses.
-/

namespace OMA.P_mo_474769

open OMA.S_mo_474769

section FinSimplicial

private theorem succAbove_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1).elim
  · exact (h1 h2).elim
  · rfl

private theorem predAbove_val {n : ℕ} (p : Fin (n + 1)) (i : Fin (n + 2)) :
    (p.predAbove i).val = if i.val ≤ p.val then i.val else i.val - 1 := by
  unfold Fin.predAbove
  split_ifs with h1 h2 h2
  · exfalso; have : p.val < i.val := h1; omega
  · rfl
  · rfl
  · exfalso; have : ¬ p.val < i.val := h1; omega

private theorem succAbove_succAbove_le {n : ℕ} (i j : Fin (n + 2)) (x : Fin (n + 1)) (hij : i ≤ j) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  apply Fin.ext
  simp only [succAbove_val, Fin.val_succ, Fin.val_castSucc]
  have : i.val ≤ j.val := hij
  split_ifs <;> omega

private theorem predAbove_predAbove_le {n : ℕ} (i j : Fin (n + 1)) (x : Fin (n + 3)) (hij : i ≤ j) :
    i.predAbove (j.succ.predAbove x) = j.predAbove (i.castSucc.predAbove x) := by
  apply Fin.ext
  simp only [predAbove_val, Fin.val_succ, Fin.val_castSucc]
  have : i.val ≤ j.val := hij
  split_ifs <;> omega

private theorem predAbove_succAbove_lt {n : ℕ} (i j : Fin (n + 2)) (x : Fin (n + 2))
    (hij : i < j) :
    j.predAbove (i.castSucc.succAbove x) =
      (⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩ : Fin (n + 2)).succAbove
        ((⟨j.val - 1, by have := j.isLt; have : i.val < j.val := hij; omega⟩ : Fin (n + 1)).predAbove x) := by
  apply Fin.ext
  simp only [predAbove_val, succAbove_val, Fin.val_castSucc]
  have : i.val < j.val := hij
  split_ifs <;> omega

private theorem predAbove_succAbove_left {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 1)) :
    j.predAbove (j.castSucc.succAbove x) = x := by
  apply Fin.ext
  simp only [predAbove_val, succAbove_val, Fin.val_castSucc]
  split_ifs <;> omega

private theorem predAbove_succAbove_right {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 1)) :
    j.predAbove (j.succ.succAbove x) = x := by
  apply Fin.ext
  simp only [predAbove_val, succAbove_val, Fin.val_succ]
  split_ifs <;> omega

private theorem predAbove_succAbove_gt {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (x : Fin (n + 2)) (hji : j.val + 1 < i.val) :
    j.predAbove (i.succAbove x) =
      (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 2)).succAbove
        ((⟨j.val, by have := i.isLt; omega⟩ : Fin (n + 1)).predAbove x) := by
  apply Fin.ext
  simp only [predAbove_val, succAbove_val]
  split_ifs <;> omega

end FinSimplicial

section Z2CocycleAndHaltSSet

private theorem Z2Cocycle.ext {n : ℕ} {z₁ z₂ : Z2Cocycle n}
    (h : ∀ i j k, z₁.val i j k = z₂.val i j k) : z₁ = z₂ := by
  cases z₁; cases z₂
  congr 1
  funext i j k
  exact h i j k

private def Z2Cocycle.zero (n : ℕ) : Z2Cocycle n where
  val _ _ _ := false
  norm _ _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := rfl

private theorem Z2Cocycle.eq_zero_of_isZero {n : ℕ} {z : Z2Cocycle n} (hz : z.isZero) :
    z = Z2Cocycle.zero n :=
  Z2Cocycle.ext fun i j k => hz i j k

private theorem Z2Cocycle.face_zero {n : ℕ} (m : Fin (n + 2)) :
    (Z2Cocycle.zero (n + 1)).face m = Z2Cocycle.zero n :=
  Z2Cocycle.ext fun _ _ _ => rfl

private theorem Z2Cocycle.degen_zero {n : ℕ} (m : Fin (n + 1)) :
    (Z2Cocycle.zero n).degen m = Z2Cocycle.zero (n + 1) :=
  Z2Cocycle.ext fun _ _ _ => rfl

private theorem IsLeastHalt.unique {c : Nat.Partrec.Code} {t₁ t₂ : ℕ}
    (h₁ : IsLeastHalt c t₁) (h₂ : IsLeastHalt c t₂) : t₁ = t₂ := by
  rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have := h₂.2 t₁ hlt
    rw [h₁.1] at this
    cases this
  · exact heq
  · have := h₁.2 t₂ hgt
    rw [h₂.1] at this
    cases this

private def toCocycle {c : Nat.Partrec.Code} {n : ℕ} : HaltSimplex c n → Z2Cocycle n
  | .trivial => Z2Cocycle.zero n
  | .nontrivial _ _ z _ => z

private def ofCocycle {c : Nat.Partrec.Code} {n : ℕ} (t : ℕ) (ht : IsLeastHalt c t)
    (z : Z2Cocycle n) : HaltSimplex c n :=
  if h0 : z.isZero then .trivial else .nontrivial t ht z h0

private theorem toCocycle_ofCocycle {c : Nat.Partrec.Code} {n : ℕ} (t : ℕ) (ht : IsLeastHalt c t)
    (z : Z2Cocycle n) : toCocycle (ofCocycle t ht z) = z := by
  unfold ofCocycle
  split_ifs with h0
  · exact (Z2Cocycle.eq_zero_of_isZero h0).symm
  · rfl

private theorem toCocycle_haltFace (c : Nat.Partrec.Code) (n : ℕ) (m : Fin (n + 2))
    (x : HaltSimplex c (n + 1)) :
    toCocycle (haltFace c n m x) = (toCocycle x).face m := by
  cases x with
  | trivial => exact (Z2Cocycle.face_zero m).symm
  | nontrivial t ht z hz =>
    unfold haltFace
    dsimp only
    split_ifs with h0
    · exact (Z2Cocycle.eq_zero_of_isZero h0).symm
    · rfl

private theorem toCocycle_haltDegen (c : Nat.Partrec.Code) (n : ℕ) (m : Fin (n + 1))
    (x : HaltSimplex c n) :
    toCocycle (haltDegen c n m x) = (toCocycle x).degen m := by
  cases x with
  | trivial => exact (Z2Cocycle.degen_zero m).symm
  | nontrivial t ht z hz =>
    unfold haltDegen
    dsimp only
    split_ifs with h0
    · exact (Z2Cocycle.eq_zero_of_isZero h0).symm
    · rfl

private theorem HaltSimplex.ext_of_toCocycle {c : Nat.Partrec.Code} {n : ℕ}
    {x y : HaltSimplex c n} (h : toCocycle x = toCocycle y) : x = y := by
  cases x with
  | trivial =>
    cases y with
    | trivial => rfl
    | nontrivial t₂ ht₂ z₂ hz₂ =>
      exfalso
      apply hz₂
      intro i j k
      have := congrArg (fun u : Z2Cocycle n => u.val i j k) h
      exact this.symm
  | nontrivial t₁ ht₁ z₁ hz₁ =>
    cases y with
    | trivial =>
      exfalso
      apply hz₁
      intro i j k
      exact congrArg (fun u : Z2Cocycle n => u.val i j k) h
    | nontrivial t₂ ht₂ z₂ hz₂ =>
      have ht : t₁ = t₂ := IsLeastHalt.unique ht₁ ht₂
      subst ht
      have hz : z₁ = z₂ := h
      subst hz
      rfl

private def haltSSet (c : Nat.Partrec.Code) : SSet where
  obj := HaltSimplex c
  face := haltFace c
  degen := haltDegen c
  face_face n i j x hij := by
    apply HaltSimplex.ext_of_toCocycle
    rw [toCocycle_haltFace, toCocycle_haltFace, toCocycle_haltFace, toCocycle_haltFace]
    apply Z2Cocycle.ext
    intro a b d
    change (toCocycle x).val (j.succ.succAbove (i.succAbove a))
        (j.succ.succAbove (i.succAbove b)) (j.succ.succAbove (i.succAbove d)) =
      (toCocycle x).val (i.castSucc.succAbove (j.succAbove a))
        (i.castSucc.succAbove (j.succAbove b)) (i.castSucc.succAbove (j.succAbove d))
    rw [succAbove_succAbove_le i j a hij, succAbove_succAbove_le i j b hij,
      succAbove_succAbove_le i j d hij]
  degen_degen n i j x hij := by
    apply HaltSimplex.ext_of_toCocycle
    rw [toCocycle_haltDegen, toCocycle_haltDegen, toCocycle_haltDegen, toCocycle_haltDegen]
    apply Z2Cocycle.ext
    intro a b d
    change (toCocycle x).val (i.predAbove (j.succ.predAbove a))
        (i.predAbove (j.succ.predAbove b)) (i.predAbove (j.succ.predAbove d)) =
      (toCocycle x).val (j.predAbove (i.castSucc.predAbove a))
        (j.predAbove (i.castSucc.predAbove b)) (j.predAbove (i.castSucc.predAbove d))
    rw [predAbove_predAbove_le i j a hij, predAbove_predAbove_le i j b hij,
      predAbove_predAbove_le i j d hij]
  face_degen_lt n i j x hij := by
    apply HaltSimplex.ext_of_toCocycle
    rw [toCocycle_haltFace, toCocycle_haltDegen, toCocycle_haltDegen, toCocycle_haltFace]
    apply Z2Cocycle.ext
    intro a b d
    change (toCocycle x).val (j.predAbove (i.castSucc.succAbove a))
        (j.predAbove (i.castSucc.succAbove b)) (j.predAbove (i.castSucc.succAbove d)) = _
    rw [predAbove_succAbove_lt i j a hij, predAbove_succAbove_lt i j b hij,
      predAbove_succAbove_lt i j d hij]
    rfl
  face_degen_eq_left n j x := by
    apply HaltSimplex.ext_of_toCocycle
    rw [toCocycle_haltFace, toCocycle_haltDegen]
    apply Z2Cocycle.ext
    intro a b d
    change (toCocycle x).val (j.predAbove (j.castSucc.succAbove a))
        (j.predAbove (j.castSucc.succAbove b)) (j.predAbove (j.castSucc.succAbove d)) =
      (toCocycle x).val a b d
    rw [predAbove_succAbove_left, predAbove_succAbove_left, predAbove_succAbove_left]
  face_degen_eq_right n j x := by
    apply HaltSimplex.ext_of_toCocycle
    rw [toCocycle_haltFace, toCocycle_haltDegen]
    apply Z2Cocycle.ext
    intro a b d
    change (toCocycle x).val (j.predAbove (j.succ.succAbove a))
        (j.predAbove (j.succ.succAbove b)) (j.predAbove (j.succ.succAbove d)) =
      (toCocycle x).val a b d
    rw [predAbove_succAbove_right, predAbove_succAbove_right, predAbove_succAbove_right]
  face_degen_gt n i j x hji := by
    apply HaltSimplex.ext_of_toCocycle
    rw [toCocycle_haltFace, toCocycle_haltDegen, toCocycle_haltDegen, toCocycle_haltFace]
    apply Z2Cocycle.ext
    intro a b d
    change (toCocycle x).val (j.predAbove (i.succAbove a))
        (j.predAbove (i.succAbove b)) (j.predAbove (i.succAbove d)) = _
    rw [predAbove_succAbove_gt i j a hji, predAbove_succAbove_gt i j b hji,
      predAbove_succAbove_gt i j d hji]
    rfl

end Z2CocycleAndHaltSSet

section KanFilling

private theorem succAbove_surj_of_ne {n : ℕ} (r x : Fin (n + 1)) (h : x ≠ r) :
    ∃ x' : Fin n, r.succAbove x' = x := by
  by_cases hlt : x.val < r.val
  · refine ⟨⟨x.val, by have := r.isLt; omega⟩, ?_⟩
    apply Fin.ext
    rw [succAbove_val]
    simp [hlt]
  · have hgt : r.val < x.val := by
      have : x.val ≠ r.val := fun heq => h (Fin.ext heq)
      omega
    refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, ?_⟩
    apply Fin.ext
    rw [succAbove_val]
    have hnot : ¬ (x.val - 1 < r.val) := by omega
    simp only [hnot, ↓reduceIte]
    omega

private theorem exists_avoid_four {m : ℕ} (hm : 5 ≤ m) (k a b d : Fin m) :
    ∃ r : Fin m, r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ d := by
  by_contra hall
  push Not at hall
  have hsub : ∀ r : Fin m, r.val = k.val ∨ r.val = a.val ∨ r.val = b.val ∨ r.val = d.val := by
    intro r
    by_cases h1 : r = k
    · exact Or.inl (congrArg Fin.val h1)
    by_cases h2 : r = a
    · exact Or.inr (Or.inl (congrArg Fin.val h2))
    by_cases h3 : r = b
    · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h3)))
    exact Or.inr (Or.inr (Or.inr (congrArg Fin.val (hall r h1 h2 h3))))
  have h0 := hsub ⟨0, by omega⟩
  have h1 := hsub ⟨1, by omega⟩
  have h2 := hsub ⟨2, by omega⟩
  have h3 := hsub ⟨3, by omega⟩
  have h4 := hsub ⟨4, by omega⟩
  dsimp only at h0 h1 h2 h3 h4
  omega

private theorem exists_avoid_five {m : ℕ} (hm : 6 ≤ m) (k a b d e : Fin m) :
    ∃ r : Fin m, r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ d ∧ r ≠ e := by
  by_contra hall
  push Not at hall
  have hsub : ∀ r : Fin m,
      r.val = k.val ∨ r.val = a.val ∨ r.val = b.val ∨ r.val = d.val ∨ r.val = e.val := by
    intro r
    by_cases h1 : r = k
    · exact Or.inl (congrArg Fin.val h1)
    by_cases h2 : r = a
    · exact Or.inr (Or.inl (congrArg Fin.val h2))
    by_cases h3 : r = b
    · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h3)))
    by_cases h4 : r = d
    · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Fin.val h4))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Fin.val (hall r h1 h2 h3 h4)))))
  have h0 := hsub ⟨0, by omega⟩
  have h1 := hsub ⟨1, by omega⟩
  have h2 := hsub ⟨2, by omega⟩
  have h3 := hsub ⟨3, by omega⟩
  have h4 := hsub ⟨4, by omega⟩
  have h5 := hsub ⟨5, by omega⟩
  dsimp only at h0 h1 h2 h3 h4 h5
  omega

private theorem z2_kan_fill (n : ℕ) (k : Fin (n + 3))
    (horn : ∀ j : Fin (n + 3), j ≠ k → Z2Cocycle (n + 1))
    (hcompat : ∀ (i j : Fin (n + 2)) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
      i ≤ j → (horn j.succ hj).face i = (horn i.castSucc hi).face j) :
    ∃ τ : Z2Cocycle (n + 2), ∀ (j : Fin (n + 3)) (hj : j ≠ k), τ.face j = horn j hj := by
  match n with
  | 0 =>
    refine ⟨Z2Cocycle.zero 2, fun j hj => ?_⟩
    apply Z2Cocycle.ext
    intro a b d
    have hnot : ¬ (a < b ∧ b < d) := by omega
    rw [(Z2Cocycle.zero 2).face j |>.norm a b d hnot, (horn j hj).norm a b d hnot]
  | 1 =>
    let s0 : Bool := if h0 : (0 : Fin 4) ≠ k then (horn 0 h0).val 0 1 2 else false
    let s1 : Bool := if h1 : (1 : Fin 4) ≠ k then (horn 1 h1).val 0 1 2 else false
    let s2 : Bool := if h2 : (2 : Fin 4) ≠ k then (horn 2 h2).val 0 1 2 else false
    let s3 : Bool := if h3 : (3 : Fin 4) ≠ k then (horn 3 h3).val 0 1 2 else false
    let fval : Fin 4 → Bool := fun m =>
      if hm : m = k then xor (xor s0 s1) (xor s2 s3)
      else (horn m hm).val 0 1 2
    have hsum : xor (xor (fval 0) (fval 1)) (xor (fval 2) (fval 3)) = false := by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
        rcases k with ⟨kv, hkv⟩
        have : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp
      rcases hk with rfl | rfl | rfl | rfl
      · have h0 : fval 0 = xor (xor false s1) (xor s2 s3) := by simp [fval, s0]
        have h1 : fval 1 = s1 := by simp [fval, s1]
        have h2 : fval 2 = s2 := by simp [fval, s2]
        have h3 : fval 3 = s3 := by simp [fval, s3]
        rw [h0, h1, h2, h3]
        cases s1 <;> cases s2 <;> cases s3 <;> rfl
      · have h0 : fval 0 = s0 := by simp [fval, s0]
        have h1 : fval 1 = xor (xor s0 false) (xor s2 s3) := by simp [fval, s1]
        have h2 : fval 2 = s2 := by simp [fval, s2]
        have h3 : fval 3 = s3 := by simp [fval, s3]
        rw [h0, h1, h2, h3]
        cases s0 <;> cases s2 <;> cases s3 <;> rfl
      · have h0 : fval 0 = s0 := by simp [fval, s0]
        have h1 : fval 1 = s1 := by simp [fval, s1]
        have h2 : fval 2 = xor (xor s0 s1) (xor false s3) := by simp [fval, s2]
        have h3 : fval 3 = s3 := by simp [fval, s3]
        rw [h0, h1, h2, h3]
        cases s0 <;> cases s1 <;> cases s3 <;> rfl
      · have h0 : fval 0 = s0 := by simp [fval, s0]
        have h1 : fval 1 = s1 := by simp [fval, s1]
        have h2 : fval 2 = s2 := by simp [fval, s2]
        have h3 : fval 3 = xor (xor s0 s1) (xor s2 false) := by simp [fval, s3]
        rw [h0, h1, h2, h3]
        cases s0 <;> cases s1 <;> cases s2 <;> rfl
    let τval : Fin 4 → Fin 4 → Fin 4 → Bool := fun a b d =>
      if a.val = 1 ∧ b.val = 2 ∧ d.val = 3 then fval 0
      else if a.val = 0 ∧ b.val = 2 ∧ d.val = 3 then fval 1
      else if a.val = 0 ∧ b.val = 1 ∧ d.val = 3 then fval 2
      else if a.val = 0 ∧ b.val = 1 ∧ d.val = 2 then fval 3
      else false
    let hτ : Z2Cocycle 3 := {
      val := τval
      norm := fun a b d hnot => by
        dsimp only [τval]
        split_ifs with h1 h2 h3 h4
        · exact (hnot ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩).elim
        · exact (hnot ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩).elim
        · exact (hnot ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩).elim
        · exact (hnot ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩).elim
        · rfl
      cocycle := fun a b d e h1 h2 h3 => by
        have h1' : a.val < b.val := h1
        have h2' : b.val < d.val := h2
        have h3' : d.val < e.val := h3
        have he' : e.val < 4 := e.isLt
        have ha : a = 0 := Fin.ext (by change a.val = 0; omega)
        have hb : b = 1 := Fin.ext (by change b.val = 1; omega)
        have hd : d = 2 := Fin.ext (by change d.val = 2; omega)
        have he : e = 3 := Fin.ext (by change e.val = 3; omega)
        subst ha; subst hb; subst hd; subst he
        simpa [τval] using hsum
    }
    refine ⟨hτ, fun j hj => ?_⟩
    apply Z2Cocycle.ext
    intro a b d
    by_cases hlt : a < b ∧ b < d
    · have h1' : a.val < b.val := hlt.1
      have h2' : b.val < d.val := hlt.2
      have hd' : d.val < 3 := d.isLt
      have ha : a = 0 := Fin.ext (by change a.val = 0; omega)
      have hb : b = 1 := Fin.ext (by change b.val = 1; omega)
      have hd : d = 2 := Fin.ext (by change d.val = 2; omega)
      subst ha; subst hb; subst hd
      rcases j with ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ => simp [Z2Cocycle.face, hτ, τval, fval, Fin.succAbove]; exact dif_neg hj
      | 1, _ => simp [Z2Cocycle.face, hτ, τval, fval, Fin.succAbove]; exact dif_neg hj
      | 2, _ => simp [Z2Cocycle.face, hτ, τval, fval, Fin.succAbove]; exact dif_neg hj
      | 3, _ => simp [Z2Cocycle.face, hτ, τval, fval, Fin.succAbove]; exact dif_neg hj
    · rw [(hτ.face j).norm a b d hlt, (horn j hj).norm a b d hlt]
  | m + 2 =>
    -- Dimension m + 4 >= 4 (at least 5 vertices in Fin (m + 5))
    have hcompat_eval :
        ∀ (r₁ r₂ : Fin (m + 5)) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
          (a₁ b₁ d₁ a₂ b₂ d₂ : Fin (m + 4)),
          r₁.succAbove a₁ = r₂.succAbove a₂ →
          r₁.succAbove b₁ = r₂.succAbove b₂ →
          r₁.succAbove d₁ = r₂.succAbove d₂ →
          (horn r₁ hr₁).val a₁ b₁ d₁ = (horn r₂ hr₂).val a₂ b₂ d₂ := by
      intro r₁ r₂ hr₁ hr₂ a₁ b₁ d₁ a₂ b₂ d₂ ha hb hd
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · let i : Fin (m + 4) := ⟨r₁.val, by have := r₂.isLt; have : r₁.val < r₂.val := hlt; omega⟩
        let j : Fin (m + 4) := ⟨r₂.val - 1, by have := r₂.isLt; have : r₁.val < r₂.val := hlt; omega⟩
        have hi_eq : i.castSucc = r₁ := Fin.ext rfl
        have hj_eq : j.succ = r₂ := Fin.ext (by
          change r₂.val - 1 + 1 = r₂.val; have : r₁.val < r₂.val := hlt; omega)
        have hij : i ≤ j := by
          change r₁.val ≤ r₂.val - 1; have : r₁.val < r₂.val := hlt; omega
        have hcomp := hcompat i j (hi_eq.symm ▸ hr₁) (hj_eq.symm ▸ hr₂) hij
        have hstep_ne : ∀ (x₁ x₂ : Fin (m + 4)),
            r₁.succAbove x₁ = r₂.succAbove x₂ → x₁ ≠ j := by
          intro x₁ x₂ hx hxj
          have h2 : r₂.succAbove x₂ = r₂ := by
            rw [← hx, hxj, ← hi_eq]
            apply Fin.ext; simp only [succAbove_val, Fin.val_castSucc]
            have hi_v : i.val = r₁.val := rfl
            have hj_v : j.val = r₂.val - 1 := rfl
            have : r₁.val < r₂.val := hlt; split_ifs <;> omega
          exact Fin.succAbove_ne r₂ x₂ h2
        have ha_ne : a₁ ≠ j := hstep_ne a₁ a₂ ha
        have hb_ne : b₁ ≠ j := hstep_ne b₁ b₂ hb
        have hd_ne : d₁ ≠ j := hstep_ne d₁ d₂ hd
        rcases succAbove_surj_of_ne j a₁ ha_ne with ⟨a₀, ha₀⟩
        rcases succAbove_surj_of_ne j b₁ hb_ne with ⟨b₀, hb₀⟩
        rcases succAbove_surj_of_ne j d₁ hd_ne with ⟨d₀, hd₀⟩
        have ha₂ : i.succAbove a₀ = a₂ := by
          apply Fin.succAbove_right_injective (p := r₂)
          rw [← hj_eq, succAbove_succAbove_le i j a₀ hij, ha₀, hi_eq, ha, hj_eq]
        have hb₂ : i.succAbove b₀ = b₂ := by
          apply Fin.succAbove_right_injective (p := r₂)
          rw [← hj_eq, succAbove_succAbove_le i j b₀ hij, hb₀, hi_eq, hb, hj_eq]
        have hd₂ : i.succAbove d₀ = d₂ := by
          apply Fin.succAbove_right_injective (p := r₂)
          rw [← hj_eq, succAbove_succAbove_le i j d₀ hij, hd₀, hi_eq, hd, hj_eq]
        have heval := congrArg (fun z : Z2Cocycle (m + 2) => z.val a₀ b₀ d₀) hcomp
        change (horn j.succ _).val (i.succAbove a₀) (i.succAbove b₀) (i.succAbove d₀) =
          (horn i.castSucc _).val (j.succAbove a₀) (j.succAbove b₀) (j.succAbove d₀) at heval
        rw [ha₂, hb₂, hd₂, ha₀, hb₀, hd₀] at heval
        have hhorn_congr : ∀ {x y : Fin (m + 5)} (hxy : x = y) (hx : x ≠ k) (hy : y ≠ k),
            horn x hx = horn y hy := by
          intro x y hxy hx hy; subst hxy; rfl
        rw [hhorn_congr hi_eq _ hr₁, hhorn_congr hj_eq _ hr₂] at heval
        exact heval.symm
      · subst heq
        have ha' := Fin.succAbove_right_injective ha
        have hb' := Fin.succAbove_right_injective hb
        have hd' := Fin.succAbove_right_injective hd
        subst ha'; subst hb'; subst hd'
        rfl
      · let i : Fin (m + 4) := ⟨r₂.val, by have := r₁.isLt; have : r₂.val < r₁.val := hgt; omega⟩
        let j : Fin (m + 4) := ⟨r₁.val - 1, by have := r₁.isLt; have : r₂.val < r₁.val := hgt; omega⟩
        have hi_eq : i.castSucc = r₂ := Fin.ext rfl
        have hj_eq : j.succ = r₁ := Fin.ext (by
          change r₁.val - 1 + 1 = r₁.val; have : r₂.val < r₁.val := hgt; omega)
        have hij : i ≤ j := by
          change r₂.val ≤ r₁.val - 1; have : r₂.val < r₁.val := hgt; omega
        have hcomp := hcompat i j (hi_eq.symm ▸ hr₂) (hj_eq.symm ▸ hr₁) hij
        have hstep_ne : ∀ (x₁ x₂ : Fin (m + 4)),
            r₁.succAbove x₁ = r₂.succAbove x₂ → x₂ ≠ j := by
          intro x₁ x₂ hx hxj
          have h2 : r₁.succAbove x₁ = r₁ := by
            rw [hx, hxj, ← hi_eq]
            apply Fin.ext; simp only [succAbove_val, Fin.val_castSucc]
            have hi_v : i.val = r₂.val := rfl
            have hj_v : j.val = r₁.val - 1 := rfl
            have : r₂.val < r₁.val := hgt; split_ifs <;> omega
          exact Fin.succAbove_ne r₁ x₁ h2
        have ha_ne : a₂ ≠ j := hstep_ne a₁ a₂ ha
        have hb_ne : b₂ ≠ j := hstep_ne b₁ b₂ hb
        have hd_ne : d₂ ≠ j := hstep_ne d₁ d₂ hd
        rcases succAbove_surj_of_ne j a₂ ha_ne with ⟨a₀, ha₀⟩
        rcases succAbove_surj_of_ne j b₂ hb_ne with ⟨b₀, hb₀⟩
        rcases succAbove_surj_of_ne j d₂ hd_ne with ⟨d₀, hd₀⟩
        have ha₁ : i.succAbove a₀ = a₁ := by
          apply Fin.succAbove_right_injective (p := r₁)
          rw [← hj_eq, succAbove_succAbove_le i j a₀ hij, ha₀, hi_eq, ← ha, hj_eq]
        have hb₁ : i.succAbove b₀ = b₁ := by
          apply Fin.succAbove_right_injective (p := r₁)
          rw [← hj_eq, succAbove_succAbove_le i j b₀ hij, hb₀, hi_eq, ← hb, hj_eq]
        have hd₁ : i.succAbove d₀ = d₁ := by
          apply Fin.succAbove_right_injective (p := r₁)
          rw [← hj_eq, succAbove_succAbove_le i j d₀ hij, hd₀, hi_eq, ← hd, hj_eq]
        have heval := congrArg (fun z : Z2Cocycle (m + 2) => z.val a₀ b₀ d₀) hcomp
        change (horn j.succ _).val (i.succAbove a₀) (i.succAbove b₀) (i.succAbove d₀) =
          (horn i.castSucc _).val (j.succAbove a₀) (j.succAbove b₀) (j.succAbove d₀) at heval
        rw [ha₁, hb₁, hd₁, ha₀, hb₀, hd₀] at heval
        have hhorn_congr : ∀ {x y : Fin (m + 5)} (hxy : x = y) (hx : x ≠ k) (hy : y ≠ k),
            horn x hx = horn y hy := by
          intro x y hxy hx hy; subst hxy; rfl
        rw [hhorn_congr hi_eq _ hr₂, hhorn_congr hj_eq _ hr₁] at heval
        exact heval
    -- Define τval using any witness r ≠ k avoiding {a, b, d}
    let pick (a b d : Fin (m + 5)) :=
      Classical.choose (exists_avoid_four (by omega : 5 ≤ m + 5) k a b d)
    have hpick (a b d : Fin (m + 5)) :
        pick a b d ≠ k ∧ pick a b d ≠ a ∧ pick a b d ≠ b ∧ pick a b d ≠ d :=
      Classical.choose_spec (exists_avoid_four (by omega : 5 ≤ m + 5) k a b d)
    let τval : Fin (m + 5) → Fin (m + 5) → Fin (m + 5) → Bool := fun a b d =>
      let r := pick a b d
      have hr := hpick a b d
      let a' := Classical.choose (succAbove_surj_of_ne r a hr.2.1.symm)
      let b' := Classical.choose (succAbove_surj_of_ne r b hr.2.2.1.symm)
      let d' := Classical.choose (succAbove_surj_of_ne r d hr.2.2.2.symm)
      (horn r hr.1).val a' b' d'
    have hτval_eq :
        ∀ (r : Fin (m + 5)) (hr : r ≠ k) (a' b' d' : Fin (m + 4)),
          τval (r.succAbove a') (r.succAbove b') (r.succAbove d') =
            (horn r hr).val a' b' d' := by
      intro r hr a' b' d'
      dsimp only [τval]
      have hp := hpick (r.succAbove a') (r.succAbove b') (r.succAbove d')
      apply hcompat_eval
      · exact Classical.choose_spec (succAbove_surj_of_ne _ _ hp.2.1.symm)
      · exact Classical.choose_spec (succAbove_surj_of_ne _ _ hp.2.2.1.symm)
      · exact Classical.choose_spec (succAbove_surj_of_ne _ _ hp.2.2.2.symm)
    have hτ_norm : ∀ a b d, ¬ (a < b ∧ b < d) → τval a b d = false := by
      intro a b d hnot
      let r := pick a b d
      have hr : r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ d := hpick a b d
      rcases succAbove_surj_of_ne r a hr.2.1.symm with ⟨a', ha'⟩
      rcases succAbove_surj_of_ne r b hr.2.2.1.symm with ⟨b', hb'⟩
      rcases succAbove_surj_of_ne r d hr.2.2.2.symm with ⟨d', hd'⟩
      rw [← ha', ← hb', ← hd', hτval_eq r hr.1 a' b' d']
      apply (horn r hr.1).norm
      intro ⟨h1, h2⟩
      apply hnot
      rw [← ha', ← hb', ← hd']
      exact ⟨(Fin.succAbove_lt_succAbove_iff (p := r)).mpr h1,
             (Fin.succAbove_lt_succAbove_iff (p := r)).mpr h2⟩
    have hτ_cocycle_of_avoid :
        ∀ (a b d e : Fin (m + 5)), a < b → b < d → d < e →
          (∃ r : Fin (m + 5), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ d ∧ r ≠ e) →
          xor (xor (τval b d e) (τval a d e)) (xor (τval a b e) (τval a b d)) = false := by
      intro a b d e h1 h2 h3 ⟨r, hrk, hra, hrb, hrd, hre⟩
      rcases succAbove_surj_of_ne r a hra.symm with ⟨a', ha'⟩
      rcases succAbove_surj_of_ne r b hrb.symm with ⟨b', hb'⟩
      rcases succAbove_surj_of_ne r d hrd.symm with ⟨d', hd'⟩
      rcases succAbove_surj_of_ne r e hre.symm with ⟨e', he'⟩
      rw [← ha', ← hb', ← hd', ← he',
        hτval_eq r hrk b' d' e', hτval_eq r hrk a' d' e',
        hτval_eq r hrk a' b' e', hτval_eq r hrk a' b' d']
      apply (horn r hrk).cocycle
      · exact (Fin.succAbove_lt_succAbove_iff (p := r)).mp (ha'.symm ▸ hb'.symm ▸ h1)
      · exact (Fin.succAbove_lt_succAbove_iff (p := r)).mp (hb'.symm ▸ hd'.symm ▸ h2)
      · exact (Fin.succAbove_lt_succAbove_iff (p := r)).mp (hd'.symm ▸ he'.symm ▸ h3)
    have hτ_cocycle :
        ∀ (a b d e : Fin (m + 5)), a < b → b < d → d < e →
          xor (xor (τval b d e) (τval a d e)) (xor (τval a b e) (τval a b d)) = false := by
      intro a b d e h1 h2 h3
      by_cases hbig : 6 ≤ m + 5
      · exact hτ_cocycle_of_avoid a b d e h1 h2 h3 (exists_avoid_five hbig k a b d e)
      · -- m = 0, so m + 5 = 5
        by_cases hmem : k = a ∨ k = b ∨ k = d ∨ k = e
        · -- Then there exists a 5th element r not in {a, b, d, e}, hence r ≠ k!
          have hex : ∃ r : Fin (m + 5), r ≠ a ∧ r ≠ b ∧ r ≠ d ∧ r ≠ e := by
            have := exists_avoid_four (by omega : 5 ≤ m + 5) a b d e
            exact this
          rcases hex with ⟨r, hra, hrb, hrd, hre⟩
          have hrk : r ≠ k := by
            rcases hmem with rfl | rfl | rfl | rfl <;> assumption
          exact hτ_cocycle_of_avoid a b d e h1 h2 h3 ⟨r, hrk, hra, hrb, hrd, hre⟩
        · push Not at hmem
          rcases hmem with ⟨hka, hkb, hkd, hke⟩
          -- All 4 of a, b, d, e are ≠ k, so we have 4 cocycle equations on faces a, b, d, e!
          -- For any x < y < z < w with some r ≠ k avoiding {x, y, z, w}, cocycle holds.
          -- Specifically, {k, b, d, e} avoids a ≠ k; {k, a, d, e} avoids b ≠ k;
          -- {k, a, b, e} avoids d ≠ k; {k, a, b, d} avoids e ≠ k!
          have hsym : ∀ (x y z w : Fin (m + 5)),
              x < y → y < z → z < w →
              (∃ r : Fin (m + 5), r ≠ k ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ r ≠ w) →
              xor (xor (τval y z w) (τval x z w)) (xor (τval x y w) (τval x y z)) = false :=
            hτ_cocycle_of_avoid
          have hxor1 : ∀ {p q r s : Bool}, xor (xor p q) (xor r s) = false → p = xor (xor q r) s := by
            decide
          have hxor2 : ∀ {p q r s : Bool}, xor (xor p q) (xor r s) = false → q = xor (xor p r) s := by
            decide
          have hxor3 : ∀ {p q r s : Bool}, xor (xor p q) (xor r s) = false → r = xor (xor p q) s := by
            decide
          have hxor4 : ∀ {p q r s : Bool}, xor (xor p q) (xor r s) = false → s = xor (xor p q) r := by
            decide
          have hcancel : ∀ (y1 y2 y3 y4 y5 y6 : Bool),
              xor (xor (xor (xor y1 y2) y3) (xor (xor y1 y4) y5))
                  (xor (xor (xor y2 y4) y6) (xor (xor y3 y5) y6)) = false := by
            decide
          -- Case split on the position of k relative to a < b < d < e
          by_cases hk1 : k < a
          · have e1 := hsym k b d e (lt_trans hk1 h1) h2 h3 ⟨a, hka.symm, hk1.ne', h1.ne, (lt_trans h1 h2).ne, (lt_trans (lt_trans h1 h2) h3).ne⟩
            have e2 := hsym k a d e hk1 (lt_trans h1 h2) h3 ⟨b, hkb.symm, (lt_trans hk1 h1).ne', h1.ne', h2.ne, (lt_trans h2 h3).ne⟩
            have e3 := hsym k a b e hk1 h1 (lt_trans h2 h3) ⟨d, hkd.symm, (lt_trans (lt_trans hk1 h1) h2).ne', (lt_trans h1 h2).ne', h2.ne', h3.ne⟩
            have e4 := hsym k a b d hk1 h1 h2 ⟨e, hke.symm, (lt_trans (lt_trans (lt_trans hk1 h1) h2) h3).ne', (lt_trans (lt_trans h1 h2) h3).ne', (lt_trans h2 h3).ne', h3.ne'⟩
            rw [hxor1 e1, hxor1 e2, hxor1 e3, hxor1 e4]
            exact hcancel _ _ _ _ _ _
          · have ha_k : a < k := lt_of_le_of_ne (not_lt.mp hk1) hka.symm
            by_cases hk2 : k < b
            · have e1 := hsym k b d e hk2 h2 h3 ⟨a, hka.symm, ha_k.ne, h1.ne, (lt_trans h1 h2).ne, (lt_trans (lt_trans h1 h2) h3).ne⟩
              have e2 := hsym a k d e ha_k (lt_trans hk2 h2) h3 ⟨b, hkb.symm, h1.ne', hk2.ne', h2.ne, (lt_trans h2 h3).ne⟩
              have e3 := hsym a k b e ha_k hk2 (lt_trans h2 h3) ⟨d, hkd.symm, (lt_trans h1 h2).ne', (lt_trans hk2 h2).ne', h2.ne', h3.ne⟩
              have e4 := hsym a k b d ha_k hk2 h2 ⟨e, hke.symm, (lt_trans (lt_trans h1 h2) h3).ne', (lt_trans (lt_trans hk2 h2) h3).ne', (lt_trans h2 h3).ne', h3.ne'⟩
              rw [hxor1 e1, hxor2 e2, hxor2 e3, hxor2 e4]
              exact hcancel _ _ _ _ _ _
            · have hb_k : b < k := lt_of_le_of_ne (not_lt.mp hk2) hkb.symm
              by_cases hk3 : k < d
              · have e1 := hsym b k d e hb_k hk3 h3 ⟨a, hka.symm, h1.ne, ha_k.ne, (lt_trans h1 h2).ne, (lt_trans (lt_trans h1 h2) h3).ne⟩
                have e2 := hsym a k d e ha_k hk3 h3 ⟨b, hkb.symm, h1.ne', hb_k.ne, h2.ne, (lt_trans h2 h3).ne⟩
                have e3 := hsym a b k e h1 hb_k (lt_trans hk3 h3) ⟨d, hkd.symm, (lt_trans h1 h2).ne', h2.ne', hk3.ne', h3.ne⟩
                have e4 := hsym a b k d h1 hb_k hk3 ⟨e, hke.symm, (lt_trans (lt_trans h1 h2) h3).ne', (lt_trans h2 h3).ne', (lt_trans hk3 h3).ne', h3.ne'⟩
                rw [hxor2 e1, hxor2 e2, hxor3 e3, hxor3 e4]
                exact hcancel _ _ _ _ _ _
              · have hd_k : d < k := lt_of_le_of_ne (not_lt.mp hk3) hkd.symm
                by_cases hk4 : k < e
                · have e1 := hsym b d k e h2 hd_k hk4 ⟨a, hka.symm, h1.ne, (lt_trans h1 h2).ne, ha_k.ne, (lt_trans (lt_trans h1 h2) h3).ne⟩
                  have e2 := hsym a d k e (lt_trans h1 h2) hd_k hk4 ⟨b, hkb.symm, h1.ne', h2.ne, hb_k.ne, (lt_trans h2 h3).ne⟩
                  have e3 := hsym a b k e h1 hb_k hk4 ⟨d, hkd.symm, (lt_trans h1 h2).ne', h2.ne', hd_k.ne, h3.ne⟩
                  have e4 := hsym a b d k h1 h2 hd_k ⟨e, hke.symm, (lt_trans (lt_trans h1 h2) h3).ne', (lt_trans h2 h3).ne', h3.ne', hk4.ne'⟩
                  rw [hxor3 e1, hxor3 e2, hxor3 e3, hxor4 e4]
                  exact hcancel _ _ _ _ _ _
                · have he_k : e < k := lt_of_le_of_ne (not_lt.mp hk4) hke.symm
                  have e1 := hsym b d e k h2 h3 he_k ⟨a, hka.symm, h1.ne, (lt_trans h1 h2).ne, (lt_trans (lt_trans h1 h2) h3).ne, ha_k.ne⟩
                  have e2 := hsym a d e k (lt_trans h1 h2) h3 he_k ⟨b, hkb.symm, h1.ne', h2.ne, (lt_trans h2 h3).ne, hb_k.ne⟩
                  have e3 := hsym a b e k h1 (lt_trans h2 h3) he_k ⟨d, hkd.symm, (lt_trans h1 h2).ne', h2.ne', h3.ne, hd_k.ne⟩
                  have e4 := hsym a b d k h1 h2 hd_k ⟨e, hke.symm, (lt_trans (lt_trans h1 h2) h3).ne', (lt_trans h2 h3).ne', h3.ne', he_k.ne⟩
                  rw [hxor4 e1, hxor4 e2, hxor4 e3, hxor4 e4]
                  exact hcancel _ _ _ _ _ _
    let τ : Z2Cocycle (m + 4) := {
      val := τval
      norm := hτ_norm
      cocycle := hτ_cocycle
    }
    refine ⟨τ, fun j hj => ?_⟩
    apply Z2Cocycle.ext
    intro a b d
    exact hτval_eq j hj a b d

private theorem haltSSet_isKan (c : Nat.Partrec.Code) : IsKanComplex (haltSSet c) := by
  intro n k horn hcompat
  by_cases hex : ∃ t, IsLeastHalt c t
  · rcases hex with ⟨t, ht⟩
    let zhorn : ∀ j : Fin (n + 3), j ≠ k → Z2Cocycle (n + 1) :=
      fun j hj => toCocycle (horn j hj)
    have hzcompat : ∀ (i j : Fin (n + 2)) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        i ≤ j → (zhorn j.succ hj).face i = (zhorn i.castSucc hi).face j := by
      intro i j hi hj hij
      have hc := hcompat i j hi hj hij
      let x₁ : HaltSimplex c (n + 1) := horn j.succ hj
      let x₂ : HaltSimplex c (n + 1) := horn i.castSucc hi
      have h' : toCocycle (haltFace c n i x₁) =
          toCocycle (haltFace c n j x₂) := congrArg toCocycle hc
      rw [toCocycle_haltFace, toCocycle_haltFace] at h'
      exact h'
    rcases z2_kan_fill n k zhorn hzcompat with ⟨τ, hτ⟩
    refine ⟨ofCocycle t ht τ, fun j hj => ?_⟩
    apply HaltSimplex.ext_of_toCocycle
    change toCocycle (haltFace c (n + 1) j (ofCocycle t ht τ)) = zhorn j hj
    rw [toCocycle_haltFace, toCocycle_ofCocycle]
    exact hτ j hj
  · refine ⟨.trivial, fun j hj => ?_⟩
    cases h : horn j hj with
    | trivial => rfl
    | nontrivial t ht _ _ => exact (hex ⟨t, ht⟩).elim

private theorem haltSSet_isQuasiCategory (c : Nat.Partrec.Code) :
    IsQuasiCategory (haltSSet c) :=
  fun n k _ _ horn hcompat => haltSSet_isKan c n k horn hcompat

end KanFilling

section EquivalencesAndUndecidability

private theorem exists_leastHalt_iff_dom (c : Nat.Partrec.Code) :
    (∃ t, IsLeastHalt c t) ↔ (c.eval 0).Dom := by
  constructor
  · rintro ⟨t, ht⟩
    cases hev : Nat.Partrec.Code.evaln t c 0 with
    | none =>
      have := ht.1
      rw [hev] at this
      cases this
    | some x =>
      have hx : x ∈ c.eval 0 := Nat.Partrec.Code.evaln_sound (by rw [hev]; rfl)
      exact Part.dom_iff_mem.mpr ⟨x, hx⟩
  · intro hdom
    rcases Part.dom_iff_mem.mp hdom with ⟨x, hx⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hx with ⟨k, hk⟩
    have hex : ∃ t, (Nat.Partrec.Code.evaln t c 0).isSome = true := by
      refine ⟨k, ?_⟩
      cases hev : Nat.Partrec.Code.evaln k c 0 with
      | none =>
        rw [hev] at hk
        cases hk
      | some y => rfl
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, fun s hs => ?_⟩
    have hns := Nat.find_min hex hs
    cases hev : Nat.Partrec.Code.evaln s c 0 with
    | none => rfl
    | some y => exact (hns (by rw [hev]; rfl)).elim

private def trueCocycle2 : Z2Cocycle 2 where
  val i j k := decide (i < j ∧ j < k)
  norm i j k h := by simp [h]
  cocycle i j k l h1 h2 h3 := by omega

private theorem trueCocycle2_ne_zero : ¬ trueCocycle2.isZero := by
  intro hz
  have := hz 0 1 2
  simp [trueCocycle2] at this

private theorem haltSSet_strict_iff (c : Nat.Partrec.Code) :
    IsStrict1Category (haltSSet c) ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro hstrict hdom
    rcases (exists_leastHalt_iff_dom c).mpr hdom with ⟨t, ht⟩
    let horn : ∀ j : Fin 3, j ≠ 1 → (haltSSet c).obj 1 := fun _ _ => .trivial
    have hcompat : IsCompatibleHorn (haltSSet c) 0 1 horn := fun _ _ _ _ _ => rfl
    rcases hstrict 0 1 (by decide) (by decide) horn hcompat with ⟨τ, _, huniq⟩
    have htriv : ∀ (j : Fin 3) (hj : j ≠ 1), (haltSSet c).face 1 j .trivial = horn j hj :=
      fun _ _ => rfl
    have hnon : ∀ (j : Fin 3) (hj : j ≠ 1),
        (haltSSet c).face 1 j (.nontrivial t ht trueCocycle2 trueCocycle2_ne_zero) = horn j hj := by
      intro j _
      apply HaltSimplex.ext_of_toCocycle
      change toCocycle (haltFace c 1 j (.nontrivial t ht trueCocycle2 trueCocycle2_ne_zero)) =
        toCocycle .trivial
      rw [toCocycle_haltFace]
      apply Z2Cocycle.ext
      intro a b d
      have hnot : ¬ (a < b ∧ b < d) := by omega
      exact (trueCocycle2.face j).norm a b d hnot
    have heq := (huniq .trivial htriv).trans (huniq _ hnon).symm
    cases heq
  · intro hndom n k _ _ horn _
    have hno : ∀ t, ¬ IsLeastHalt c t := fun t ht =>
      hndom ((exists_leastHalt_iff_dom c).mp ⟨t, ht⟩)
    have hall : ∀ (m : ℕ) (x : HaltSimplex c m), x = .trivial := by
      intro m x
      cases x with
      | trivial => rfl
      | nontrivial t ht _ _ => exact (hno t ht).elim
    refine ⟨.trivial, fun j hj => (hall (n + 1) (horn j hj)).symm, fun τ _ => hall _ τ⟩

private theorem haltSSet_discrete_iff (c : Nat.Partrec.Code) :
    HasDiscreteHomSpaces (haltSSet c) ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro hdisc hdom
    rcases (exists_leastHalt_iff_dom c).mpr hdom with ⟨t, ht⟩
    let α : (haltSSet c).obj 2 := .nontrivial t ht trueCocycle2 trueCocycle2_ne_zero
    have hface_triv : ∀ j : Fin 3, (haltSSet c).face 1 j α = .trivial := by
      intro j
      apply HaltSimplex.ext_of_toCocycle
      change toCocycle (haltFace c 1 j α) = Z2Cocycle.zero 1
      rw [toCocycle_haltFace]
      apply Z2Cocycle.ext
      intro a b d
      have hnot : ¬ (a < b ∧ b < d) := by omega
      exact (trueCocycle2.face j).norm a b d hnot
    rcases hdisc .trivial α (hface_triv 0) (hface_triv 1) (hface_triv 2) with
      ⟨γ, hg0, hg1, hg2, hg3⟩
    have hc := (toCocycle γ).cocycle 0 1 2 3 (by decide) (by decide) (by decide)
    let γ' : HaltSimplex c 3 := γ
    have hv0 : (toCocycle γ').val 1 2 3 = false := by
      have h : (toCocycle (haltFace c 2 0 γ')).val 0 1 2 = false :=
        congrArg (fun u => (toCocycle u).val 0 1 2) hg0
      rw [toCocycle_haltFace] at h
      exact h
    have hv1 : (toCocycle γ').val 0 2 3 = false := by
      have h : (toCocycle (haltFace c 2 1 γ')).val 0 1 2 = false :=
        congrArg (fun u => (toCocycle u).val 0 1 2) hg1
      rw [toCocycle_haltFace] at h
      exact h
    have hv2 : (toCocycle γ').val 0 1 3 = true := by
      have h : (toCocycle (haltFace c 2 2 γ')).val 0 1 2 = true :=
        congrArg (fun u => (toCocycle u).val 0 1 2) hg2
      rw [toCocycle_haltFace] at h
      exact h
    have hv3 : (toCocycle γ').val 0 1 2 = false := by
      have h : (toCocycle (haltFace c 2 3 γ')).val 0 1 2 = false :=
        congrArg (fun u => (toCocycle u).val 0 1 2) hg3
      rw [toCocycle_haltFace] at h
      exact h
    rw [hv0, hv1, hv2, hv3] at hc
    cases hc
  · intro hndom f α _ _ _
    have hno : ∀ t, ¬ IsLeastHalt c t := fun t ht =>
      hndom ((exists_leastHalt_iff_dom c).mp ⟨t, ht⟩)
    have hα : α = .trivial := by
      cases α with
      | trivial => rfl
      | nontrivial t ht _ _ => exact (hno t ht).elim
    have hf : f = .trivial := by
      cases f with
      | trivial => rfl
      | nontrivial t ht _ _ => exact (hno t ht).elim
    subst hα; subst hf
    exact ⟨.trivial, rfl, rfl, rfl, rfl⟩

private theorem not_computable_strict :
    ¬ ComputablePred (fun c => IsStrict1Category (haltSSet c)) := by
  intro hcomp
  have hnot : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    have heq : (fun c : Nat.Partrec.Code => IsStrict1Category (haltSSet c)) =
        (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
      funext fun c => propext (haltSSet_strict_iff c)
    rwa [heq] at hcomp
  have hdom : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    have heq : (fun c : Nat.Partrec.Code => ¬ ¬ (c.eval 0).Dom) =
        (fun c : Nat.Partrec.Code => (c.eval 0).Dom) :=
      funext fun c => propext not_not
    rw [← heq]
    exact hnot.not
  exact ComputablePred.halting_problem 0 hdom

private theorem not_computable_discrete :
    ¬ ComputablePred (fun c => HasDiscreteHomSpaces (haltSSet c)) := by
  intro hcomp
  have hnot : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    have heq : (fun c : Nat.Partrec.Code => HasDiscreteHomSpaces (haltSSet c)) =
        (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
      funext fun c => propext (haltSSet_discrete_iff c)
    rwa [heq] at hcomp
  have hdom : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    have heq : (fun c : Nat.Partrec.Code => ¬ ¬ (c.eval 0).Dom) =
        (fun c : Nat.Partrec.Code => (c.eval 0).Dom) :=
      funext fun c => propext not_not
    rw [← heq]
    exact hnot.not
  exact ComputablePred.halting_problem 0 hdom

private theorem zero_code_halts : (Nat.Partrec.Code.zero.eval 0).Dom := by
  change (Part.some 0).Dom
  trivial

private theorem divergingCode_not_halts : ¬ (divergingCode.eval 0).Dom := by
  intro hdom
  have hstep : ∀ z, (Nat.Partrec.Code.comp .succ .zero).eval z = Part.some 1 := by
    intro z
    change (Part.some 0).bind (fun y => Part.some (y + 1)) = Part.some 1
    simp
  rcases Part.dom_iff_mem.mp hdom with ⟨x, hx⟩
  change x ∈ (Nat.rfind fun n =>
    (fun m => decide (m = 0)) <$> (Nat.Partrec.Code.comp .succ .zero).eval (Nat.pair 0 (n + 0))).map
      (· + 0) at hx
  rw [Part.mem_map_iff] at hx
  rcases hx with ⟨y, hy, _⟩
  have hfn : (fun n => (fun m => decide (m = 0)) <$>
      (Nat.Partrec.Code.comp .succ .zero).eval (Nat.pair 0 (n + 0)) : ℕ →. Bool) =
      (fun _ => Part.some false : ℕ →. Bool) := by
    funext n
    rw [hstep]
    rfl
  let p : ℕ →. Bool := fun _ => Part.some false
  have hy' : y ∈ Nat.rfind p := by
    have : (fun n => (fun m => decide (m = 0)) <$>
        (Nat.Partrec.Code.comp .succ .zero).eval (Nat.pair 0 (n + 0)) : ℕ →. Bool) = p := hfn
    rw [← this]
    exact hy
  have h1 := (Nat.mem_rfind.mp hy').1
  simp [p] at h1

end EquivalencesAndUndecidability

end OMA.P_mo_474769

theorem OMA.solution : type_of% @OMA.S_mo_474769.main := by
  refine ⟨OMA.P_mo_474769.haltSSet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  · intro c
    exact ⟨OMA.P_mo_474769.haltSSet_isKan c, OMA.P_mo_474769.haltSSet_isQuasiCategory c⟩
  · intro c
    exact ⟨OMA.P_mo_474769.haltSSet_strict_iff c, OMA.P_mo_474769.haltSSet_discrete_iff c⟩
  · exact ⟨OMA.P_mo_474769.not_computable_strict, OMA.P_mo_474769.not_computable_discrete⟩
  · exact ⟨fun h => (OMA.P_mo_474769.haltSSet_strict_iff _).mp h OMA.P_mo_474769.zero_code_halts,
           fun h => (OMA.P_mo_474769.haltSSet_discrete_iff _).mp h OMA.P_mo_474769.zero_code_halts⟩
  · exact ⟨(OMA.P_mo_474769.haltSSet_strict_iff _).mpr OMA.P_mo_474769.divergingCode_not_halts,
           (OMA.P_mo_474769.haltSSet_discrete_iff _).mpr OMA.P_mo_474769.divergingCode_not_halts⟩
