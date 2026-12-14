import OMAReductions.R_oeis_a022558_R1_H2_R1_H1_R1

namespace A22558H1

open OMA.S_oeis_a022558

def ext {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquivLast.symm : Option (Fin n) ≃ Fin (n+1)).permCongr (Equiv.optionCongr τ)

@[simp] lemma ext_last {n : ℕ} (τ : Equiv.Perm (Fin n)) : ext τ (Fin.last n) = Fin.last n := by
  simp [ext, Equiv.permCongr_apply, finSuccEquivLast_last]

@[simp] lemma ext_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ext τ i.castSucc = (τ i).castSucc := by
  simp [ext, Equiv.permCongr_apply, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

lemma ne_last_of {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : p (Fin.last n) = Fin.last n)
    (i : Fin n) : p i.castSucc ≠ Fin.last n := by
  intro h; rw [← hp] at h; exact Fin.castSucc_ne_last i (p.injective h)

lemma ne_last_symm {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : p (Fin.last n) = Fin.last n)
    (i : Fin n) : p.symm i.castSucc ≠ Fin.last n := by
  intro h; rw [Equiv.symm_apply_eq, hp] at h; exact Fin.castSucc_ne_last i h

def restrict {n : ℕ} (p : {p : Equiv.Perm (Fin (n+1)) // p (Fin.last n) = Fin.last n}) :
    Equiv.Perm (Fin n) where
  toFun i := (p.1 i.castSucc).castPred (ne_last_of p.1 p.2 i)
  invFun i := (p.1.symm i.castSucc).castPred (ne_last_symm p.1 p.2 i)
  left_inv i := by simp
  right_inv i := by simp

def E (n : ℕ) : Equiv.Perm (Fin n) ≃ {p : Equiv.Perm (Fin (n+1)) // p (Fin.last n) = Fin.last n} where
  toFun τ := ⟨ext τ, ext_last τ⟩
  invFun p := restrict p
  left_inv τ := by ext i; simp [restrict]
  right_inv p := by
    apply Subtype.ext; ext x
    induction x using Fin.lastCases with
    | last => simp [p.2]
    | cast i => simp [restrict]

/-- Avoidance transfers when the pattern's strict maximum is never at its last entry. -/
lemma avoids_ext_iff {n k : ℕ} (τ : Equiv.Perm (Fin n)) (pat : Fin k → ℕ)
    (hpat : ∀ j : Fin k, (∀ i : Fin k, i ≠ j → pat i < pat j) → ∃ i, j < i) :
    AvoidsPattern (ext τ) pat ↔ AvoidsPattern τ pat := by
  unfold AvoidsPattern
  constructor
  · rintro h ⟨pos, hpos⟩
    apply h
    let pos' : Fin k ↪o Fin (n+1) := OrderEmbedding.ofStrictMono (fun i => (pos i).castSucc)
      (fun a b hab => by simpa using pos.strictMono hab)
    refine ⟨pos', fun i j => ?_⟩
    show ext τ (pos i).castSucc < ext τ (pos j).castSucc ↔ _
    rw [ext_castSucc, ext_castSucc, Fin.castSucc_lt_castSucc_iff]
    exact hpos i j
  · rintro h ⟨pos, hpos⟩
    apply h
    by_cases hl : ∃ j, pos j = Fin.last n
    · exfalso
      obtain ⟨j, hj⟩ := hl
      obtain ⟨i, hi⟩ := hpat j (fun i hij => by
        rw [← hpos, hj, ext_last]
        have hne : pos i ≠ Fin.last n := fun h => hij (pos.injective (h.trans hj.symm))
        obtain ⟨i', hi'⟩ : ∃ i', pos i = i'.castSucc := ⟨(pos i).castPred hne, by simp⟩
        rw [hi', ext_castSucc]; exact Fin.castSucc_lt_last _)
      have := pos.strictMono hi
      rw [hj] at this
      exact absurd this (not_lt.2 (Fin.le_last _))
    · push Not at hl
      let pos' : Fin k ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun i => (pos i).castPred (hl i)) (fun a b hab => by
          rw [← Fin.castSucc_lt_castSucc_iff]; simpa using pos.strictMono hab)
      refine ⟨pos', fun i j => ?_⟩
      have := hpos i j
      have e1 : pos i = (pos' i).castSucc := by
        show pos i = ((pos i).castPred (hl i)).castSucc; simp
      have e2 : pos j = (pos' j).castSucc := by
        show pos j = ((pos j).castPred (hl j)).castSucc; simp
      rw [e1, e2, ext_castSucc, ext_castSucc, Fin.castSucc_lt_castSucc_iff] at this
      exact this

lemma incr_ext_iff {n w : ℕ} (τ : Equiv.Perm (Fin n)) (hw : w ≠ n + 1) :
    (w ≤ n + 1 ∧ ∀ i j : Fin (n+1), i < j → j.val < w → ext τ i < ext τ j) ↔
    (w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → τ i < τ j) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hwn : w ≤ n := by omega
    refine ⟨hwn, fun i j hij hjw => ?_⟩
    have := h2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij) (by simpa using hjw)
    rwa [ext_castSucc, ext_castSucc, Fin.castSucc_lt_castSucc_iff] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun i j hij hjw => ?_⟩
    have hj : j ≠ Fin.last n := fun h => by rw [h] at hjw; simp at hjw; omega
    have hi : i ≠ Fin.last n := fun h => by
      rw [h] at hij; exact absurd hij (not_lt.2 (Fin.le_last _))
    have ei : i = (i.castPred hi).castSucc := by simp
    have ej : j = (j.castPred hj).castSucc := by simp
    rw [ei, ej, ext_castSucc, ext_castSucc, Fin.castSucc_lt_castSucc_iff]
    apply h2
    · rw [← Fin.castSucc_lt_castSucc_iff, ← ei, ← ej]; exact hij
    · simpa using hjw

lemma hp1 : ∀ j : Fin 4, (∀ i : Fin 4, i ≠ j → (![2, 1, 4, 3] : Fin 4 → ℕ) i < ![2, 1, 4, 3] j) →
    ∃ i, j < i := by decide
lemma hp2 : ∀ j : Fin 6, (∀ i : Fin 6, i ≠ j → (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) i <
    ![4, 1, 5, 2, 6, 3] j) → ∃ i, j < i := by decide

/-- The identity avoids any pattern with a descent at the start. -/
lemma one_avoids {n k : ℕ} (pat : Fin (k+2) → ℕ) (h : pat 1 < pat 0) :
    AvoidsPattern (1 : Equiv.Perm (Fin n)) pat := by
  rintro ⟨pos, hpos⟩
  have := (hpos 1 0).2 h
  simp only [Equiv.Perm.coe_one, id_eq] at this
  exact absurd (pos.strictMono (show (0 : Fin (k+2)) < 1 from by simp)) (not_lt.2 this.le)

end A22558H1

open A22558H1 in
theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_oeis_a022558_R1_H2_R1_H1_R1.H1]
  intro n w
  by_cases hw : w = n + 1
  · subst hw
    rw [if_pos rfl]
    norm_cast
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨1, one_avoids _ (by decide), one_avoids _ (by decide), le_rfl,
      fun i j hij _ => hij⟩, rfl⟩, ?_⟩
    rintro ⟨⟨p, -, -, -, hinc⟩, -⟩
    have hm : StrictMono p := fun i j hij => hinc i j hij j.2
    have := hm.eq_id
    congr 2
    ext x; simp [this]
  · rw [if_neg hw]
    norm_cast
    symm
    refine Nat.card_congr
      { toFun := fun τ => ⟨⟨ext τ.1, ?_⟩, ext_last _⟩
        invFun := fun p => ⟨restrict ⟨p.1.1, p.2⟩, ?_⟩
        left_inv := fun τ => Subtype.ext ((E n).left_inv τ.1)
        right_inv := fun p => Subtype.ext (Subtype.ext (by
          have := congrArg Subtype.val ((E n).right_inv ⟨p.1.1, p.2⟩); exact this)) }
    · obtain ⟨h1, h2, h3⟩ := τ.2
      exact ⟨(avoids_ext_iff τ.1 _ hp1).2 h1, (avoids_ext_iff τ.1 _ hp2).2 h2,
        (incr_ext_iff τ.1 hw).2 h3⟩
    · have hq : ext (restrict ⟨p.1.1, p.2⟩) = p.1.1 :=
        congrArg Subtype.val ((E n).right_inv ⟨p.1.1, p.2⟩)
      obtain ⟨h1, h2, h3⟩ := p.1.2
      rw [← hq] at h1 h2 h3
      exact ⟨(avoids_ext_iff _ _ hp1).1 h1, (avoids_ext_iff _ _ hp2).1 h2,
        (incr_ext_iff _ hw).1 h3⟩
