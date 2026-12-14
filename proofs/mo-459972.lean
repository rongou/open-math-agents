import OMAStatements.S_mo_459972

namespace GridObstruction

abbrev Side (m : ℕ) := Fin (m + 1)
abbrev Grid (m : ℕ) := Side m × Side m

def forward {m : ℕ} (i : Side m) : Side m :=
  if h : i.val = m then 0 else ⟨i.val + 1, by have := i.isLt; omega⟩

def backward {m : ℕ} (i : Side m) : Side m :=
  if i.val = 0 then Fin.last m else ⟨i.val - 1, by have := i.isLt; omega⟩

def cycle (m : ℕ) : Equiv.Perm (Side m) where
  toFun := forward
  invFun := backward
  left_inv := by
    intro ⟨i, hi⟩
    apply Fin.ext
    by_cases h : i = m
    · subst i
      simp [forward, backward]
    · simp [forward, backward, h]
  right_inv := by
    intro ⟨i, hi⟩
    apply Fin.ext
    by_cases h : i = 0
    · subst i
      simp [forward, backward]
    · have hn : i - 1 ≠ m := by omega
      simp [forward, backward, h, hn, Nat.sub_add_cancel (show 1 ≤ i by omega)]

def rowStep (m : ℕ) : Equiv.Perm (Grid m) := (cycle m).prodCongr (Equiv.refl _)
def colStep (m : ℕ) : Equiv.Perm (Grid m) := (Equiv.refl _).prodCongr (cycle m)

def level {m : ℕ} (i : Grid m) : ℕ := max i.1.val i.2.val

lemma forward_bound {m : ℕ} (i : Side m) : (forward i).val ≤ 1 + i.val := by
  by_cases h : i.val = m <;> simp [forward, h]

lemma row_bound {m : ℕ} (i : Grid m) : level (rowStep m i) ≤ 1 + level i := by
  change max (forward i.1).val i.2.val ≤ 1 + max i.1.val i.2.val
  have := forward_bound i.1
  omega

lemma col_bound {m : ℕ} (i : Grid m) : level (colStep m i) ≤ 1 + level i := by
  change max i.1.val (forward i.2).val ≤ 1 + max i.1.val i.2.val
  have := forward_bound i.2
  omega

lemma one_step {m : ℕ} (i : Grid m) :
    level i ≤ level (rowStep m i) ∨ level i ≤ level (colStep m i) := by
  by_cases h : i.1.val = m
  · right
    change max i.1.val i.2.val ≤ max i.1.val (forward i.2).val
    have := i.2.isLt
    omega
  · left
    change max i.1.val i.2.val ≤ max (forward i.1).val i.2.val
    simp [forward, h]
    omega

lemma corner {m : ℕ} : level ((0, 0) : Grid m) = 0 := by simp [level]

lemma corner_row {m : ℕ} : level ((rowStep m).symm (0, 0)) = m := by
  change max (backward (0 : Side m)).val (0 : Side m).val = m
  simp [backward]

lemma corner_col {m : ℕ} : level ((colStep m).symm (0, 0)) = m := by
  change max (0 : Side m).val (backward (0 : Side m)).val = m
  simp [backward]

section Matrices

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def weight (H : ι → ℕ) (s : Equiv.Perm ι) (i : ι) := 1 + H i - H (s i)

def weighted (p : R) (H : ι → ℕ) (s : Equiv.Perm ι) : Matrix ι ι R :=
  fun i j => if j = s i then p ^ weight H s i else 0

lemma entry (p : R) (H : ι → ℕ) (s t : Equiv.Perm ι) (i j : ι) :
    (weighted p H s * weighted p H t) i j =
      if j = t (s i) then p ^ (weight H s i + weight H t (s i)) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s i)]
  · simp [weighted, mul_ite, pow_add]
  · intro k _ hk
    simp [weighted, hk]
  · simp

lemma vector (p : R) (H : ι → ℕ) (s : Equiv.Perm ι) (a : ι → R) (i : ι) :
    (weighted p H s).mulVec a i = p ^ weight H s i * a (s i) := by
  simp [Matrix.mulVec, dotProduct, weighted, ite_mul]

lemma trans_vector (p : R) (H : ι → ℕ) (s : Equiv.Perm ι) (a : ι → R) (i : ι) :
    (weighted p H s).transpose.mulVec a i = p ^ weight H s (s.symm i) * a (s.symm i) := by
  have he (j : ι) : i = s j ↔ j = s.symm i := by rw [s.eq_symm_apply, eq_comm]
  simp [Matrix.mulVec, dotProduct, weighted, he, ite_mul]

lemma pair_commutes (p : R) (H : ι → ℕ) (s t : Equiv.Perm ι)
    (hs : ∀ i, H (s i) ≤ 1 + H i) (ht : ∀ i, H (t i) ≤ 1 + H i)
    (hc : ∀ i, t (s i) = s (t i)) :
    Commute (weighted p H s) (weighted p H t) := by
  change weighted p H s * weighted p H t = weighted p H t * weighted p H s
  ext i j
  rw [entry, entry, hc i]
  have h : weight H s i + weight H t (s i) = weight H t i + weight H s (t i) := by
    have h₁ := hs i
    have h₂ := ht i
    have h₃ := ht (s i)
    have h₄ := hs (t i)
    unfold weight
    rw [hc i] at h₃ ⊢
    omega
  rw [h]

lemma pair_covers (p : R) (H : ι → ℕ) (s t : Equiv.Perm ι)
    (hl : ∀ i, H i ≤ H (s i) ∨ H i ≤ H (t i)) (v : ι → R) :
    ∃ a b : ι → R, p ^ (1 : ℕ) • v = (weighted p H s).mulVec a + (weighted p H t).mulVec b := by
  let A (i : ι) := if weight H s i ≤ 1 then p ^ (1 - weight H s i) * v i else 0
  let B (i : ι) := if weight H s i ≤ 1 then 0 else p ^ (1 - weight H t i) * v i
  refine ⟨A ∘ s.symm, B ∘ t.symm, ?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, vector, Function.comp_apply,
    Equiv.symm_apply_apply, A, B]
  by_cases h : weight H s i ≤ 1
  · have hpow : weight H s i + (1 - weight H s i) = 1 := by omega
    simp [h, ← mul_assoc, ← pow_add, hpow]
  · have ht : weight H t i ≤ 1 := by
      have hi := hl i
      unfold weight at h ⊢
      omega
    have hpow : weight H t i + (1 - weight H t i) = 1 := by omega
    simp [h, ← mul_assoc, ← pow_add, hpow]

lemma pair_misses [IsDomain R] (p : R) (hp : Irreducible p) (H : ι → ℕ)
    (s t : Equiv.Perm ι) (i : ι) (m : ℕ)
    (hs : weight H s (s.symm i) = m + 1) (ht : weight H t (t.symm i) = m + 1) :
    ¬ ∃ a b : ι → R, p ^ m • (fun _ : ι => (1 : R)) =
      (weighted p H s).transpose.mulVec a + (weighted p H t).transpose.mulVec b := by
  rintro ⟨a, b, hab⟩
  have hv := congrFun hab i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.add_apply, trans_vector, hs, ht,
    pow_succ] at hv
  have hcancel : p ^ m * 1 = p ^ m * (p * (a (s.symm i) + b (t.symm i))) := by
    simpa only [mul_one, mul_add, mul_assoc] using hv
  have hinv := mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) hcancel
  exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hinv.symm⟩)

end Matrices

end GridObstruction

open GridObstruction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := ℤ_[2]
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨f, hf⟩ := h R p hp
  let m := f 1
  let s := rowStep m
  let t := colStep m
  have hc : ∀ i, t (s i) = s (t i) := fun _ => rfl
  have hxs : weight level s (s.symm (0, 0)) = m + 1 := by
    unfold weight
    rw [Equiv.apply_symm_apply]
    simp [s, corner_row, corner, Nat.add_comm]
  have hxt : weight level t (t.symm (0, 0)) = m + 1 := by
    unfold weight
    rw [Equiv.apply_symm_apply]
    simp [t, corner_col, corner, Nat.add_comm]
  exact pair_misses p hp level s t (0, 0) m hxs hxt
    (hf 1 (Grid m) _ _ (pair_commutes p level s t row_bound col_bound hc)
      (pair_covers p level s t one_step) (fun _ => 1))