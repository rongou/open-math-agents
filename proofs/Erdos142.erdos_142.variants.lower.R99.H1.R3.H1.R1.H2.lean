import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R99.H1.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H1.R3.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H1.R3.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R99.H1.R3.H1.R2.H2.lean

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra h
      have he : d = 0 := by omega
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1.H2 := by
  classical
  intro k N t hk hN A cover free
  have cov (n : ℕ) := cover (n % N + 1) (show n % N + 1 ∈ Set.Icc 1 N from
    ⟨by omega, by have := Nat.mod_lt n hN; omega⟩)
  let col (n : ℕ) := (cov n).choose
  let bit (n : ℕ) : ℕ := if 2*n < N then 0 else 1
  have hb (n : ℕ) : bit n ≤ 1 := by unfold bit; split <;> omega
  let c (n : ℕ) : Fin (4*t) := ⟨4*(col n).val + bit n, by
    have := (col n).isLt; have := hb n; omega⟩
  refine ⟨c, ?_⟩
  intro x hx d hd hn
  by_contra! mono
  let r (j : ℕ) := (x+j*d)%N
  have bound (j : ℕ) : r j < N := Nat.mod_lt _ hN
  have eqs (j : ℕ) (hj : j < k) := congrArg Fin.val (mono ⟨j,hj⟩)
  have parts (j : ℕ) (hj : j < k) : col (r j) = col x ∧ bit (r j) = bit x := by
    have e := eqs j hj
    change 4*(col (r j)).val + bit (r j) = 4*(col x).val + bit x at e
    have := hb (r j); have := hb x
    exact ⟨Fin.ext (by omega), by omega⟩
  have mem (j : ℕ) (hj : j < k) : r j + 1 ∈ A (col x) := by
    rw [← (parts j hj).1]
    simpa [col, Nat.mod_eq_of_lt (bound j)] using (cov (r j)).choose_spec
  have step (j : ℕ) (hj : j+1 < k) :
      if 2*d < N then r (j+1) = r j + d else r (j+1) + (N-d) = r j := by
    have hrec : r (j+1) = (r j + d)%N := by
      simp only [r, Nat.succ_mul, Nat.mod_add_mod, Nat.add_assoc]
    have a := (parts j (by omega)).2
    have b := (parts (j+1) hj).2
    have same := a.trans b.symm
    unfold bit at same
    have := bound j
    by_cases h : r j + d < N
    · rw [Nat.mod_eq_of_lt h] at hrec
      split at same <;> split at same <;> split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hrec
      split at same <;> split at same <;> split <;> omega
  apply (apFree_iff (by omega : 1 < k)).mp (free (col x))
  by_cases h : 2*d < N
  · simp [h] at step
    have form (j : ℕ) (hj : j < k) : r j = r 0 + j*d := by
      induction j with
      | zero => simp
      | succ j ih => rw [step j hj, ih (by omega), Nat.succ_mul]; omega
    exact ⟨r 0+1,d,by omega,fun j hj => by have := mem j hj; rw [form j hj] at this; convert this using 1 <;> omega⟩
  · simp [h] at step
    have form (j : ℕ) (hj : j < k) : r (k-1-j) = r (k-1) + j*(N-d) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have e := step (k-1-(j+1)) (by omega)
        rw [show k-1-(j+1)+1 = k-1-j by omega, ih (by omega)] at e
        rw [Nat.succ_mul]; omega
    refine ⟨r (k-1)+1,N-d,by omega,fun j hj => ?_⟩
    have e := mem (k-1-j) (by omega)
    rw [form j hj] at e
    convert e using 1 <;> omega
