import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1

/-!
Reduction `Goormaghtigh.goormaghtigh_conjecture.R1.H3.R3` of the Goormaghtigh equation
`repunit x m = repunit y n` with `4 ≤ m`, `4 ≤ n`, `x ≠ y`.

Unconditionally proves:
1. Symmetry reduces WLOG to `4 ≤ m ≤ n`.
2. Strict monotonicity of `x ↦ repunit x m` eliminates `m = n` (which forces `x = y`),
   yielding `4 ≤ m < n` (hence `5 ≤ n`).
3. Strict monotonicity in both arguments forces `2 ≤ y < x`.
4. Explicit elimination of the known repunit values `y = 2, n = 5` (`31`) and `y = 2, n = 13`
   (`8191`).

Splits the remaining `2 ≤ y < x`, `4 ≤ m < n` frontier by parity of `(m, n)`:
- `H1`: Both `m` and `n` are odd (`5 ≤ m < n`).
- `H2`: At least one of `m`, `n` is even (`Even m ∨ Even n`, `4 ≤ m < n`).
-/

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H3.R3 of step Goormaghtigh.goormaghtigh_conjecture.R1.H3
-- Credit: @danwahl

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3

private lemma repunit_strictMono_len {y m n : ℕ} (hy : 1 ≤ y) (hmn : m < n) :
    Goormaghtigh.repunit y m < Goormaghtigh.repunit y n := by
  have hsub : Finset.range m ⊆ Finset.range n := Finset.range_mono (le_of_lt hmn)
  have hsplit := Finset.sum_sdiff (f := fun i => y ^ i) hsub
  have hm_mem : m ∈ Finset.range n \ Finset.range m := by simp [hmn]
  have hpos : 0 < ∑ i ∈ Finset.range n \ Finset.range m, y ^ i :=
    lt_of_lt_of_le (pow_pos (by omega) m)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm_mem)
  simp only [Goormaghtigh.repunit]
  omega

private lemma repunit_strictMono_base {x y m : ℕ} (hm : 2 ≤ m) (hxy : x < y) :
    Goormaghtigh.repunit x m < Goormaghtigh.repunit y m := by
  simp only [Goormaghtigh.repunit]
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.pow_le_pow_left (le_of_lt hxy) i
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hxy⟩

private lemma repunit_mono_base {x y m : ℕ} (hxy : x ≤ y) :
    Goormaghtigh.repunit x m ≤ Goormaghtigh.repunit y m := by
  simp only [Goormaghtigh.repunit]
  exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left hxy i

private lemma repunit_two_five : Goormaghtigh.repunit 2 5 = 31 := by decide

private lemma repunit_two_thirteen : Goormaghtigh.repunit 2 13 = 8191 := by decide

/-- Both digit counts odd: `2 ≤ y < x`, `5 ≤ m < n`, `Odd m`, `Odd n`, excluding
`(y, n) = (2, 5)` and `(2, 13)`. -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ y → y < x → 5 ≤ m → m < n → Odd m → Odd n →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    Goormaghtigh.repunit x m = 31 ∨ Goormaghtigh.repunit x m = 8191

/-- At least one digit count even: `2 ≤ y < x`, `4 ≤ m < n`, `Even m ∨ Even n`, excluding
`(y, n) = (2, 5)` and `(2, 13)`. -/
def H2 : Prop :=
  ∀ x y m n : ℕ, 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    Goormaghtigh.repunit x m = 31 ∨ Goormaghtigh.repunit x m = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H3 := by
  intro h1 h2
  have hordered : ∀ x y m n : ℕ, 2 ≤ x → 2 ≤ y → x ≠ y → 4 ≤ m → m ≤ n →
      Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
      Goormaghtigh.repunit x m = 31 ∨ Goormaghtigh.repunit x m = 8191 := by
    intro x y m n hx hy hxy hm hmn heq
    have hlt_mn : m < n := by
      by_contra hnot
      have hmeq : m = n := by omega
      subst hmeq
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact absurd heq (ne_of_lt (repunit_strictMono_base (by omega) hlt))
      · exact absurd heq.symm (ne_of_lt (repunit_strictMono_base (by omega) hgt))
    have hyx : y < x := by
      by_contra hle
      push Not at hle
      have h1' := repunit_mono_base (m := m) hle
      have h2' := repunit_strictMono_len (by omega : 1 ≤ y) hlt_mn
      omega
    by_cases h25 : y = 2 ∧ n = 5
    · rcases h25 with ⟨rfl, rfl⟩
      left
      rw [heq, repunit_two_five]
    · by_cases h213 : y = 2 ∧ n = 13
      · rcases h213 with ⟨rfl, rfl⟩
        right
        rw [heq, repunit_two_thirteen]
      · rcases Nat.even_or_odd m with hmE | hmO
        · exact h2 x y m n hy hyx hm hlt_mn (Or.inl hmE) h25 h213 heq
        · rcases Nat.even_or_odd n with hnE | hnO
          · exact h2 x y m n hy hyx hm hlt_mn (Or.inr hnE) h25 h213 heq
          · have hm5 : 5 ≤ m := by
              rcases hmO with ⟨k, rfl⟩
              omega
            exact h1 x y m n hy hyx hm5 hlt_mn hmO hnO h25 h213 heq
  intro x y m n hx hy hxy hm hn heq
  by_cases hmn : m ≤ n
  · exact hordered x y m n hx hy hxy hm hmn heq
  · rw [heq]
    exact hordered y x n m hy hx (Ne.symm hxy) hn (by omega) heq.symm

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3
