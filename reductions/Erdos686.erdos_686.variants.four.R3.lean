import FormalConjectures.ErdosProblems.«686»

/-!
For each length and gap, locate the last integer start whose ratio is at least
four. The search ends by k*d. The strict monotonicity of the ratio makes this
test exhaustive: every exact representation with this length and gap occurs
at the selected start. Lengths 6, 8, and 12 are excluded by near-square
polynomial identities. The case of length 6 was previously reported by Vjeko
in the Erdős Problems discussion of problem 686. Integrality there suffices because the ratio is below
five. H2 is the remaining arithmetic existence problem.
-/

namespace OMA.R_Erdos686_erdos_686_variants_four_R3

/-- The last crossing lies in the unit interval starting at four and captures
every exact representation for its fixed length and gap. -/
def H1 : Prop :=
  ∀ k d : ℕ, 5 ≤ k → k ≤ d →
    let b := fun t : ℕ => (t+1).ascFactorial k
    let n := Nat.findGreatest (fun t => 4*b t ≤ b (t+d)) (k*d)
    4*b n ≤ b (n+d) ∧ b (n+d) < 5*b n ∧
      ∀ t, 4*b t = b (t+d) → t = n ∧ k ≠ 6 ∧ k ≠ 8 ∧ k ≠ 12

/-- At an integer crossing, find one divisible pair of blocks. -/
def H2 : Prop :=
  ∃ k d : ℕ, 5 ≤ k ∧ k ≤ d ∧ k ≠ 6 ∧ k ≠ 8 ∧ k ≠ 12 ∧
    let b := fun t : ℕ => (t+1).ascFactorial k
    let n := Nat.findGreatest (fun t => 4*b t ≤ b (t+d)) (k*d)
    b n ∣ b (n+d)

/-- Conversely, every exact ratio at length at least five gives an H2 witness. -/
theorem complete (h : H1) (k d t : ℕ) (hk : 5 ≤ k) (hd : k ≤ d)
    (he : 4*(t+1).ascFactorial k = (t+d+1).ascFactorial k) : H2 := by
  obtain ⟨_,_,hunique⟩ := h k d hk hd
  obtain ⟨ht,h6,h8,h12⟩ := hunique t he
  refine ⟨k,d,hk,hd,h6,h8,h12,?_⟩
  dsimp only at ht ⊢
  rw [← ht]
  exact ⟨4, by simpa [Nat.mul_comm] using he.symm⟩

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.four := by
  intro h ⟨k,d,hk,hd,_,_,_,hdiv⟩
  let b := fun t : ℕ => (t+1).ascFactorial k
  let n := Nat.findGreatest (fun t => 4*b t ≤ b (t+d)) (k*d)
  obtain ⟨hl,hu,_⟩ := h k d hk hd
  change 4*b n ≤ b (n+d) at hl
  change b (n+d) < 5*b n at hu
  change b n ∣ b (n+d) at hdiv
  obtain ⟨q,hq⟩ := hdiv
  have hb : 0 < b n := Nat.ascFactorial_pos _ _
  rw [hq, Nat.mul_comm _ q] at hl hu
  have hq4 : q = 4 := by
    have := (Nat.le_of_mul_le_mul_right hl hb)
    have := (Nat.mul_lt_mul_right hb).mp hu
    omega
  have prod (t j : ℕ) : (∏ i ∈ Finset.Icc 1 j, (t+i)) = (t+1).ascFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
      ring
  refine ⟨k, by omega, n, n+d, by omega, ?_⟩
  rw [prod, prod, eq_div_iff (by exact_mod_cast hb.ne')]
  exact_mod_cast (show 4*b n = b (n+d) by rw [hq,hq4]; ring)

end OMA.R_Erdos686_erdos_686_variants_four_R3
