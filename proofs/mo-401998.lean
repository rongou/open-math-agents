import OMAStatements.S_mo_401998

namespace OMA.P_mo_401998

open OMA.S_mo_401998

theorem len_le : ∀ t (rs : List ℕ), rs ∈ compositions t → rs.length ≤ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro rs hrs
    rcases t with _ | j
    · rw [compositions] at hrs
      simp at hrs
      simp [hrs]
    · rw [compositions] at hrs
      simp only [Finset.mem_biUnion, Finset.mem_attach, Finset.mem_image, true_and] at hrs
      obtain ⟨⟨s, hs⟩, rs', hrs', rfl⟩ := hrs
      have hs' : s < j + 1 := Finset.mem_range.mp hs
      have := ih s hs' rs' hrs'
      simp only [List.length_cons]
      omega

theorem key : ∀ k n (α : ℂ),
    ∑ rs ∈ compositions k, α ^ (k - rs.length) * (risingProduct n rs : ℂ) = table α n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n α
    rcases k with _ | j
    · rw [compositions, table]
      simp [risingProduct]
    · rw [compositions, table, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        rintro ⟨t, ht⟩ _
        have ht' : t < j + 1 := Finset.mem_range.mp ht
        rw [Finset.sum_image (fun x _ y _ h => List.cons_injective h)]
        rw [← ih t ht' (n + 3 * (j + 1 - t) - 1) α, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro rs hrs
        have hl := len_le t rs hrs
        simp only [List.length_cons, risingProduct, Nat.cast_mul]
        have e : j + 1 - (rs.length + 1) = (j - t) + (t - rs.length) := by omega
        rw [e, pow_add]
        ring
      · intro x hx y hy hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hlx hly
        simp only [Finset.mem_image] at hlx hly
        obtain ⟨a, _, rfl⟩ := hlx
        obtain ⟨b, _, hb⟩ := hly
        have h1 := (List.cons_eq_cons.mp hb).1
        apply hxy
        apply Subtype.ext
        have hx' := Finset.mem_range.mp x.2
        have hy' := Finset.mem_range.mp y.2
        omega

end OMA.P_mo_401998

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := by
  intro n k a _
  exact OMA.P_mo_401998.key k n _
