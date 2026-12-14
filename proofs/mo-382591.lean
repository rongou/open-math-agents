import OMAStatements.S_mo_382591

open OMA.S_mo_382591

theorem OMA.solution : type_of% @OMA.S_mo_382591.main := by
  intro A ev x hev hx anchors c hc hdom
  have hle : ∀ i, x i ≤ ∑ a ∈ anchors, c a i * x a := by
    intro i
    have h1 : HasSum (fun j => ∑ a ∈ anchors, c a i * ((A a j : ℝ) * x j))
        (∑ a ∈ anchors, c a i * (ev * x a)) :=
      hasSum_sum (fun a _ => (hx.2 a).mul_left (c a i))
    have h2 : ev * x i ≤ ∑ a ∈ anchors, c a i * (ev * x a) := by
      refine hasSum_le (fun j => ?_) (hx.2 i) h1
      have := mul_le_mul_of_nonneg_right (hdom i j) (le_of_lt (hx.1 j))
      calc (A i j : ℝ) * x j ≤ (∑ a ∈ anchors, c a i * (A a j : ℝ)) * x j := this
        _ = ∑ a ∈ anchors, c a i * ((A a j : ℝ) * x j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun a _ => by ring)
    have h3 : ∑ a ∈ anchors, c a i * (ev * x a) = ev * ∑ a ∈ anchors, c a i * x a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h3] at h2
    exact le_of_mul_le_mul_left h2 hev
  have hsum : Summable x := by
    refine Summable.of_nonneg_of_le (fun i => le_of_lt (hx.1 i)) hle ?_
    exact summable_sum (fun a ha => (hc a ha).2.mul_right (x a))
  set S := ∑' i, x i with hS
  have hSpos : 0 < S := hsum.tsum_pos (fun i => le_of_lt (hx.1 i)) 0 (hx.1 0)
  refine ⟨fun i => x i / S, ⟨fun i => div_pos (hx.1 i) hSpos, fun i => ?_⟩, ?_⟩
  · have := (hx.2 i).div_const S
    show HasSum (fun j => (A i j : ℝ) * (x j / S)) (ev * (x i / S))
    simp only [mul_div_assoc] at this
    exact this
  · have := hsum.hasSum.div_const S
    rwa [div_self (ne_of_gt hSpos)] at this
