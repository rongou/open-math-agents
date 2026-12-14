import OMAReductions.R_mo_462058_R1

-- Reduction credit: @bigdegenenergy.
namespace OMA.WalkTotals

open OMA.S_mo_462058 (Vertex neighbors walkSums)

private theorem shift_total (a : ℕ) (s : Multiset ℕ) :
    (s.map (a + ·)).sum = a * s.card + s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ, ih]
      ac_rfl

private theorem total_succ (f : Vertex → Bool) (m : ℕ) (v : Vertex) :
    (walkSums f (m + 1) v).sum =
      (((neighbors v : List Vertex) : Multiset Vertex).map (fun w =>
        (f v).toNat * (walkSums f m w).card + (walkSums f m w).sum)).sum := by
  rw [walkSums, Multiset.map_bind, Multiset.sum_bind]
  simp only [shift_total]

private theorem compare_totals {f g : Vertex → Bool}
    (hle : ∀ v, (f v).toNat ≤ (g v).toNat) (m : ℕ) (v : Vertex) :
    (walkSums f m v).card = (walkSums g m v).card ∧
    (walkSums f m v).sum ≤ (walkSums g m v).sum := by
  induction m generalizing v with
  | zero =>
      by_cases h : v = (0, 0)
      · simpa [walkSums, h] using hle v
      · simp [walkSums, h]
  | succ m ih =>
      constructor
      · simp only [walkSums, Multiset.card_map, Multiset.card_bind, Function.comp_apply,
          fun w => (ih w).1]
      · rw [total_succ, total_succ]
        apply Multiset.sum_map_le_sum_map
        intro w _
        rw [(ih w).1]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (hle v)) (ih w).2

private theorem below {f g : Vertex → Bool}
    (hle : ∀ v, (f v).toNat ≤ (g v).toNat) {m : ℕ} {v w : Vertex}
    (hw : w ∈ neighbors v)
    (h : (walkSums f m w).sum < (walkSums g m w).sum ∨
      ((f v).toNat < (g v).toNat ∧ 0 < (walkSums g m w).card)) :
    (walkSums f (m + 1) v).sum < (walkSums g (m + 1) v).sum := by
  rw [total_succ, total_succ]
  apply Multiset.sum_lt_sum
  · intro u _
    rw [(compare_totals hle m u).1]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hle v)) (compare_totals hle m u).2
  · refine ⟨w, Multiset.mem_coe.mpr hw, ?_⟩
    rw [(compare_totals hle m w).1]
    rcases h with hs | ⟨hv, hp⟩
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (hle v)) hs
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv hp)
        (compare_totals hle m w).2

private def rank (v : Vertex) : ℕ := v.1 + v.2

private theorem rank_zero {v : Vertex} (h : rank v = 0) : v = (0, 0) := by
  rcases v with ⟨x, y⟩
  change x + y = 0 at h
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  simp [hx, hy]

private theorem descend {v : Vertex} {d : ℕ} (h : rank v = d + 1) :
    ∃ w : Vertex, rank w = d ∧ w ∈ neighbors v ∧ v ∈ neighbors w := by
  rcases v with ⟨x, y⟩
  change x + y = d + 1 at h
  cases x with
  | zero =>
      have hy : y = d + 1 := by omega
      subst y
      exact ⟨(0, d), by simp [rank], by simp [neighbors], by simp [neighbors]⟩
  | succ x =>
      exact ⟨(x, y), by change x + y = d; omega, by simp [neighbors], by simp [neighbors]⟩

private theorem return_pos (f : Vertex → Bool) (d : ℕ) (v : Vertex) (h : rank v = d) :
    0 < (walkSums f d v).card := by
  induction d generalizing v with
  | zero =>
      obtain rfl := rank_zero h
      simp [walkSums]
  | succ d ih =>
      obtain ⟨w, hd, hw, _⟩ := descend h
      obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp (ih w hd)
      apply Multiset.card_pos_iff_exists_mem.mpr
      rw [walkSums]
      exact ⟨(f v).toNat + s, Multiset.mem_map.mpr
        ⟨s, Multiset.mem_bind.mpr ⟨w, Multiset.mem_coe.mpr hw, hs⟩, rfl⟩⟩

private theorem strict_return {f g : Vertex → Bool}
    (hle : ∀ v, (f v).toNat ≤ (g v).toNat) {v : Vertex}
    (hv : (f v).toNat < (g v).toNat) :
    (walkSums f (rank v) v).sum < (walkSums g (rank v) v).sum := by
  cases e : rank v with
  | zero =>
      obtain rfl := rank_zero e
      simpa [walkSums] using hv
  | succ d =>
      obtain ⟨w, hd, hw, _⟩ := descend e
      exact below hle hw (Or.inr ⟨hv, return_pos g d w hd⟩)

-- Each reversed descent step prepends a vertex while preserving strictness.
private theorem to_corner {f g : Vertex → Bool}
    (hle : ∀ v, (f v).toNat ≤ (g v).toNat) (d m : ℕ) (v : Vertex) (hd : rank v = d)
    (hs : (walkSums f m v).sum < (walkSums g m v).sum) :
    (walkSums f (m + d) (0, 0)).sum < (walkSums g (m + d) (0, 0)).sum := by
  induction d generalizing m v with
  | zero =>
      obtain rfl := rank_zero hd
      simpa using hs
  | succ d ih =>
      obtain ⟨w, hr, _, hw⟩ := descend hd
      simpa only [show m + 1 + d = m + (d + 1) by omega] using
        ih (m + 1) w hr (below hle hw (Or.inl hs))

end OMA.WalkTotals

open OMA.WalkTotals in
theorem OMA.solution : OMA.R_mo_462058_R1.H1 := by
  intro f g hle heq
  funext v
  by_contra hn
  have hv : (f v).toNat < (g v).toNat := by
    apply lt_of_le_of_ne (hle v)
    intro h
    apply hn
    simpa only [Bool.ofNat_toNat] using congrArg Bool.ofNat h
  have h := to_corner hle (rank v) (rank v) v rfl (strict_return hle hv)
  rw [← two_mul, heq (rank v)] at h
  exact (lt_irrefl _) h
