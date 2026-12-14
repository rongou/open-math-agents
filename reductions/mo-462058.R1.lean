import OMAStatements.S_mo_462058

-- Reduction credit: @bigdegenenergy.
namespace OMA.R_mo_462058_R1

open OMA.S_mo_462058 (Vertex neighbors walkSums)

private theorem sum_shift (c : ℕ) (s : Multiset ℕ) :
    (s.map (fun x => c + x)).sum = s.card * c + s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, Nat.succ_mul]
      ac_rfl

private theorem sum_step (f : Vertex → Bool) (m : ℕ) (v : Vertex) :
    (walkSums f (m + 1) v).sum =
      (((neighbors v : List Vertex) : Multiset Vertex).map (fun w =>
        (walkSums f m w).card * (f v).toNat + (walkSums f m w).sum)).sum := by
  rw [walkSums, Multiset.map_bind, Multiset.sum_bind]
  simp only [sum_shift]

private theorem card_eq (f g : Vertex → Bool) (m : ℕ) (v : Vertex) :
    (walkSums f m v).card = (walkSums g m v).card := by
  induction m generalizing v with
  | zero =>
      by_cases hv : v = (0, 0) <;> simp [walkSums, hv]
  | succ m ih =>
      simp only [walkSums, Multiset.card_map, Multiset.card_bind, Function.comp_apply, ih]

private theorem sum_mono {f g : Vertex → Bool} (hfg : ∀ v, (f v).toNat ≤ (g v).toNat)
    (m : ℕ) (v : Vertex) : (walkSums f m v).sum ≤ (walkSums g m v).sum := by
  induction m generalizing v with
  | zero =>
      by_cases hv : v = (0, 0)
      · simpa [walkSums, hv] using hfg v
      · simp [walkSums, hv]
  | succ m ih =>
      rw [sum_step, sum_step]
      apply Multiset.sum_map_le_sum_map
      intro w _
      rw [card_eq f g m w]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hfg v)) (ih w)

private theorem sum_step_strict {f g : Vertex → Bool}
    (hfg : ∀ v, (f v).toNat ≤ (g v).toNat) {v w : Vertex} {m : ℕ}
    (hw : w ∈ neighbors v)
    (hs : (walkSums f m w).sum < (walkSums g m w).sum ∨
      (0 < (walkSums g m w).card ∧ (f v).toNat < (g v).toNat)) :
    (walkSums f (m + 1) v).sum < (walkSums g (m + 1) v).sum := by
  rw [sum_step, sum_step]
  apply Multiset.sum_lt_sum
  · intro u _
    rw [card_eq f g m u]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hfg v)) (sum_mono hfg m u)
  · refine ⟨w, Multiset.mem_coe.mpr hw, ?_⟩
    rw [card_eq f g m w]
    rcases hs with hs | ⟨hp, hv⟩
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (hfg v)) hs
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv hp) (sum_mono hfg m w)

-- A vertex of positive rank has a bidirectional step to the preceding rank.
private theorem predecessor {d : ℕ} {v : Vertex} (hv : v.1 + v.2 = d + 1) :
    ∃ w : Vertex, w.1 + w.2 = d ∧ w ∈ neighbors v ∧ v ∈ neighbors w := by
  rcases v with ⟨x, y⟩
  change x + y = d + 1 at hv
  cases x with
  | zero =>
      have hy : y = d + 1 := by omega
      subst y
      exact ⟨(0, d), by simp, by simp [neighbors], by simp [neighbors]⟩
  | succ x =>
      refine ⟨(x, y), ?_, by simp [neighbors], by simp [neighbors]⟩
      change x + y = d
      omega

private theorem zero_rank {v : Vertex} (hv : v.1 + v.2 = 0) : v = (0, 0) := by
  exact Prod.ext (by simp; omega) (by simp; omega)

private theorem return_exists (f : Vertex → Bool) (d : ℕ) (v : Vertex)
    (hv : v.1 + v.2 = d) : ∃ s, s ∈ walkSums f d v := by
  induction d generalizing v with
  | zero =>
      obtain rfl := zero_rank hv
      exact ⟨(f (0, 0)).toNat, by simp [walkSums]⟩
  | succ d ih =>
      obtain ⟨w, hr, hw, _⟩ := predecessor hv
      obtain ⟨s, hs⟩ := ih w hr
      rw [walkSums]
      exact ⟨(f v).toNat + s,
        Multiset.mem_map.mpr ⟨s, Multiset.mem_bind.mpr ⟨w, Multiset.mem_coe.mpr hw, hs⟩, rfl⟩⟩

private theorem strict_on_return {f g : Vertex → Bool}
    (hfg : ∀ v, (f v).toNat ≤ (g v).toNat) {v : Vertex} (hv : (f v).toNat < (g v).toNat) :
    (walkSums f (v.1 + v.2) v).sum < (walkSums g (v.1 + v.2) v).sum := by
  cases hd : v.1 + v.2 with
  | zero =>
      obtain rfl := zero_rank hd
      simpa [walkSums] using hv
  | succ d =>
      obtain ⟨w, hr, hw, _⟩ := predecessor hd
      obtain ⟨s, hs⟩ := return_exists g d w hr
      exact sum_step_strict hfg hw (Or.inr ⟨Multiset.card_pos_iff_exists_mem.mpr ⟨s, hs⟩, hv⟩)

private theorem strict_extend {f g : Vertex → Bool}
    (hfg : ∀ v, (f v).toNat ≤ (g v).toNat) (d : ℕ) (v : Vertex) (m : ℕ)
    (hv : v.1 + v.2 = d) (hs : (walkSums f m v).sum < (walkSums g m v).sum) :
    (walkSums f (m + d) (0, 0)).sum < (walkSums g (m + d) (0, 0)).sum := by
  induction d generalizing v m with
  | zero =>
      obtain rfl := zero_rank hv
      simpa using hs
  | succ d ih =>
      obtain ⟨w, hr, _, hw⟩ := predecessor hv
      simpa only [show m + 1 + d = m + (d + 1) by omega] using
        ih w (m + 1) hr (sum_step_strict hfg hw (Or.inl hs))

/-- For ordered supports, the total of each multiset already suffices. -/
def H1 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v : Vertex, (f v).toNat ≤ (g v).toNat) →
    (∀ n : ℕ, (walkSums f (2 * n) (0, 0)).sum = (walkSums g (2 * n) (0, 0)).sum) →
    f = g

/-- A strict increase at a vertex of rank `d` increases the total at length
    `2 * d`: go out to that vertex along a shortest path and return. -/
theorem nested_supports_from_totals : H1 := by
  intro f g hfg hsum
  funext v
  by_contra hv
  have hlt : (f v).toNat < (g v).toNat := by
    apply lt_of_le_of_ne (hfg v)
    intro heq
    apply hv
    simpa only [Bool.ofNat_toNat] using congrArg Bool.ofNat heq
  have hs := strict_extend hfg (v.1 + v.2) v (v.1 + v.2) rfl (strict_on_return hfg hlt)
  rw [← two_mul, hsum (v.1 + v.2)] at hs
  exact (Nat.lt_irrefl _) hs

/-- Open remainder, in finite-prefix form: given a radius containing witnesses
    of incomparability and of failure of reflection, a uniform observation
    prefix separates the labelings, regardless of their values outside the ball. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ f g : Vertex → Bool,
    (∃ u : Vertex, u.1 + u.2 ≤ r ∧ (g u).toNat < (f u).toNat) →
    (∃ v : Vertex, v.1 + v.2 ≤ r ∧ (f v).toNat < (g v).toNat) →
    (∃ w : Vertex, w.1 + w.2 ≤ r ∧ f w ≠ g (w.2, w.1)) →
    ∃ n ≤ N, walkSums f (2 * n) (0, 0) ≠ walkSums g (2 * n) (0, 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_462058.main := by
  intro h1 h2 f g hobs
  have htotal (n : ℕ) := congrArg Multiset.sum (hobs n)
  by_cases hfg : ∀ v : Vertex, (f v).toNat ≤ (g v).toNat
  · exact Or.inl (h1 f g hfg htotal)
  by_cases hgf : ∀ v : Vertex, (g v).toNat ≤ (f v).toNat
  · exact Or.inl (h1 g f hgf (fun n => (htotal n).symm)).symm
  by_cases href : ∀ v : Vertex, f v = g (v.2, v.1)
  · exact Or.inr href
  exfalso
  push Not at hfg hgf href
  obtain ⟨u, hu⟩ := hfg
  obtain ⟨v, hv⟩ := hgf
  obtain ⟨w, hw⟩ := href
  let r := u.1 + u.2 + (v.1 + v.2) + (w.1 + w.2)
  obtain ⟨N, hN⟩ := h2 r
  obtain ⟨n, _, hn⟩ := hN f g ⟨u, by dsimp [r]; omega, hu⟩
    ⟨v, by dsimp [r]; omega, hv⟩ ⟨w, by dsimp [r]; omega, hw⟩
  exact hn (hobs n)

end OMA.R_mo_462058_R1
