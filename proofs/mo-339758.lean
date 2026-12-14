import OMAStatements.S_mo_339758

/-!
Proof for the disk-covering sample statement.

For a segment and a disk, the parameters t in [0, 1] whose point lies in the disk form a closed
convex subset of [0, 1], hence an interval [sInf, sSup] when nonempty. The sample of a segment is
the set of all interval endpoints together with the midpoint between each endpoint and the next
larger endpoint: at most 2m + 2m points of [0, 1]. A parameter t that is not an endpoint lies
strictly between two consecutive endpoints, and the midpoint of that gap meets exactly the same
disks, so checking the sample is the same as checking every parameter. A minimum-size preserving
selection exists because the full family preserves and there are finitely many selections.
-/

namespace OMA.Helpers

open OMA.S_mo_339758 Set
open Classical

/-- The parameters of the segment `a b` lying in the disk. -/
def m339I (a b c : Plane) (r : ℝ) : Set ℝ := {t | hit a b c r t}

theorem m339_I_eq (a b c : Plane) (r : ℝ) :
    m339I a b c r = Icc 0 1 ∩ (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] Plane) ⁻¹' Metric.closedBall c r := by
  ext t; rfl

theorem m339_convex (a b c : Plane) (r : ℝ) : Convex ℝ (m339I a b c r) := by
  rw [m339_I_eq]
  exact (convex_Icc 0 1).inter ((convex_closedBall c r).affine_preimage _)

theorem m339_closed (a b c : Plane) (r : ℝ) : IsClosed (m339I a b c r) := by
  rw [m339_I_eq]
  exact isClosed_Icc.inter (Metric.isClosed_closedBall.preimage (AffineMap.lineMap_continuous))

theorem m339_sub (a b c : Plane) (r : ℝ) : m339I a b c r ⊆ Icc 0 1 := by
  rw [m339_I_eq]; exact inter_subset_left

theorem m339_bdd (a b c : Plane) (r : ℝ) : BddBelow (m339I a b c r) ∧ BddAbove (m339I a b c r) :=
  ⟨⟨0, fun _ h => (m339_sub a b c r h).1⟩, ⟨1, fun _ h => (m339_sub a b c r h).2⟩⟩

theorem m339_mem_iff (a b c : Plane) (r : ℝ) (hne : (m339I a b c r).Nonempty) (t : ℝ) :
    t ∈ m339I a b c r ↔ sInf (m339I a b c r) ≤ t ∧ t ≤ sSup (m339I a b c r) := by
  obtain ⟨hb, ha⟩ := m339_bdd a b c r
  constructor
  · intro h
    exact ⟨csInf_le hb h, le_csSup ha h⟩
  · rintro ⟨h1, h2⟩
    have hlo := (m339_closed a b c r).csInf_mem hne hb
    have hhi := (m339_closed a b c r).csSup_mem hne ha
    exact ((m339_convex a b c r).ordConnected).out hlo hhi ⟨h1, h2⟩

/-- Endpoints of the nonempty hit intervals of segment `i`. -/
noncomputable def m339E {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (i : Fin k) : Finset ℝ :=
  Finset.univ.biUnion fun j : Fin m =>
    if (m339I (a i) (b i) (center j) (r j)).Nonempty then
      {sInf (m339I (a i) (b i) (center j) (r j)), sSup (m339I (a i) (b i) (center j) (r j))}
    else ∅

/-- The next endpoint above `e` (or `e` itself if there is none). -/
noncomputable def m339next (E : Finset ℝ) (e : ℝ) : ℝ :=
  if h : (E.filter (fun x => e < x)).Nonempty then (E.filter (fun x => e < x)).min' h else e

noncomputable def m339sample {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane)
    (r : Fin m → ℝ) (i : Fin k) : Finset ℝ :=
  m339E a b center r i ∪ (m339E a b center r i).image
    (fun e => (e + m339next (m339E a b center r i) e) / 2)

theorem m339_E_mem {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (i : Fin k) (j : Fin m) (hne : (m339I (a i) (b i) (center j) (r j)).Nonempty) :
    sInf (m339I (a i) (b i) (center j) (r j)) ∈ m339E a b center r i ∧
      sSup (m339I (a i) (b i) (center j) (r j)) ∈ m339E a b center r i := by
  constructor <;>
  · unfold m339E
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, by rw [if_pos hne]; simp⟩

theorem m339_E_sub {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (i : Fin k) : ∀ e ∈ m339E a b center r i, e ∈ Icc (0 : ℝ) 1 := by
  intro e he
  unfold m339E at he
  rw [Finset.mem_biUnion] at he
  obtain ⟨j, _, hj⟩ := he
  split_ifs at hj with hne
  · obtain ⟨hb, ha⟩ := m339_bdd (a i) (b i) (center j) (r j)
    rcases Finset.mem_insert.mp hj with h | h
    · rw [h]; exact m339_sub _ _ _ _ ((m339_closed _ _ _ _).csInf_mem hne hb)
    · rw [Finset.mem_singleton.mp h]
      exact m339_sub _ _ _ _ ((m339_closed _ _ _ _).csSup_mem hne ha)
  · simp at hj

theorem m339_E_card {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (i : Fin k) : (m339E a b center r i).card ≤ 2 * m := by
  unfold m339E
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ j : Fin m, (if (m339I (a i) (b i) (center j) (r j)).Nonempty then
          ({sInf (m339I (a i) (b i) (center j) (r j)),
            sSup (m339I (a i) (b i) (center j) (r j))} : Finset ℝ) else ∅).card
      ≤ ∑ _j : Fin m, 2 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact Finset.card_le_two
        · simp
    _ = 2 * m := by simp [mul_comm]

theorem m339_next_mem (E : Finset ℝ) (e : ℝ) (he : e ∈ E) : m339next E e ∈ E := by
  unfold m339next
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact he

theorem m339_sample_sub {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane)
    (r : Fin m → ℝ) (i : Fin k) : ∀ t ∈ m339sample a b center r i, t ∈ Icc (0 : ℝ) 1 := by
  intro t ht
  unfold m339sample at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact m339_E_sub a b center r i t h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    have h1 := m339_E_sub a b center r i e he
    have h2 := m339_E_sub a b center r i _ (m339_next_mem _ e he)
    constructor
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]

theorem m339_sample_card {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane)
    (r : Fin m → ℝ) (i : Fin k) : (m339sample a b center r i).card ≤ 4 * m + 3 := by
  unfold m339sample
  have h1 := m339_E_card a b center r i
  have h2 := Finset.card_union_le (m339E a b center r i)
    ((m339E a b center r i).image (fun e => (e + m339next (m339E a b center r i) e) / 2))
  have h3 := Finset.card_image_le (s := m339E a b center r i)
    (f := fun e => (e + m339next (m339E a b center r i) e) / 2)
  omega

/-- A sample point with the same hit pattern as `t`. -/
theorem m339_rep {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (i : Fin k) (t : ℝ) (j0 : Fin m) (ht : hit (a i) (b i) (center j0) (r j0) t) :
    ∃ s ∈ m339sample a b center r i,
      ∀ j, hit (a i) (b i) (center j) (r j) t ↔ hit (a i) (b i) (center j) (r j) s := by
  set E := m339E a b center r i with hE
  by_cases htE : t ∈ E
  · exact ⟨t, Finset.mem_union_left _ htE, fun _ => Iff.rfl⟩
  have hne0 : (m339I (a i) (b i) (center j0) (r j0)).Nonempty := ⟨t, ht⟩
  obtain ⟨hlo0, hhi0⟩ := m339_E_mem a b center r i j0 hne0
  have ht0 := (m339_mem_iff _ _ _ _ hne0 t).mp ht
  -- the largest endpoint below t
  have hbelow : (E.filter (fun x => x < t)).Nonempty := by
    refine ⟨sInf (m339I (a i) (b i) (center j0) (r j0)), Finset.mem_filter.mpr ⟨hlo0, ?_⟩⟩
    rcases lt_or_eq_of_le ht0.1 with h | h
    · exact h
    · exact absurd (h ▸ hlo0) htE
  set e := (E.filter (fun x => x < t)).max' hbelow with he_def
  have heE : e ∈ E := (Finset.mem_filter.mp (Finset.max'_mem _ hbelow)).1
  have het : e < t := (Finset.mem_filter.mp (Finset.max'_mem _ hbelow)).2
  have hmax : ∀ x ∈ E, x < t → x ≤ e := fun x hx hxt =>
    Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxt⟩)
  have habove : (E.filter (fun x => e < x)).Nonempty := by
    refine ⟨sSup (m339I (a i) (b i) (center j0) (r j0)), Finset.mem_filter.mpr ⟨hhi0, ?_⟩⟩
    rcases lt_or_eq_of_le ht0.2 with h | h
    · exact lt_trans het h
    · exact absurd (h ▸ hhi0) htE
  set nx := m339next E e with hnx
  have hnx_eq : nx = (E.filter (fun x => e < x)).min' habove := by
    rw [hnx]; unfold m339next; rw [dif_pos habove]
  have hnxE : nx ∈ E := by rw [hnx_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem _ habove)).1
  have henx : e < nx := by rw [hnx_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem _ habove)).2
  have hmin : ∀ x ∈ E, e < x → nx ≤ x := fun x hx hex => by
    rw [hnx_eq]; exact Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx, hex⟩)
  -- every endpoint is ≤ e or ≥ nx, and t lies strictly between
  have hsplit : ∀ x ∈ E, x ≤ e ∨ nx ≤ x := by
    intro x hx
    rcases le_or_gt x e with h | h
    · exact Or.inl h
    · exact Or.inr (hmin x hx h)
  have htnx : t < nx := by
    rcases lt_or_ge t nx with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le h with h' | h'
      · have := hmax nx hnxE h'
        linarith
      · exact htE (h' ▸ hnxE)
  set s := (e + nx) / 2 with hs
  have hsmem : s ∈ m339sample a b center r i := by
    unfold m339sample
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heE, rfl⟩)
  refine ⟨s, hsmem, fun j => ?_⟩
  by_cases hne : (m339I (a i) (b i) (center j) (r j)).Nonempty
  · obtain ⟨hlo, hhi⟩ := m339_E_mem a b center r i j hne
    change t ∈ m339I _ _ _ _ ↔ s ∈ m339I _ _ _ _
    rw [m339_mem_iff _ _ _ _ hne, m339_mem_iff _ _ _ _ hne]
    set α := sInf (m339I (a i) (b i) (center j) (r j))
    set β := sSup (m339I (a i) (b i) (center j) (r j))
    have hα := hsplit α hlo
    have hβ := hsplit β hhi
    have hes : e < s := by rw [hs]; linarith
    have hsn : s < nx := by rw [hs]; linarith
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rcases hα with h | h
        · linarith
        · linarith
      · rcases hβ with h | h
        · linarith
        · linarith
    · rintro ⟨h1, h2⟩
      constructor
      · rcases hα with h | h
        · linarith
        · linarith
      · rcases hβ with h | h
        · linarith
        · linarith
  · constructor
    · intro h; exact absurd ⟨t, h⟩ hne
    · intro h; exact absurd ⟨s, h⟩ hne

theorem m339_main : ∀ (k m : ℕ) (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ),
    ∃ sample : Fin k → Finset ℝ,
      (∀ i, (sample i).card ≤ 4*m + 3 ∧ ∀ t ∈ sample i, t ∈ Icc (0:ℝ) 1) ∧
      (∀ chosen, preserves a b center r chosen ↔ passes a b center r sample chosen) ∧
      ∃ chosen, passes a b center r sample chosen ∧
        ∀ other, preserves a b center r other → chosen.card ≤ other.card := by
  intro k m a b center r
  have hequiv : ∀ chosen, preserves a b center r chosen ↔
      passes a b center r (m339sample a b center r) chosen := by
    intro chosen
    constructor
    · intro h i t _ ht
      exact h i t ht
    · intro h i t ⟨j0, hj0⟩
      obtain ⟨s, hs, hsame⟩ := m339_rep a b center r i t j0 hj0
      obtain ⟨j, hj, hjs⟩ := h i s hs ⟨j0, (hsame j0).mp hj0⟩
      exact ⟨j, hj, (hsame j).mpr hjs⟩
  refine ⟨m339sample a b center r, fun i => ⟨m339_sample_card a b center r i,
    m339_sample_sub a b center r i⟩, hequiv, ?_⟩
  have hS : (Finset.univ.filter (fun c : Finset (Fin m) => preserves a b center r c)).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i t ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ _, hj⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ Finset.card hS
  refine ⟨c, (hequiv c).mp (Finset.mem_filter.mp hc).2, fun other ho => ?_⟩
  exact hmin other (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_339758.main := OMA.Helpers.m339_main
