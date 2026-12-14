import OMAStatements.S_mo_253150
import Mathlib

private lemma commutator_topologicalClosure_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A B : Subgroup G) :
    ⁅A.topologicalClosure, B.topologicalClosure⁆ ≤ ⁅A, B⁆.topologicalClosure := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hcont : Continuous (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) := by
    fun_prop
  have hmem : (a, b) ∈ closure ((A : Set G) ×ˢ (B : Set G)) := by
    rw [closure_prod_eq]
    exact ⟨ha, hb⟩
  have himg : a * b * a⁻¹ * b⁻¹ ∈
      closure ((fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) '' ((A : Set G) ×ˢ (B : Set G))) :=
    image_closure_subset_closure_image hcont ⟨(a, b), hmem, rfl⟩
  change a * b * a⁻¹ * b⁻¹ ∈ closure ((⁅A, B⁆ : Subgroup G) : Set G)
  refine closure_mono ?_ himg
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact Subgroup.commutator_mem_commutator hx hy

private lemma derivedSeries_topologicalClosure_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) :
    ∀ n : ℕ,
      (derivedSeries H.topologicalClosure n).map H.topologicalClosure.subtype ≤
        ((derivedSeries H n).map H.subtype).topologicalClosure
  | 0 => by
    rw [derivedSeries_zero, derivedSeries_zero]
    rintro x ⟨⟨y, hy⟩, _, rfl⟩
    exact closure_mono
      (show (H : Set G) ⊆ ((Subgroup.map H.subtype ⊤ : Subgroup G) : Set G) from
        fun z hz => ⟨⟨z, hz⟩, trivial, rfl⟩) hy
  | n + 1 => by
    have ih := derivedSeries_topologicalClosure_le H n
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, Subgroup.map_commutator]
    exact le_trans (Subgroup.commutator_mono ih ih) (commutator_topologicalClosure_le _ _)

private lemma isSolvable_topologicalClosure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
    (H : Subgroup G) (hH : Group.IsSolvable H) :
    Group.IsSolvable H.topologicalClosure := by
  obtain ⟨n, hn⟩ := hH.solvable
  refine ⟨⟨n, ?_⟩⟩
  have hle := derivedSeries_topologicalClosure_le H n
  rw [hn, Subgroup.map_bot] at hle
  have hbot : (⊥ : Subgroup G).topologicalClosure = ⊥ := by
    ext x
    change x ∈ closure ({1} : Set G) ↔ x = 1
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff]
  rw [hbot, le_bot_iff] at hle
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one]
  constructor
  · intro h
    have hx' : x ∈ (derivedSeries H.topologicalClosure n).map H.topologicalClosure.subtype :=
      ⟨⟨x, hx⟩, h, rfl⟩
    rw [hle] at hx'
    exact hx'
  · intro h
    subst h
    exact (derivedSeries H.topologicalClosure n).one_mem

theorem OMA.solution : type_of% @OMA.S_mo_253150.main := by
  intro G _ _ _ _ H hconn hsolv
  have hconn_cl : IsConnected (H.topologicalClosure : Set G) := by
    rw [Subgroup.topologicalClosure_coe]
    exact hconn.closure
  have hsolv_cl : Group.IsSolvable H.topologicalClosure := isSolvable_topologicalClosure H hsolv
  refine ⟨⟨hconn_cl, hsolv_cl⟩, ?_⟩
  intro hmax
  have heq : H.topologicalClosure = H :=
    hmax H.topologicalClosure H.le_topologicalClosure hconn_cl hsolv_cl
  rw [← heq]
  exact H.isClosed_topologicalClosure
