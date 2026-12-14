import OMAReductions.R_opg_linial_berge_path_partition_duality_R3
import Mathlib

-- Gallai-Milgram theorem (1960), following the proof in Diestel, Graph Theory, Theorem 2.5.1:
-- a path cover whose set of terminal vertices is inclusion-minimal has an independent set of
-- representatives. Induction on the vertex set; paths are stored reversed (head = last vertex).

namespace OMA.P_LBR3H1

open Finset OMA.S_opg_linial_berge_path_partition_duality

section
variable {V : Type} [DecidableEq V] (D : Digraph V)

/-- A cover of `W` by vertex-disjoint directed paths, each stored reversed (head = last vertex). -/
structure IsCover (W : Finset V) (P : Finset (List V)) : Prop where
  ne : ∀ l ∈ P, l ≠ []
  chain : ∀ l ∈ P, l.IsChain (fun x y => D.Adj y x)
  nodup : ∀ l ∈ P, l.Nodup
  disj : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → ∀ x ∈ l, x ∉ l'
  cov : ∀ x, x ∈ W ↔ ∃ l ∈ P, x ∈ l

/-- The terminal vertices of the paths. -/
def ter (P : Finset (List V)) : Finset V := P.biUnion (fun l => l.head?.toFinset)

theorem mem_ter {P : Finset (List V)} {z : V} : z ∈ ter P ↔ ∃ t, z :: t ∈ P := by
  unfold ter
  rw [mem_biUnion]
  constructor
  · rintro ⟨l, hl, hz⟩
    rw [Option.mem_toFinset, Option.mem_def] at hz
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hz
    exact ⟨t, hl⟩
  · rintro ⟨t, ht⟩
    exact ⟨z :: t, ht, by simp⟩

theorem cons_cover {W : Finset V} {P : Finset (List V)} (h : IsCover D W P) {b x : V}
    {t : List V} (hb : b ∉ W) (hq : x :: t ∈ P) (hadj : D.Adj x b) :
    IsCover D (insert b W) (insert (b :: x :: t) (P.erase (x :: t))) ∧
      ter (insert (b :: x :: t) (P.erase (x :: t))) = insert b ((ter P).erase x) := by
  have hbl : ∀ l ∈ P, b ∉ l := fun l hl hbl => hb ((h.cov b).mpr ⟨l, hl, hbl⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simp
    · exact h.ne l (mem_of_mem_erase hl)
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact List.isChain_cons_cons.mpr ⟨hadj, h.chain _ hq⟩
    · exact h.chain l (mem_of_mem_erase hl)
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact List.nodup_cons.mpr ⟨fun hm => hbl _ hq hm, h.nodup _ hq⟩
    · exact h.nodup l (mem_of_mem_erase hl)
  · intro l hl l' hl' hne y hy hy'
    rcases mem_insert.mp hl with rfl | hl <;> rcases mem_insert.mp hl' with rfl | hl'
    · exact hne rfl
    · obtain ⟨hne', hl'P⟩ := mem_erase.mp hl'
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hbl _ hl'P hy'
      · exact h.disj _ hq _ hl'P (Ne.symm hne') y hy hy'
    · obtain ⟨hne', hlP⟩ := mem_erase.mp hl
      rcases List.mem_cons.mp hy' with rfl | hy'
      · exact hbl _ hlP hy
      · exact h.disj _ hlP _ hq hne' y hy hy'
    · exact h.disj _ (mem_of_mem_erase hl) _ (mem_of_mem_erase hl') hne y hy hy'
  · intro z
    rw [mem_insert, h.cov]
    constructor
    · rintro (rfl | ⟨l, hl, hz⟩)
      · exact ⟨_, mem_insert_self _ _, List.mem_cons.mpr (Or.inl rfl)⟩
      · by_cases hlq : l = x :: t
        · subst hlq
          exact ⟨_, mem_insert_self _ _, List.mem_cons.mpr (Or.inr hz)⟩
        · exact ⟨l, mem_insert_of_mem (mem_erase.mpr ⟨hlq, hl⟩), hz⟩
    · rintro ⟨l, hl, hz⟩
      rcases mem_insert.mp hl with rfl | hl
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr ⟨_, hq, hz⟩
      · exact Or.inr ⟨l, mem_of_mem_erase hl, hz⟩
  · ext z
    rw [mem_ter, mem_insert, mem_erase, mem_ter]
    constructor
    · rintro ⟨s, hs⟩
      rcases mem_insert.mp hs with hs | hs
      · exact Or.inl (List.cons.inj hs).1
      · obtain ⟨hne', hsP⟩ := mem_erase.mp hs
        refine Or.inr ⟨?_, s, hsP⟩
        rintro rfl
        exact h.disj _ hsP _ hq hne' z (List.mem_cons.mpr (Or.inl rfl))
          (List.mem_cons.mpr (Or.inl rfl))
    · rintro (rfl | ⟨hzx, s, hs⟩)
      · exact ⟨x :: t, mem_insert_self _ _⟩
      · refine ⟨s, mem_insert_of_mem (mem_erase.mpr ⟨?_, hs⟩)⟩
        intro he
        exact hzx (List.cons.inj he).1

theorem single_cover {W : Finset V} {P : Finset (List V)} (h : IsCover D W P) {b : V}
    (hb : b ∉ W) :
    IsCover D (insert b W) (insert [b] P) ∧ ter (insert [b] P) = insert b (ter P) := by
  have hbl : ∀ l ∈ P, b ∉ l := fun l hl hbl => hb ((h.cov b).mpr ⟨l, hl, hbl⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simp
    · exact h.ne l hl
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact List.isChain_singleton _
    · exact h.chain l hl
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simp
    · exact h.nodup l hl
  · intro l hl l' hl' hne y hy hy'
    rcases mem_insert.mp hl with rfl | hl2 <;> rcases mem_insert.mp hl' with rfl | hl2'
    · exact hne rfl
    · rw [List.mem_singleton] at hy
      rw [hy] at hy'
      exact hbl _ hl2' hy'
    · rw [List.mem_singleton] at hy'
      rw [hy'] at hy
      exact hbl _ hl2 hy
    · exact h.disj _ hl2 _ hl2' hne y hy hy'
  · intro z
    rw [mem_insert, h.cov]
    constructor
    · rintro (rfl | ⟨l, hl, hz⟩)
      · exact ⟨_, mem_insert_self _ _, List.mem_singleton_self _⟩
      · exact ⟨l, mem_insert_of_mem hl, hz⟩
    · rintro ⟨l, hl, hz⟩
      rcases mem_insert.mp hl with rfl | hl
      · exact Or.inl (List.mem_singleton.mp hz)
      · exact Or.inr ⟨l, hl, hz⟩
  · ext z
    rw [mem_ter, mem_insert, mem_ter]
    constructor
    · rintro ⟨s, hs⟩
      rcases mem_insert.mp hs with hs | hs
      · exact Or.inl (List.cons.inj hs).1
      · exact Or.inr ⟨s, hs⟩
    · rintro (rfl | ⟨s, hs⟩)
      · exact ⟨[], mem_insert_self _ _⟩
      · exact ⟨s, mem_insert_of_mem hs⟩

theorem tail_cover {W : Finset V} {P : Finset (List V)} (h : IsCover D W P) {b v : V}
    {t : List V} (hL : b :: v :: t ∈ P) :
    IsCover D (W.erase b) (insert (v :: t) (P.erase (b :: v :: t))) ∧
      ter (insert (v :: t) (P.erase (b :: v :: t))) = insert v ((ter P).erase b) := by
  have hnd := h.nodup _ hL
  have hbt : b ∉ v :: t := (List.nodup_cons.mp hnd).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simp
    · exact h.ne l (mem_of_mem_erase hl)
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact (List.isChain_cons_cons.mp (h.chain _ hL)).2
    · exact h.chain l (mem_of_mem_erase hl)
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact (List.nodup_cons.mp hnd).2
    · exact h.nodup l (mem_of_mem_erase hl)
  · intro l hl l' hl' hne y hy hy'
    rcases mem_insert.mp hl with rfl | hl <;> rcases mem_insert.mp hl' with rfl | hl'
    · exact hne rfl
    · obtain ⟨hne', hl'P⟩ := mem_erase.mp hl'
      exact h.disj _ hL _ hl'P (Ne.symm hne') y (List.mem_cons.mpr (Or.inr hy)) hy'
    · obtain ⟨hne', hlP⟩ := mem_erase.mp hl
      exact h.disj _ hlP _ hL hne' y hy (List.mem_cons.mpr (Or.inr hy'))
    · exact h.disj _ (mem_of_mem_erase hl) _ (mem_of_mem_erase hl') hne y hy hy'
  · intro z
    rw [mem_erase, h.cov]
    constructor
    · rintro ⟨hzb, l, hl, hz⟩
      by_cases hlb : l = b :: v :: t
      · subst hlb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd rfl hzb
        · exact ⟨_, mem_insert_self _ _, hz⟩
      · exact ⟨l, mem_insert_of_mem (mem_erase.mpr ⟨hlb, hl⟩), hz⟩
    · rintro ⟨l, hl, hz⟩
      rcases mem_insert.mp hl with rfl | hl
      · refine ⟨?_, _, hL, List.mem_cons.mpr (Or.inr hz)⟩
        rintro rfl
        exact hbt hz
      · obtain ⟨hne', hlP⟩ := mem_erase.mp hl
        refine ⟨?_, l, hlP, hz⟩
        rintro rfl
        exact h.disj _ hlP _ hL hne' _ hz (List.mem_cons.mpr (Or.inl rfl))
  · ext z
    rw [mem_ter, mem_insert, mem_erase, mem_ter]
    constructor
    · rintro ⟨s, hs⟩
      rcases mem_insert.mp hs with hs | hs
      · exact Or.inl (List.cons.inj hs).1
      · obtain ⟨hne', hsP⟩ := mem_erase.mp hs
        refine Or.inr ⟨?_, s, hsP⟩
        rintro rfl
        exact h.disj _ hsP _ hL hne' _ (List.mem_cons.mpr (Or.inl rfl))
          (List.mem_cons.mpr (Or.inl rfl))
    · rintro (rfl | ⟨hzb, s, hs⟩)
      · exact ⟨t, mem_insert_self _ _⟩
      · refine ⟨s, mem_insert_of_mem (mem_erase.mpr ⟨?_, hs⟩)⟩
        intro he
        exact hzb (List.cons.inj he).1

theorem erase_single {W : Finset V} {P : Finset (List V)} (h : IsCover D W P) {b : V}
    (hL : [b] ∈ P) :
    IsCover D (W.erase b) (P.erase [b]) ∧ ter (P.erase [b]) = (ter P).erase b := by
  refine ⟨⟨fun l hl => h.ne l (mem_of_mem_erase hl), fun l hl => h.chain l (mem_of_mem_erase hl),
    fun l hl => h.nodup l (mem_of_mem_erase hl),
    fun l hl l' hl' => h.disj l (mem_of_mem_erase hl) l' (mem_of_mem_erase hl'), ?_⟩, ?_⟩
  · intro z
    rw [mem_erase, h.cov]
    constructor
    · rintro ⟨hzb, l, hl, hz⟩
      refine ⟨l, mem_erase.mpr ⟨?_, hl⟩, hz⟩
      rintro rfl
      exact hzb (List.mem_singleton.mp hz)
    · rintro ⟨l, hl, hz⟩
      obtain ⟨hne', hlP⟩ := mem_erase.mp hl
      refine ⟨?_, l, hlP, hz⟩
      rintro rfl
      exact h.disj _ hlP _ hL hne' _ hz (List.mem_singleton_self _)
  · ext z
    rw [mem_ter, mem_erase, mem_ter]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨hne', hsP⟩ := mem_erase.mp hs
      refine ⟨?_, s, hsP⟩
      rintro rfl
      exact h.disj _ hsP _ hL hne' _ (List.mem_cons.mpr (Or.inl rfl)) (List.mem_singleton_self _)
    · rintro ⟨hzb, s, hs⟩
      refine ⟨s, mem_erase.mpr ⟨?_, hs⟩⟩
      intro he
      exact hzb (List.cons.inj he).1

theorem card_le_ter {W : Finset V} {P : Finset (List V)} (h : IsCover D W P) :
    P.card ≤ (ter P).card := by
  unfold ter
  rw [card_biUnion]
  · calc P.card = ∑ _l ∈ P, 1 := by simp
      _ ≤ ∑ l ∈ P, (l.head?.toFinset).card := by
        apply sum_le_sum
        intro l hl
        obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil (h.ne l hl)
        simp
  · intro l hl l' hl' hne
    change Disjoint (l.head?.toFinset) (l'.head?.toFinset)
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Option.mem_toFinset, Option.mem_def, List.head?_eq_some_iff] at hz hz'
    obtain ⟨s, rfl⟩ := hz
    obtain ⟨s', rfl⟩ := hz'
    exact h.disj _ hl _ hl' hne z (List.mem_cons.mpr (Or.inl rfl)) (List.mem_cons.mpr (Or.inl rfl))

theorem triv_cover (W : Finset V) : IsCover D W (W.image (fun x => [x])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨x, -, rfl⟩ := mem_image.mp hl
    simp
  · intro l hl
    obtain ⟨x, -, rfl⟩ := mem_image.mp hl
    exact List.isChain_singleton _
  · intro l hl
    obtain ⟨x, -, rfl⟩ := mem_image.mp hl
    simp
  · intro l hl l' hl' hne y hy hy'
    obtain ⟨x, -, rfl⟩ := mem_image.mp hl
    obtain ⟨x', -, rfl⟩ := mem_image.mp hl'
    rw [List.mem_singleton] at hy hy'
    exact hne (by rw [← hy, ← hy'])
  · intro z
    constructor
    · intro hz
      exact ⟨[z], mem_image.mpr ⟨z, hz, rfl⟩, List.mem_singleton_self _⟩
    · rintro ⟨l, hl, hz⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
      rw [List.mem_singleton] at hz
      rw [hz]
      exact hx

theorem exists_min {W : Finset V} : ∀ k, ∀ Q : Finset (List V), IsCover D W Q →
    (ter Q).card ≤ k → ∃ P, IsCover D W P ∧ ∀ Q', IsCover D W Q' → ¬ ter Q' ⊂ ter P := by
  intro k
  induction k with
  | zero =>
    intro Q hQ hk
    refine ⟨Q, hQ, fun Q' _ hlt => ?_⟩
    have := card_lt_card hlt
    omega
  | succ k ih =>
    intro Q hQ hk
    by_cases hm : ∀ Q', IsCover D W Q' → ¬ ter Q' ⊂ ter Q
    · exact ⟨Q, hQ, hm⟩
    · push_neg at hm
      obtain ⟨Q', hQ', hlt⟩ := hm
      exact ih Q' hQ' (by have := card_lt_card hlt; omega)

/-- Gallai-Milgram (Diestel's proof): a cover with inclusion-minimal set of terminal vertices
is no larger than some independent set. -/
theorem gm (hloop : ∀ v, ¬ D.Adj v v) : ∀ n, ∀ W : Finset V, W.card = n →
    ∀ P : Finset (List V), IsCover D W P → (∀ Q, IsCover D W Q → ¬ ter Q ⊂ ter P) →
    ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ P.card ≤ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW P hP hmin
  by_cases hind : ∀ a ∈ ter P, ∀ b ∈ ter P, ¬ D.Adj a b
  · exact ⟨ter P, hind, card_le_ter D hP⟩
  push_neg at hind
  obtain ⟨a, ha, b, hb, hab⟩ := hind
  have hne : a ≠ b := by
    rintro rfl
    exact hloop a hab
  obtain ⟨ta, hLa⟩ := mem_ter.mp ha
  obtain ⟨tb, hLb⟩ := mem_ter.mp hb
  have hbW : b ∈ W := (hP.cov b).mpr ⟨_, hLb, List.mem_cons.mpr (Or.inl rfl)⟩
  have hbW' : b ∉ W.erase b := fun h => (mem_erase.mp h).1 rfl
  rcases tb with _ | ⟨v, tb⟩
  · exfalso
    obtain ⟨hP0, hter0⟩ := erase_single D hP hLb
    have hLa0 : a :: ta ∈ P.erase [b] :=
      mem_erase.mpr ⟨fun he => hne (List.cons.inj he).1, hLa⟩
    obtain ⟨hP1, hter1⟩ := cons_cover D hP0 hbW' hLa0 hab
    rw [insert_erase hbW] at hP1
    apply hmin _ hP1
    rw [hter1, hter0]
    have hs : insert b (((ter P).erase b).erase a) ⊆ ter P :=
      insert_subset hb ((erase_subset _ _).trans (erase_subset _ _))
    refine (ssubset_iff_of_subset hs).mpr ⟨a, ha, ?_⟩
    rw [mem_insert, mem_erase]
    rintro (h1 | ⟨h1, -⟩)
    · exact hne h1
    · exact h1 rfl
  · have hadj : D.Adj v b := (List.isChain_cons_cons.mp (hP.chain _ hLb)).1
    obtain ⟨hP', hter'⟩ := tail_cover D hP hLb
    have hmin' : ∀ Q, IsCover D (W.erase b) Q →
        ¬ ter Q ⊂ ter (insert (v :: tb) (P.erase (b :: v :: tb))) := by
      intro Q hQ hlt
      rw [hter'] at hlt
      have hsub := hlt.subset
      by_cases hvQ : v ∈ ter Q
      · obtain ⟨tq, hq⟩ := mem_ter.mp hvQ
        obtain ⟨hQ2, hter2⟩ := cons_cover D hQ hbW' hq hadj
        rw [insert_erase hbW] at hQ2
        apply hmin _ hQ2
        rw [hter2]
        have hs : insert b ((ter Q).erase v) ⊆ ter P := by
          refine insert_subset hb ?_
          intro z hz
          obtain ⟨hzv, hzQ⟩ := mem_erase.mp hz
          rcases mem_insert.mp (hsub hzQ) with h1 | h1
          · exact absurd h1 hzv
          · exact (mem_erase.mp h1).2
        have hc1 := card_lt_card hlt
        have hc2 : (insert b ((ter Q).erase v)).card ≤ (ter Q).card := by
          have h1 := card_insert_le b ((ter Q).erase v)
          rw [card_erase_of_mem hvQ] at h1
          have := card_pos.mpr ⟨v, hvQ⟩
          omega
        have hc3 : (insert v ((ter P).erase b)).card ≤ (ter P).card := by
          have h1 := card_insert_le v ((ter P).erase b)
          rw [card_erase_of_mem hb] at h1
          have := card_pos.mpr ⟨b, hb⟩
          omega
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun he => ?_⟩
        rw [he] at hc2
        omega
      · have hsub' : ter Q ⊆ ter P := by
          intro z hz
          rcases mem_insert.mp (hsub hz) with h1 | h1
          · exact absurd (by rw [← h1]; exact hz) hvQ
          · exact (mem_erase.mp h1).2
        by_cases haQ : a ∈ ter Q
        · obtain ⟨tq, hq⟩ := mem_ter.mp haQ
          obtain ⟨hQ2, hter2⟩ := cons_cover D hQ hbW' hq hab
          rw [insert_erase hbW] at hQ2
          apply hmin _ hQ2
          rw [hter2]
          have hs : insert b ((ter Q).erase a) ⊆ ter P :=
            insert_subset hb ((erase_subset _ _).trans hsub')
          refine (ssubset_iff_of_subset hs).mpr ⟨a, ha, ?_⟩
          rw [mem_insert, mem_erase]
          rintro (h1 | ⟨h1, -⟩)
          · exact hne h1
          · exact h1 rfl
        · obtain ⟨hQ2, hter2⟩ := single_cover D hQ hbW'
          rw [insert_erase hbW] at hQ2
          apply hmin _ hQ2
          rw [hter2]
          have hs : insert b (ter Q) ⊆ ter P := insert_subset hb hsub'
          refine (ssubset_iff_of_subset hs).mpr ⟨a, ha, ?_⟩
          rw [mem_insert]
          rintro (h1 | h1)
          · exact hne h1
          · exact haQ h1
    have hlt : (W.erase b).card < n := by
      rw [card_erase_of_mem hbW]
      have := card_pos.mpr ⟨b, hbW⟩
      omega
    obtain ⟨S, hS, hcard⟩ := ih _ hlt (W.erase b) rfl _ hP' hmin'
    refine ⟨S, hS, ?_⟩
    have hnot : v :: tb ∉ P.erase (b :: v :: tb) := by
      intro hm
      obtain ⟨hne', hmP⟩ := mem_erase.mp hm
      exact hP.disj _ hmP _ hLb hne' v (List.mem_cons.mpr (Or.inl rfl))
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    rw [card_insert_of_notMem hnot, card_erase_of_mem hLb] at hcard
    have := card_pos.mpr ⟨_, hLb⟩
    omega

theorem to_fin [Fintype V] {P : Finset (List V)} (h : IsCover D Finset.univ P) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧ N = P.card := by
  set L := P.toList with hL
  have hmemL : ∀ l, l ∈ L ↔ l ∈ P := fun l => Finset.mem_toList
  have hgP : ∀ j : Fin L.length, L.get j ∈ P := fun j => (hmemL _).mp (List.get_mem L j)
  have hpos : ∀ j : Fin L.length, 0 < (L.get j).reverse.length := by
    intro j
    rw [List.length_reverse]
    exact List.length_pos_of_ne_nil (h.ne _ (hgP j))
  refine ⟨L.length, fun j => (L.get j).reverse.length - 1,
    fun j i => (L.get j).reverse[i.val]'(by
      have h1 := hpos j
      have h2 : i.val < (L.get j).reverse.length - 1 + 1 := i.isLt
      omega), ?_, ?_, ?_⟩
  · intro j
    unfold IsDirectedPath
    refine ⟨?_, ?_⟩
    · intro i i' hii
      have hnd : (L.get j).reverse.Nodup := List.nodup_reverse.mpr (h.nodup _ (hgP j))
      exact Fin.ext ((hnd.getElem_inj_iff).mp hii)
    · intro i
      have hc : (L.get j).reverse.IsChain D.Adj := List.isChain_reverse.mpr (h.chain _ (hgP j))
      have h2 : i.val < (L.get j).reverse.length - 1 := i.isLt
      exact hc.getElem i.val (by have := hpos j; omega)
  · intro v
    obtain ⟨l, hl, hv⟩ := (h.cov v).mp (Finset.mem_univ v)
    obtain ⟨j, hj⟩ := List.get_of_mem ((hmemL l).mpr hl)
    have hv' : v ∈ (L.get j).reverse := by
      rw [hj, List.mem_reverse]
      exact hv
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv'
    refine ⟨⟨j, ⟨i, by show i < (L.get j).reverse.length - 1 + 1; have := hpos j; omega⟩⟩, hiv, ?_⟩
    rintro ⟨j', i'⟩ hy
    simp only at hy
    have hjj : j' = j := by
      by_contra hne
      have hne' : L.get j' ≠ L.get j := by
        intro he
        exact hne ((Finset.nodup_toList P).get_inj_iff.mp he)
      have hv1 : v ∈ L.get j' := by
        rw [← List.mem_reverse, ← hy]
        exact List.getElem_mem _
      have hv2 : v ∈ L.get j := by
        rw [← List.mem_reverse]
        exact hv'
      exact h.disj _ (hgP j') _ (hgP j) hne' v hv1 hv2
    subst hjj
    have hnd : (L.get j').reverse.Nodup := List.nodup_reverse.mpr (h.nodup _ (hgP j'))
    have hii : i'.val = i := (hnd.getElem_inj_iff).mp (hy.trans hiv.symm)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hii))
  · simp [hL]

end

end OMA.P_LBR3H1

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R3.H1 := by
  intro V _ D hloop k hk
  subst hk
  classical
  obtain ⟨P, hP, hmin⟩ := OMA.P_LBR3H1.exists_min D _ _
    (OMA.P_LBR3H1.triv_cover D Finset.univ) le_rfl
  obtain ⟨S, hS, hcard⟩ := OMA.P_LBR3H1.gm D hloop _ Finset.univ rfl P hP hmin
  obtain ⟨N, len, p, hp, huniq, hN⟩ := OMA.P_LBR3H1.to_fin D hP
  refine ⟨N, len, p, hp, huniq, S, fun _ => 0, ?_, ?_⟩
  · intro u hu v hv hadj
    exact absurd hadj (hS u hu v hv)
  · have hsum : ∑ j, min (len j + 1) 1 = N := by
      calc ∑ j, min (len j + 1) 1 = ∑ _j : Fin N, 1 :=
            Finset.sum_congr rfl (fun j _ => by omega)
        _ = N := by simp
    rw [hsum, hN]
    exact hcard
