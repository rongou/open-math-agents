import OMAReductions.R_opg_domination_in_cubic_graphs_R1_H2_R1
import Mathlib

section H1Proof
open Classical
open OMA.S_opg_domination_in_cubic_graphs


namespace H1Base
variable {V : Type*} [Fintype V] [DecidableEq V]
def DiamondFree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1
def P3Cut (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, S.Nonempty → 3 ≤ ∑ v ∈ S, (3 - (G.neighborFinset v ∩ S).card)
theorem cubic_even_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  rw [h3] at hsum
  have hev : Even (3 * Fintype.card V) := ⟨G.edgeFinset.card, by omega⟩
  rcases Nat.even_mul.mp hev with ⟨k, hk⟩ | hve
  · omega
  · exact hve
theorem three_conn_cubic_diamond_free (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    (hgt4 : 4 < Fintype.card V) : DiamondFree G := by
  intro u v huv
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  rcases Finset.mem_inter.mp hx with ⟨hux, hvx⟩
  rcases Finset.mem_inter.mp hy with ⟨huy, hvy⟩
  rw [SimpleGraph.mem_neighborFinset] at hux hvx huy hvy
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := G.ne_of_adj huy
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  let Q : Finset V := {u, v, x, y}
  have hQcard : Q.card ≤ 4 := by
    calc Q.card ≤ ({v, x, y} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({x, y} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({y} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hne : (Finset.univ \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := (Finset.card_le_card hsub).trans hQcard
    simp at this
    omega
  obtain ⟨w, hw⟩ := hne
  have hwQ : w ∉ Q := (Finset.mem_sdiff.mp hw).2
  have hwu : w ≠ u := fun h => hwQ (by simp [Q, h])
  have hwv : w ≠ v := fun h => hwQ (by simp [Q, h])
  have hwx : w ≠ x := fun h => hwQ (by simp [Q, h])
  have hwy : w ≠ y := fun h => hwQ (by simp [Q, h])
  let S : Finset V := {x, y}
  have hScard : S.card < 3 := by
    have : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hc := hconn.2 S hScard
  have hu_mem : u ∈ (↑S : Set V)ᶜ := by simp [S, hux_ne, huy_ne]
  have hw_mem : w ∈ (↑S : Set V)ᶜ := by simp [S, hwx, hwy]
  have hNu : G.neighborFinset u = {v, x, y} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u]
      · simp [hxy]
      · simp [hvx_ne, hvy_ne]
  have hNv : G.neighborFinset v = {u, x, y} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact huv.symm
      · exact hvx
      · exact hvy
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
      · simp [hxy]
      · simp [hux_ne, huy_ne]
  obtain ⟨p⟩ := hc.preconnected ⟨u, hu_mem⟩ ⟨w, hw_mem⟩
  have hstay : ∀ {a b : {z : V // z ∈ (↑S : Set V)ᶜ}}
      (q : (G.induce (↑S : Set V)ᶜ).Walk a b),
      (a.1 = u ∨ a.1 = v) → (b.1 = u ∨ b.1 = v) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hac q ih =>
      intro ha
      apply ih
      have hc_not_S : c.1 ≠ x ∧ c.1 ≠ y := by
        have := c.2
        simp [S] at this
        exact this
      rcases ha with ha | ha
      · have hmem : c.1 ∈ G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset, ← ha]
          exact hac
        rw [hNu] at hmem
        simp [hc_not_S.1, hc_not_S.2] at hmem
        exact Or.inr hmem
      · have hmem : c.1 ∈ G.neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset, ← ha]
          exact hac
        rw [hNv] at hmem
        simp [hc_not_S.1, hc_not_S.2] at hmem
        exact Or.inl hmem
  rcases hstay p (Or.inl rfl) with h | h
  · exact hwu h
  · exact hwv h
theorem three_conn_cubic_p3cut_proper (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    (A : Finset V) (hA : A ≠ Finset.univ) : P3Cut (G.induce (A : Set V)) := by
  have hproper : ∀ C : Finset V, C.Nonempty → C ≠ Finset.univ →
      3 ≤ ∑ v ∈ C, (3 - (G.neighborFinset v ∩ C).card) := by
    intro C hCne hCprop
    have hdiff : ∀ v ∈ C, 3 - (G.neighborFinset v ∩ C).card = (G.neighborFinset v \ C).card := by
      intro v _
      have hcard := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v] at hcard
      omega
    rw [Finset.sum_congr rfl hdiff]
    by_contra hlt
    push Not at hlt
    let Bout : Finset V := C.biUnion fun v => G.neighborFinset v \ C
    have hBout_card : Bout.card ≤ ∑ v ∈ C, (G.neighborFinset v \ C).card := Finset.card_biUnion_le
    have hBout_lt : Bout.card < 3 := lt_of_le_of_lt hBout_card hlt
    by_cases hcover : C ∪ Bout = Finset.univ
    · have hVdiff : (Finset.univ \ C).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hCprop (Finset.eq_univ_iff_forall.mpr fun x => by
          by_contra hx
          have : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hemp] at this; exact Finset.notMem_empty x this)
      have hsub : Finset.univ \ C ⊆ Bout := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨_, hxC⟩
        have hxU : x ∈ C ∪ Bout := by rw [hcover]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hxU with h | h
        · exact absurd h hxC
        · exact h
      have hk_le : (Finset.univ \ C).card ≤ 2 := by
        have := Finset.card_le_card hsub
        omega
      have hk_pos : 1 ≤ (Finset.univ \ C).card := Finset.one_le_card.mpr hVdiff
      have hbi : ∑ v ∈ C, (G.neighborFinset v \ C).card =
          ∑ w ∈ Finset.univ \ C, (G.neighborFinset w ∩ C).card := by
        have h1 : ∀ v ∈ C, (G.neighborFinset v \ C).card =
            ∑ w ∈ Finset.univ \ C, if G.Adj v w then 1 else 0 := by
          intro v _
          rw [← Finset.card_filter]
          congr 1; ext w
          simp [SimpleGraph.mem_neighborFinset, and_comm]
        have h2 : ∀ w ∈ Finset.univ \ C, (G.neighborFinset w ∩ C).card =
            ∑ v ∈ C, if G.Adj v w then 1 else 0 := by
          intro w _
          rw [← Finset.card_filter]
          congr 1; ext v
          simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
      rw [hbi] at hlt
      have hlb : ∀ w ∈ Finset.univ \ C, 4 - (Finset.univ \ C).card ≤ (G.neighborFinset w ∩ C).card := by
        intro w hw
        have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset w) C
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq w] at hpart
        have hsub2 : G.neighborFinset w \ C ⊆ (Finset.univ \ C).erase w := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hadj, hzC⟩
          rw [SimpleGraph.mem_neighborFinset] at hadj
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩⟩
        have hle2 := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hw] at hle2
        omega
      have hsum_lb : (Finset.univ \ C).card * (4 - (Finset.univ \ C).card) ≤
          ∑ w ∈ Finset.univ \ C, (G.neighborFinset w ∩ C).card := by
        calc (Finset.univ \ C).card * (4 - (Finset.univ \ C).card)
            = ∑ _w ∈ Finset.univ \ C, (4 - (Finset.univ \ C).card) := by simp
          _ ≤ ∑ w ∈ Finset.univ \ C, (G.neighborFinset w ∩ C).card := Finset.sum_le_sum hlb
      have hk3 : 3 ≤ (Finset.univ \ C).card * (4 - (Finset.univ \ C).card) := by
        have h12 : (Finset.univ \ C).card = 1 ∨ (Finset.univ \ C).card = 2 := by omega
        rcases h12 with h1 | h2
        · simp [h1]
        · simp [h2]
      omega
    · have hw_ex : ∃ w : V, w ∉ C ∪ Bout := by
        by_contra hall
        push Not at hall
        exact hcover (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨w, hw⟩ := hw_ex
      have hwC : w ∉ C := fun h => hw (Finset.mem_union_left _ h)
      have hwB : w ∉ Bout := fun h => hw (Finset.mem_union_right _ h)
      obtain ⟨u, huC⟩ := hCne
      have huB : u ∉ Bout := by
        intro hu
        rcases Finset.mem_biUnion.mp hu with ⟨_, _, hmem⟩
        exact (Finset.mem_sdiff.mp hmem).2 huC
      have hc := hconn.2 Bout hBout_lt
      obtain ⟨p⟩ := hc.preconnected ⟨u, by simpa using huB⟩ ⟨w, by simpa using hwB⟩
      have hstay : ∀ {a b : {z : V // z ∈ (↑Bout : Set V)ᶜ}}
          (q : (G.induce (↑Bout : Set V)ᶜ).Walk a b), a.1 ∈ C → b.1 ∈ C := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a c b hac q ih =>
          intro haC
          apply ih
          by_contra hcC
          have hcB : c.1 ∈ Bout := Finset.mem_biUnion.mpr ⟨a.1, haC,
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hac, hcC⟩⟩
          exact c.2 hcB
      exact hwC (hstay p huC)
  intro S hS
  let f : {x : V // x ∈ (A : Set V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S' : Finset V := S.map f
  have hS'ne : S'.Nonempty := hS.map
  have hS'sub : S' ⊆ A := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨v, _, rfl⟩
    exact v.2
  have hS'prop : S' ≠ Finset.univ := fun heq => hA (Finset.eq_univ_iff_forall.mpr fun x =>
    hS'sub (by rw [heq]; exact Finset.mem_univ x))
  have h3 := hproper S' hS'ne hS'prop
  have hsum : ∑ v ∈ S, (3 - ((G.induce (A : Set V)).neighborFinset v ∩ S).card) =
      ∑ x ∈ S', (3 - (G.neighborFinset x ∩ S').card) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwS⟩
      rw [SimpleGraph.mem_neighborFinset] at hadj
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,
        Finset.mem_map.mpr ⟨w, hwS, rfl⟩⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hadj, hxS'⟩
      rcases Finset.mem_map.mp hxS' with ⟨w, hwS, rfl⟩
      exact ⟨w, Finset.mem_inter.mpr ⟨((G.induce (A : Set V)).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hadj), hwS⟩, rfl⟩
  omega
theorem small_cubic_dom (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hpos : 0 < Fintype.card V) (hle8 : Fintype.card V ≤ 8) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let N₀ : Finset V := insert v₀ (G.neighborFinset v₀)
  have hN₀card : N₀.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v₀]
  have hge4 : 4 ≤ Fintype.card V := by
    have := Finset.card_le_univ N₀
    omega
  have hev := cubic_even_card G hreg
  have hcases : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 := by
    rcases hev with ⟨k, hk⟩; omega
  let R : Finset V := Finset.univ \ N₀
  have hRcard : R.card = Fintype.card V - 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN₀card]
  rcases hcases with h4 | h6 | h8
  · refine ⟨{v₀}, ?_, by simp; omega⟩
    intro v
    have hN₀univ : N₀ = Finset.univ := Finset.eq_univ_of_card N₀ (by omega)
    have hv : v ∈ N₀ := by rw [hN₀univ]; exact Finset.mem_univ v
    rcases Finset.mem_insert.mp hv with rfl | hadj
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr ⟨v₀, Finset.mem_singleton_self _, ((G.mem_neighborFinset _ _).mp hadj).symm⟩
  · have hR2 : R.card = 2 := by omega
    obtain ⟨u, huR, w, hwR, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hR_eq : R = {u, w} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw, hR2]
    by_cases hadj_uw : G.Adj u w
    · refine ⟨{v₀, u}, ?_, (Finset.card_insert_le _ _).trans (by simp; omega)⟩
      intro z
      by_cases hzN : z ∈ N₀
      · rcases Finset.mem_insert.mp hzN with rfl | hzv
        · exact Or.inl (by simp)
        · exact Or.inr ⟨v₀, by simp, ((G.mem_neighborFinset _ _).mp hzv).symm⟩
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩
        rw [hR_eq] at hzR
        rcases Finset.mem_insert.mp hzR with rfl | hzw
        · exact Or.inl (by simp)
        · rw [Finset.mem_singleton.mp hzw]
          exact Or.inr ⟨u, by simp, hadj_uw.symm⟩
    · have hNu : G.neighborFinset u = G.neighborFinset v₀ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          have hzu : G.Adj u z := (G.mem_neighborFinset _ _).mp hz
          have hz_ne_u : z ≠ u := (G.ne_of_adj hzu).symm
          have hz_ne_w : z ≠ w := fun h => hadj_uw (h ▸ hzu)
          have hz_not_R : z ∉ R := by rw [hR_eq]; simp [hz_ne_u, hz_ne_w]
          have hzN : z ∈ N₀ := by
            by_contra h
            exact hz_not_R (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩)
          rcases Finset.mem_insert.mp hzN with rfl | hzv
          · exfalso
            have huN : u ∈ N₀ := Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hzu.symm)
            exact (Finset.mem_sdiff.mp huR).2 huN
          · exact hzv
        · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
            hreg.degree_eq v₀, hreg.degree_eq u]
      have hNw : G.neighborFinset w = G.neighborFinset v₀ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          have hzw : G.Adj w z := (G.mem_neighborFinset _ _).mp hz
          have hz_ne_w : z ≠ w := (G.ne_of_adj hzw).symm
          have hz_ne_u : z ≠ u := fun h => hadj_uw (h ▸ hzw.symm)
          have hz_not_R : z ∉ R := by rw [hR_eq]; simp [hz_ne_u, hz_ne_w]
          have hzN : z ∈ N₀ := by
            by_contra h
            exact hz_not_R (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩)
          rcases Finset.mem_insert.mp hzN with rfl | hzv
          · exfalso
            have hwN : w ∈ N₀ := Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hzw.symm)
            exact (Finset.mem_sdiff.mp hwR).2 hwN
          · exact hzv
        · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
            hreg.degree_eq v₀, hreg.degree_eq w]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v₀]; omega :
          0 < (G.neighborFinset v₀).card)
      refine ⟨{x, u}, ?_, (Finset.card_insert_le _ _).trans (by simp; omega)⟩
      intro z
      by_cases hzN : z ∈ N₀
      · rcases Finset.mem_insert.mp hzN with rfl | hzv
        · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset _ _).mp hx⟩
        · rw [← hNu] at hzv
          exact Or.inr ⟨u, by simp, ((G.mem_neighborFinset _ _).mp hzv).symm⟩
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩
        rw [hR_eq] at hzR
        rcases Finset.mem_insert.mp hzR with rfl | hzw
        · exact Or.inl (by simp)
        · rw [Finset.mem_singleton.mp hzw]
          rw [← hNw] at hx
          exact Or.inr ⟨x, by simp, (G.mem_neighborFinset _ _).mp hx⟩
  · have hR4 : R.card = 4 := by omega
    have hcross : ∑ r ∈ R, (G.neighborFinset r ∩ N₀).card ≤ 6 := by
      have hbi : ∑ r ∈ R, (G.neighborFinset r ∩ N₀).card =
          ∑ x ∈ G.neighborFinset v₀, (G.neighborFinset x ∩ R).card := by
        have h1 : ∀ r ∈ R, (G.neighborFinset r ∩ N₀).card =
            ∑ x ∈ G.neighborFinset v₀, if G.Adj r x then 1 else 0 := by
          intro r hr
          rw [← Finset.card_filter]
          congr 1; ext x
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
          constructor
          · rintro ⟨hrx, hxN⟩
            rcases Finset.mem_insert.mp hxN with rfl | hxv
            · exfalso
              exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hrx.symm))
            · exact ⟨(G.mem_neighborFinset _ _).mp hxv, hrx⟩
          · rintro ⟨hxv, hrx⟩
            exact ⟨hrx, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxv)⟩
        have h2 : ∀ x ∈ G.neighborFinset v₀, (G.neighborFinset x ∩ R).card =
            ∑ r ∈ R, if G.Adj r x then 1 else 0 := by
          intro x _
          rw [← Finset.card_filter]
          congr 1; ext r
          simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
      rw [hbi]
      have hle2 : ∀ x ∈ G.neighborFinset v₀, (G.neighborFinset x ∩ R).card ≤ 2 := by
        intro x hx
        have hxv : v₀ ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm
        have hsub : G.neighborFinset x ∩ R ⊆ (G.neighborFinset x).erase v₀ := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hxz, hzR⟩
          refine Finset.mem_erase.mpr ⟨?_, hxz⟩
          rintro rfl
          exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_insert_self _ _)
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxv, SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq x] at this
        omega
      calc ∑ x ∈ G.neighborFinset v₀, (G.neighborFinset x ∩ R).card
          ≤ ∑ _x ∈ G.neighborFinset v₀, 2 := Finset.sum_le_sum hle2
        _ = 6 := by
          simp [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v₀]
    have hin : 6 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ R).card := by
      have hpart : ∀ r ∈ R, (G.neighborFinset r ∩ N₀).card + (G.neighborFinset r ∩ R).card = 3 := by
        intro r _
        have hdisj : Disjoint (G.neighborFinset r ∩ N₀) (G.neighborFinset r ∩ R) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2
        have hunion : (G.neighborFinset r ∩ N₀) ∪ (G.neighborFinset r ∩ R) = G.neighborFinset r := by
          ext z
          simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq r]
      have htot : ∑ r ∈ R, ((G.neighborFinset r ∩ N₀).card + (G.neighborFinset r ∩ R).card) = 12 := by
        rw [Finset.sum_congr rfl hpart]; simp [hR4]
      rw [Finset.sum_add_distrib] at htot
      omega
    have hex : ∃ u ∈ R, 2 ≤ (G.neighborFinset u ∩ R).card := by
      by_contra hall
      push Not at hall
      have hle4 : ∑ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 4 := by
        calc ∑ r ∈ R, (G.neighborFinset r ∩ R).card
            ≤ ∑ _r ∈ R, 1 := Finset.sum_le_sum fun r hr => Nat.lt_succ_iff.mp (hall r hr)
          _ = 4 := by simp [hR4]
      omega
    obtain ⟨u, huR, hu2⟩ := hex
    let Rem : Finset V := R \ insert u (G.neighborFinset u ∩ R)
    have hRem : Rem.card ≤ 1 := by
      have hsub : insert u (G.neighborFinset u ∩ R) ⊆ R := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact huR
        · exact (Finset.mem_inter.mp hz).2
      have hcard : (insert u (G.neighborFinset u ∩ R)).card = (G.neighborFinset u ∩ R).card + 1 :=
        Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset])
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]
      omega
    by_cases hRem0 : Rem = ∅
    · refine ⟨{v₀, u}, ?_, (Finset.card_insert_le _ _).trans (by simp; omega)⟩
      intro z
      by_cases hzN : z ∈ N₀
      · rcases Finset.mem_insert.mp hzN with rfl | hzv
        · exact Or.inl (by simp)
        · exact Or.inr ⟨v₀, by simp, ((G.mem_neighborFinset _ _).mp hzv).symm⟩
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩
        have hz_not_Rem : z ∉ Rem := by rw [hRem0]; exact Finset.notMem_empty z
        have hzU : z ∈ insert u (G.neighborFinset u ∩ R) := by
          by_contra h
          exact hz_not_Rem (Finset.mem_sdiff.mpr ⟨hzR, h⟩)
        rcases Finset.mem_insert.mp hzU with rfl | hzu
        · exact Or.inl (by simp)
        · exact Or.inr ⟨u, by simp, ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hzu).1).symm⟩
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hRem0
      have hRem_eq : Rem = {b} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb) (by simpa using hRem)
      refine ⟨{v₀, u, b}, ?_, ?_⟩
      · intro z
        by_cases hzN : z ∈ N₀
        · rcases Finset.mem_insert.mp hzN with rfl | hzv
          · exact Or.inl (by simp)
          · exact Or.inr ⟨v₀, by simp, ((G.mem_neighborFinset _ _).mp hzv).symm⟩
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩
          by_cases hzU : z ∈ insert u (G.neighborFinset u ∩ R)
          · rcases Finset.mem_insert.mp hzU with rfl | hzu
            · exact Or.inl (by simp)
            · exact Or.inr ⟨u, by simp, ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hzu).1).symm⟩
          · have hzRem : z ∈ Rem := Finset.mem_sdiff.mpr ⟨hzR, hzU⟩
            rw [hRem_eq, Finset.mem_singleton] at hzRem
            subst hzRem
            exact Or.inl (by simp)
      · calc ({v₀, u, b} : Finset V).card
            ≤ ({u, b} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({b} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
          _ ≤ (Fintype.card V + 2) / 3 := by omega
end H1Base

namespace H1Vdp
open H1Base
variable {V : Type*} [Fintype V] [DecidableEq V]
structure IsVdpCover (G : SimpleGraph V) (S : List (List V)) : Prop where
  nonempty : ∀ p ∈ S, p ≠ []
  chain : ∀ p ∈ S, p.IsChain G.Adj
  nodup_flatten : S.flatten.Nodup
  cover : ∀ v : V, v ∈ S.flatten
def pathWaste (L : ℕ) : ℕ :=
  if L % 3 = 0 then 0 else if L % 3 = 1 then 2 else 1
theorem three_mul_ceil_div_three (L : ℕ) :
    3 * ((L + 2) / 3) = L + pathWaste L := by
  unfold pathWaste; split_ifs <;> omega
def vdpWaste (S : List (List V)) : ℕ :=
  (S.map (fun p => pathWaste p.length)).sum
def vdpCount (S : List (List V)) : ℕ := S.length
def vdpN2 (S : List (List V)) : ℕ :=
  (S.filter (fun p => decide (p.length % 3 = 2))).length
def vdpS0 (S : List (List V)) : ℕ :=
  ((S.filter (fun p => decide (p.length % 3 = 0))).map List.length).sum
def vdpS1 (S : List (List V)) : ℕ :=
  ((S.filter (fun p => decide (p.length % 3 = 1))).map List.length).sum
def ksKey (M : ℕ) (S : List (List V)) : ℕ :=
  (((vdpWaste S * M + vdpCount S) * M + vdpN2 S) * M + vdpS0 S) * M + vdpS1 S
def IsOptimalVdp (G : SimpleGraph V) (S : List (List V)) : Prop :=
  IsVdpCover G S ∧
    ∀ S' : List (List V), IsVdpCover G S' →
      ksKey (2 * Fintype.card V + 2) S ≤ ksKey (2 * Fintype.card V + 2) S'
theorem IsVdpCover.flatten_length {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : S.flatten.length = Fintype.card V := by
  have h1 : S.flatten.toFinset = Finset.univ := by
    ext v; simp [hS.cover v]
  rw [← List.toFinset_card_of_nodup hS.nodup_flatten, h1, Finset.card_univ]
theorem IsVdpCover.sum_lengths {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : (S.map List.length).sum = Fintype.card V := by
  rw [← List.length_flatten, hS.flatten_length]
theorem IsVdpCover.nodup_mem {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) {p : List V} (hp : p ∈ S) : p.Nodup :=
  (List.nodup_flatten.mp hS.nodup_flatten).1 p hp
theorem IsVdpCover.length_le_card {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : S.length ≤ Fintype.card V := by
  have haux : ∀ (L : List (List V)), (∀ p ∈ L, p ≠ []) → L.length ≤ (L.map List.length).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hp : 1 ≤ p.length := List.length_pos_of_ne_nil (hL p (by simp))
      have hps := ih (fun q hq => hL q (by simp [hq]))
      omega
  linarith [haux S hS.nonempty, hS.sum_lengths]
theorem IsVdpCover.vdpCount_lt {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : vdpCount S < 2 * Fintype.card V + 2 := by
  unfold vdpCount; linarith [hS.length_le_card]
theorem IsVdpCover.vdpN2_lt {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : vdpN2 S < 2 * Fintype.card V + 2 := by
  unfold vdpN2
  have h1 := List.length_filter_le (fun p : List V => decide (p.length % 3 = 2)) S
  linarith [hS.length_le_card]
private theorem sum_filter_length_le (f : List V → Bool) (S : List (List V)) :
    ((S.filter f).map List.length).sum ≤ (S.map List.length).sum := by
  induction S with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases f p <;> simp <;> omega
theorem IsVdpCover.vdpS0_lt {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : vdpS0 S < 2 * Fintype.card V + 2 := by
  unfold vdpS0
  have h1 := sum_filter_length_le (fun p : List V => decide (p.length % 3 = 0)) S
  linarith [hS.sum_lengths]
theorem IsVdpCover.vdpS1_lt {G : SimpleGraph V} {S : List (List V)}
    (hS : IsVdpCover G S) : vdpS1 S < 2 * Fintype.card V + 2 := by
  unfold vdpS1
  have h1 := sum_filter_length_le (fun p : List V => decide (p.length % 3 = 1)) S
  linarith [hS.sum_lengths]
private theorem lex2_lt {M a b c d : ℕ} (hc : c < M) (hab : a < b) :
    a * M + c < b * M + d := by
  have : (a + 1) * M ≤ b * M := Nat.mul_le_mul_right M hab
  nlinarith
theorem ksKey_lt_of_lex {M a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ}
    (ha2 : a2 < M) (ha3 : a3 < M) (ha4 : a4 < M) (ha5 : a5 < M)
    (_hb2 : b2 < M) (_hb3 : b3 < M) (_hb4 : b4 < M) (_hb5 : b5 < M)
    (hlex : a1 < b1 ∨
      (a1 = b1 ∧ (a2 < b2 ∨
      (a2 = b2 ∧ (a3 < b3 ∨
      (a3 = b3 ∧ (a4 < b4 ∨
      (a4 = b4 ∧ a5 < b5)))))))) :
    (((a1 * M + a2) * M + a3) * M + a4) * M + a5 <
    (((b1 * M + b2) * M + b3) * M + b4) * M + b5 := by
  rcases hlex with h1 | ⟨rfl, h2 | ⟨rfl, h3 | ⟨rfl, h4 | ⟨rfl, h5⟩⟩⟩⟩
  · exact lex2_lt ha5 (lex2_lt ha4 (lex2_lt ha3 (lex2_lt ha2 h1)))
  · exact lex2_lt ha5 (lex2_lt ha4 (lex2_lt ha3 (by omega)))
  · exact lex2_lt ha5 (lex2_lt ha4 (by omega))
  · exact lex2_lt ha5 (by omega)
  · omega
theorem IsOptimalVdp.not_lex_lt {G : SimpleGraph V} {S S' : List (List V)}
    (hopt : IsOptimalVdp G S) (hS' : IsVdpCover G S')
    (hlex : vdpWaste S' < vdpWaste S ∨
      (vdpWaste S' = vdpWaste S ∧ (vdpCount S' < vdpCount S ∨
      (vdpCount S' = vdpCount S ∧ (vdpN2 S' < vdpN2 S ∨
      (vdpN2 S' = vdpN2 S ∧ (vdpS0 S' < vdpS0 S ∨
      (vdpS0 S' = vdpS0 S ∧ vdpS1 S' < vdpS1 S)))))))) : False := by
  have hle := hopt.2 S' hS'
  have hlt := ksKey_lt_of_lex
    hS'.vdpCount_lt hS'.vdpN2_lt hS'.vdpS0_lt hS'.vdpS1_lt
    hopt.1.vdpCount_lt hopt.1.vdpN2_lt hopt.1.vdpS0_lt hopt.1.vdpS1_lt hlex
  unfold ksKey at hle
  omega
theorem exists_vdp_cover (G : SimpleGraph V) : ∃ S : List (List V), IsVdpCover G S := by
  refine ⟨(Finset.univ : Finset V).toList.map (fun v => [v]), ?_⟩
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
    simp
  · intro p hp
    rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
    simp
  · have hflat : ((Finset.univ : Finset V).toList.map (fun v => [v])).flatten =
        (Finset.univ : Finset V).toList := by
      induction (Finset.univ : Finset V).toList with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [hflat]
    exact Finset.nodup_toList _
  · intro v
    have hflat : ((Finset.univ : Finset V).toList.map (fun v => [v])).flatten =
        (Finset.univ : Finset V).toList := by
      induction (Finset.univ : Finset V).toList with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [hflat]
    exact Finset.mem_toList.mpr (Finset.mem_univ v)
theorem exists_optimal_vdp (G : SimpleGraph V) : ∃ S : List (List V), IsOptimalVdp G S := by
  classical
  let M := 2 * Fintype.card V + 2
  have hex : ∃ k : ℕ, ∃ S : List (List V), IsVdpCover G S ∧ ksKey M S = k := by
    obtain ⟨S, hS⟩ := exists_vdp_cover G
    exact ⟨ksKey M S, S, hS, rfl⟩
  obtain ⟨S, hS, hEq⟩ := Nat.find_spec hex
  refine ⟨S, hS, ?_⟩
  intro S' hS'
  rw [hEq]
  exact Nat.find_min' hex ⟨S', hS', rfl⟩
theorem vdpWaste_cons (p : List V) (S : List (List V)) :
    vdpWaste (p :: S) = pathWaste p.length + vdpWaste S := rfl
theorem vdpCount_cons (p : List V) (S : List (List V)) :
    vdpCount (p :: S) = 1 + vdpCount S := by simp [vdpCount]; omega
theorem vdpN2_cons (p : List V) (S : List (List V)) :
    vdpN2 (p :: S) = (if p.length % 3 = 2 then 1 else 0) + vdpN2 S := by
  by_cases h : p.length % 3 = 2 <;> simp [vdpN2, List.filter_cons, h] <;> omega
theorem vdpS0_cons (p : List V) (S : List (List V)) :
    vdpS0 (p :: S) = (if p.length % 3 = 0 then p.length else 0) + vdpS0 S := by
  unfold vdpS0; simp [List.filter_cons]; split_ifs <;> simp
theorem vdpS1_cons (p : List V) (S : List (List V)) :
    vdpS1 (p :: S) = (if p.length % 3 = 1 then p.length else 0) + vdpS1 S := by
  unfold vdpS1; simp [List.filter_cons]; split_ifs <;> simp
theorem IsVdpCover.perm_eq {G : SimpleGraph V} {S S' : List (List V)}
    (hperm : S.Perm S') :
    (IsVdpCover G S ↔ IsVdpCover G S') ∧
    vdpWaste S = vdpWaste S' ∧ vdpCount S = vdpCount S' ∧
    vdpN2 S = vdpN2 S' ∧ vdpS0 S = vdpS0 S' ∧ vdpS1 S = vdpS1 S' := by
  have hflat : S.flatten.Perm S'.flatten := hperm.flatten
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hS
    exact ⟨fun p hp => hS.nonempty p (hperm.mem_iff.mpr hp),
           fun p hp => hS.chain p (hperm.mem_iff.mpr hp),
           hflat.nodup_iff.mp hS.nodup_flatten,
           fun v => hflat.mem_iff.mp (hS.cover v)⟩
  · intro hS'
    exact ⟨fun p hp => hS'.nonempty p (hperm.mem_iff.mp hp),
           fun p hp => hS'.chain p (hperm.mem_iff.mp hp),
           hflat.nodup_iff.mpr hS'.nodup_flatten,
           fun v => hflat.mem_iff.mpr (hS'.cover v)⟩
  · exact (hperm.map _).sum_eq
  · exact hperm.length_eq
  · exact (hperm.filter _).length_eq
  · exact ((hperm.filter _).map _).sum_eq
  · exact ((hperm.filter _).map _).sum_eq
theorem exists_perm_cons {α : Type*} {x : α} {L : List α} (hx : x ∈ L) :
    ∃ R : List α, L.Perm (x :: R) := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hl
    · exact ⟨l, List.Perm.refl _⟩
    · obtain ⟨R, hR⟩ := ih hl
      exact ⟨a :: R, (List.Perm.cons a hR).trans (List.Perm.swap x a R)⟩
theorem exists_perm_cons_cons {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    ∃ R : List α, L.Perm (L[i] :: L[j] :: R) := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hj' : j' < l.length := by simpa using hj
        obtain ⟨R, hR⟩ := exists_perm_cons (List.getElem_mem hj')
        exact ⟨R, List.Perm.cons a hR⟩
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < l.length := by simpa using hi
        obtain ⟨R, hR⟩ := exists_perm_cons (List.getElem_mem hi')
        exact ⟨R, (List.Perm.cons a hR).trans (List.Perm.swap l[i'] a R)⟩
      | succ j' =>
        have hi' : i' < l.length := by simpa using hi
        have hj' : j' < l.length := by simpa using hj
        have hne' : i' ≠ j' := fun h => hne (by omega)
        obtain ⟨R, hR⟩ := ih hi' hj' hne'
        refine ⟨a :: R, ?_⟩
        exact (List.Perm.cons a hR).trans
          ((List.Perm.swap l[i'] a (l[j'] :: R)).trans
            (List.Perm.cons l[i'] (List.Perm.swap l[j'] a R)))
theorem vdp_replace_head {G : SimpleGraph V} {p p' : List V} {R : List (List V)}
    (hS : IsVdpCover G (p :: R))
    (hne : p' ≠ []) (hch : p'.IsChain G.Adj) (hnd : p'.Nodup)
    (hmem : ∀ v, v ∈ p' ↔ v ∈ p) :
    IsVdpCover G (p' :: R) ∧ p'.length = p.length ∧
    ∀ M, ksKey M (p' :: R) = ksKey M (p :: R) := by
  have hp_nd : p.Nodup := hS.nodup_mem (by simp)
  have hperm : p'.Perm p := (List.perm_ext_iff_of_nodup hnd hp_nd).mpr hmem
  have hlen : p'.length = p.length := hperm.length_eq
  have hflat : (p' :: R).flatten.Perm (p :: R).flatten := by
    simp only [List.flatten_cons]
    exact hperm.append_right _
  have hcov : IsVdpCover G (p' :: R) := by
    refine ⟨?_, ?_, hflat.nodup_iff.mpr hS.nodup_flatten,
            fun v => hflat.mem_iff.mpr (hS.cover v)⟩
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hqR
      · exact hne
      · exact hS.nonempty q (by simp [hqR])
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hqR
      · exact hch
      · exact hS.chain q (by simp [hqR])
  refine ⟨hcov, hlen, fun M => ?_⟩
  unfold ksKey
  simp only [vdpWaste_cons, vdpCount_cons, vdpN2_cons, vdpS0_cons, vdpS1_cons, hlen]
theorem isChain_reverse {G : SimpleGraph V} {p : List V} (h : p.IsChain G.Adj) :
    p.reverse.IsChain G.Adj := by
  induction p with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      rw [List.isChain_cons_cons] at h
      have ht : (b :: t).reverse.IsChain G.Adj := ih h.2
      rw [List.reverse_cons]
      have hne : (b :: t).reverse ≠ [] := by simp
      have hlast : (b :: t).reverse.getLast hne = b := by simp
      refine List.IsChain.append ht (by simp) ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      subst hx; subst hy
      rw [hlast]
      exact h.1.symm
theorem isChain_take {G : SimpleGraph V} {p : List V} (h : p.IsChain G.Adj) (n : ℕ) :
    (p.take n).IsChain G.Adj := by
  induction p generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n' =>
      cases l with
      | nil => simp
      | cons b t =>
        cases n' with
        | zero => simp
        | succ n'' =>
          rw [List.isChain_cons_cons] at h
          simp only [List.take_succ_cons]
          exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2 (n'' + 1)⟩
theorem isChain_drop {G : SimpleGraph V} {p : List V} (h : p.IsChain G.Adj) (n : ℕ) :
    (p.drop n).IsChain G.Adj := by
  induction p generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simpa using h
    | succ n' =>
      cases l with
      | nil => simp
      | cons b t =>
        rw [List.isChain_cons_cons] at h
        exact ih h.2 n'
theorem isChain_append_of_adj {G : SimpleGraph V} {p q : List V}
    (hp : p.IsChain G.Adj) (hq : q.IsChain G.Adj)
    (hpne : p ≠ []) (hqne : q ≠ [])
    (hadj : G.Adj (p.getLast hpne) (q.head hqne)) :
    (p ++ q).IsChain G.Adj := by
  refine List.IsChain.append hp hq ?_
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hpne, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hqne, Option.mem_some_iff] at hy
  subst hx; subst hy
  exact hadj
theorem vdp_merge_two {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hS : IsVdpCover G (p :: q :: R))
    (hpne : p ≠ []) (hqne : q ≠ [])
    (hadj : G.Adj (p.getLast hpne) (q.head hqne)) :
    IsVdpCover G ((p ++ q) :: R) := by
  have hflat : ((p ++ q) :: R).flatten = (p :: q :: R).flatten := by
    simp [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hrR
    · simp [hpne]
    · exact hS.nonempty r (by simp [hrR])
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hrR
    · exact isChain_append_of_adj (hS.chain p (by simp)) (hS.chain q (by simp)) hpne hqne hadj
    · exact hS.chain r (by simp [hrR])
  · rw [hflat]; exact hS.nodup_flatten
  · intro v; rw [hflat]; exact hS.cover v
theorem vdp_split_right {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hS : IsVdpCover G (p :: q :: R))
    (hpne : p ≠ []) {t : ℕ} (ht0 : 0 < t) (ht : t < q.length)
    (hadj : G.Adj (p.getLast hpne) q[t]) :
    IsVdpCover G ((p ++ q.drop t) :: q.take t :: R) := by
  have hqdrop_ne : q.drop t ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hqtake_ne : q.take t ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
  have hhead : (q.drop t).head hqdrop_ne = q[t] := by
    have h0 : 0 < (q.drop t).length := List.length_pos_of_ne_nil hqdrop_ne
    rw [List.head_eq_getElem_zero]
    simp
  have hperm : ((p ++ q.drop t) :: q.take t :: R).flatten.Perm (p :: q :: R).flatten := by
    simp only [List.flatten_cons]
    have hsplit : q = q.take t ++ q.drop t := (List.take_append_drop t q).symm
    have h1 : (p ++ q.drop t) ++ (q.take t ++ R.flatten) =
        p ++ (q.drop t ++ q.take t) ++ R.flatten := by simp [List.append_assoc]
    have h2 : p ++ (q ++ R.flatten) = p ++ (q.take t ++ q.drop t) ++ R.flatten := by
      conv_lhs => rw [hsplit]
      simp [List.append_assoc]
    rw [h1, h2]
    exact ((List.perm_append_comm.append_left p).append_right R.flatten)
  refine ⟨?_, ?_, hperm.nodup_iff.mpr hS.nodup_flatten,
          fun v => hperm.mem_iff.mpr (hS.cover v)⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · simp [hpne]
    · rcases List.mem_cons.mp hr1 with rfl | hrR
      · exact hqtake_ne
      · exact hS.nonempty r (by simp [hrR])
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact isChain_append_of_adj (hS.chain p (by simp))
        (isChain_drop (hS.chain q (by simp)) t) hpne hqdrop_ne (by rw [hhead]; exact hadj)
    · rcases List.mem_cons.mp hr1 with rfl | hrR
      · exact isChain_take (hS.chain q (by simp)) t
      · exact hS.chain r (by simp [hrR])
theorem vdp_split_left {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hS : IsVdpCover G (p :: q :: R))
    (hpne : p ≠ []) {t : ℕ} (ht : t + 1 < q.length)
    (hadj : G.Adj (p.getLast hpne) q[t]) :
    IsVdpCover G ((p ++ (q.take (t + 1)).reverse) :: q.drop (t + 1) :: R) := by
  have hqtake_ne : (q.take (t + 1)).reverse ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_reverse, List.length_take_of_le (by omega), List.length_nil] at this; omega
  have hqdrop_ne : q.drop (t + 1) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hhead : (q.take (t + 1)).reverse.head hqtake_ne = q[t] := by
    have hne' : q.take (t + 1) ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
    rw [List.head_reverse]
    rw [List.getLast_eq_getElem]
    have hlen : (q.take (t + 1)).length = t + 1 := List.length_take_of_le (by omega)
    simp [hlen]
  have hperm : ((p ++ (q.take (t + 1)).reverse) :: q.drop (t + 1) :: R).flatten.Perm
      (p :: q :: R).flatten := by
    simp only [List.flatten_cons]
    have hsplit : q = q.take (t + 1) ++ q.drop (t + 1) := (List.take_append_drop (t + 1) q).symm
    have h1 : (p ++ (q.take (t + 1)).reverse) ++ (q.drop (t + 1) ++ R.flatten) =
        p ++ ((q.take (t + 1)).reverse ++ q.drop (t + 1)) ++ R.flatten := by
      simp [List.append_assoc]
    have h2 : p ++ (q ++ R.flatten) =
        p ++ (q.take (t + 1) ++ q.drop (t + 1)) ++ R.flatten := by
      conv_lhs => rw [hsplit]
      simp [List.append_assoc]
    rw [h1, h2]
    exact (((List.reverse_perm _).append_right _).append_left p).append_right R.flatten
  refine ⟨?_, ?_, hperm.nodup_iff.mpr hS.nodup_flatten,
          fun v => hperm.mem_iff.mpr (hS.cover v)⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · simp [hpne]
    · rcases List.mem_cons.mp hr1 with rfl | hrR
      · exact hqdrop_ne
      · exact hS.nonempty r (by simp [hrR])
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact isChain_append_of_adj (hS.chain p (by simp))
        (isChain_reverse (isChain_take (hS.chain q (by simp)) (t + 1)))
        hpne hqtake_ne (by rw [hhead]; exact hadj)
    · rcases List.mem_cons.mp hr1 with rfl | hrR
      · exact isChain_drop (hS.chain q (by simp)) (t + 1)
      · exact hS.chain r (by simp [hrR])
theorem IsOptimalVdp.of_perm {G : SimpleGraph V} {S S' : List (List V)}
    (hopt : IsOptimalVdp G S) (hperm : S.Perm S') : IsOptimalVdp G S' := by
  have h := (IsVdpCover.perm_eq (G := G) hperm)
  refine ⟨h.1.mp hopt.1, fun T hT => ?_⟩
  have hkey : ksKey (2 * Fintype.card V + 2) S' = ksKey (2 * Fintype.card V + 2) S := by
    unfold ksKey
    rw [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  rw [hkey]
  exact hopt.2 T hT
theorem opt_no_last_adj_head {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hopt : IsOptimalVdp G (p :: q :: R))
    (hpne : p ≠ []) (hqne : q ≠ [])
    (hadj : G.Adj (p.getLast hpne) (q.head hqne)) : False := by
  have hS' := vdp_merge_two hopt.1 hpne hqne hadj
  apply hopt.not_lex_lt hS'
  have hw : pathWaste (p.length + q.length) ≤ pathWaste p.length + pathWaste q.length := by
    unfold pathWaste; split_ifs <;> omega
  have hW : vdpWaste ((p ++ q) :: R) ≤ vdpWaste (p :: q :: R) := by
    simp only [vdpWaste_cons, List.length_append]; omega
  have hC : vdpCount ((p ++ q) :: R) < vdpCount (p :: q :: R) := by
    simp only [vdpCount_cons]; omega
  rcases Nat.lt_or_eq_of_le hW with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Or.inl hC⟩
theorem opt_interior_index {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hopt : IsOptimalVdp G (p :: q :: R))
    (hpne : p ≠ []) {t : ℕ} (ht : t < q.length)
    (hadj : G.Adj (p.getLast hpne) q[t]) :
    0 < t ∧ t + 1 < q.length := by
  have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  constructor
  · by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    have hhead : q.head hqne = q[0] := List.head_eq_getElem_zero hqne
    exact opt_no_last_adj_head hopt hpne hqne (by rw [hhead]; exact hadj)
  · by_contra hlast
    have hte : t = q.length - 1 := by omega
    have hperm1 : (p :: q :: R).Perm (q :: p :: R) := List.Perm.swap q p R
    have hopt1 := hopt.of_perm hperm1
    have hrev := vdp_replace_head hopt1.1 (by simp [hqne]) (isChain_reverse (hopt1.1.chain q (by simp)))
      (List.nodup_reverse.mpr (hopt1.1.nodup_mem (by simp))) (by intro v; simp)
    have hopt2 : IsOptimalVdp G (q.reverse :: p :: R) := by
      refine ⟨hrev.1, fun T hT => ?_⟩
      rw [hrev.2.2]
      exact hopt1.2 T hT
    have hopt3 := hopt2.of_perm (List.Perm.swap p q.reverse R)
    have hqrev_ne : q.reverse ≠ [] := by simp [hqne]
    have hhead : q.reverse.head hqrev_ne = q[t] := by
      rw [List.head_reverse, List.getLast_eq_getElem]
      simp [hte]
    exact opt_no_last_adj_head hopt3 hpne hqrev_ne (by rw [hhead]; exact hadj)
theorem opt_B1 {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hopt : IsOptimalVdp G (p :: q :: R))
    (hpne : p ≠ []) (hp_mod : p.length % 3 ≠ 0)
    (hq_mod : q.length % 3 = 1)
    {t : ℕ} (ht : t < q.length) (hadj : G.Adj (p.getLast hpne) q[t]) : False := by
  obtain ⟨ht0, ht1⟩ := opt_interior_index hopt hpne ht hadj
  have hSr := vdp_split_right hopt.1 hpne ht0 ht hadj
  have hSl := vdp_split_left hopt.1 hpne ht1 hadj
  have hlen_r1 : (p ++ q.drop t).length = p.length + (q.length - t) := by simp
  have hlen_r2 : (q.take t).length = t := List.length_take_of_le (by omega)
  have hlen_l1 : (p ++ (q.take (t + 1)).reverse).length = p.length + (t + 1) := by
    simp [List.length_take_of_le (by omega : t + 1 ≤ q.length)]
  have hlen_l2 : (q.drop (t + 1)).length = q.length - (t + 1) := by simp
  have hcases : (p.length % 3 = 1 ∨ p.length % 3 = 2) ∧
      (t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) := by omega
  rcases hcases with ⟨hp1 | hp2, ht_0 | ht_1 | ht_2⟩
  ·
    apply hopt.not_lex_lt hSr
    left
    simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]
    split_ifs <;> omega
  ·
    apply hopt.not_lex_lt hSl
    left
    simp only [vdpWaste_cons, hlen_l1, hlen_l2, pathWaste]
    split_ifs <;> omega
  ·
    apply hopt.not_lex_lt hSr
    left
    simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]
    split_ifs <;> omega
  ·
    apply hopt.not_lex_lt hSr
    left
    simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]
    split_ifs <;> omega
  ·
    apply hopt.not_lex_lt hSr
    exact Or.inr ⟨by simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]; split_ifs <;> omega,
      Or.inr ⟨by simp [vdpCount_cons],
      Or.inr ⟨by simp only [vdpN2_cons, hlen_r1, hlen_r2]; split_ifs <;> omega,
      Or.inr ⟨by simp only [vdpS0_cons, hlen_r1, hlen_r2]; split_ifs <;> omega,
              by simp only [vdpS1_cons, hlen_r1, hlen_r2]; split_ifs <;> omega⟩⟩⟩⟩
  ·
    apply hopt.not_lex_lt hSl
    exact Or.inr ⟨by simp only [vdpWaste_cons, hlen_l1, hlen_l2, pathWaste]; split_ifs <;> omega,
      Or.inr ⟨by simp [vdpCount_cons],
      Or.inr ⟨by simp only [vdpN2_cons, hlen_l1, hlen_l2]; split_ifs <;> omega,
      Or.inr ⟨by simp only [vdpS0_cons, hlen_l1, hlen_l2]; split_ifs <;> omega,
              by simp only [vdpS1_cons, hlen_l1, hlen_l2]; split_ifs <;> omega⟩⟩⟩⟩
theorem opt_B2 {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hopt : IsOptimalVdp G (p :: q :: R))
    (hpne : p ≠ []) (hp_mod : p.length % 3 ≠ 0)
    (hq_mod : q.length % 3 = 0)
    {t : ℕ} (ht : t < q.length) (hadj : G.Adj (p.getLast hpne) q[t]) :
    t % 3 = 1 := by
  obtain ⟨ht0, ht1⟩ := opt_interior_index hopt hpne ht hadj
  by_contra hne1
  have hSr := vdp_split_right hopt.1 hpne ht0 ht hadj
  have hSl := vdp_split_left hopt.1 hpne ht1 hadj
  have hlen_r1 : (p ++ q.drop t).length = p.length + (q.length - t) := by simp
  have hlen_r2 : (q.take t).length = t := List.length_take_of_le (by omega)
  have hlen_l1 : (p ++ (q.take (t + 1)).reverse).length = p.length + (t + 1) := by
    simp [List.length_take_of_le (by omega : t + 1 ≤ q.length)]
  have hlen_l2 : (q.drop (t + 1)).length = q.length - (t + 1) := by simp
  have ht_cases : t % 3 = 0 ∨ t % 3 = 2 := by omega
  rcases ht_cases with ht_0 | ht_2
  ·
    apply hopt.not_lex_lt hSr
    exact Or.inr ⟨by simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]; split_ifs <;> omega,
      Or.inr ⟨by simp [vdpCount_cons],
      Or.inr ⟨by simp only [vdpN2_cons, hlen_r1, hlen_r2]; split_ifs <;> omega,
      Or.inl (by simp only [vdpS0_cons, hlen_r1, hlen_r2]; split_ifs <;> omega)⟩⟩⟩
  ·
    apply hopt.not_lex_lt hSl
    exact Or.inr ⟨by simp only [vdpWaste_cons, hlen_l1, hlen_l2, pathWaste]; split_ifs <;> omega,
      Or.inr ⟨by simp [vdpCount_cons],
      Or.inr ⟨by simp only [vdpN2_cons, hlen_l1, hlen_l2]; split_ifs <;> omega,
      Or.inl (by simp only [vdpS0_cons, hlen_l1, hlen_l2]; split_ifs <;> omega)⟩⟩⟩
theorem opt_B3 {G : SimpleGraph V} {p q : List V} {R : List (List V)}
    (hopt : IsOptimalVdp G (p :: q :: R))
    (hpne : p ≠ []) (hp_mod : p.length % 3 ≠ 0)
    (hq_mod : q.length % 3 = 2)
    {t : ℕ} (ht : t < q.length) (hadj : G.Adj (p.getLast hpne) q[t]) :
    t % 3 = 2 := by
  obtain ⟨ht0, ht1⟩ := opt_interior_index hopt hpne ht hadj
  by_contra hne2
  have hSr := vdp_split_right hopt.1 hpne ht0 ht hadj
  have hSl := vdp_split_left hopt.1 hpne ht1 hadj
  have hlen_r1 : (p ++ q.drop t).length = p.length + (q.length - t) := by simp
  have hlen_r2 : (q.take t).length = t := List.length_take_of_le (by omega)
  have hlen_l1 : (p ++ (q.take (t + 1)).reverse).length = p.length + (t + 1) := by
    simp [List.length_take_of_le (by omega : t + 1 ≤ q.length)]
  have hlen_l2 : (q.drop (t + 1)).length = q.length - (t + 1) := by simp
  have hcases : (p.length % 3 = 1 ∨ p.length % 3 = 2) ∧ (t % 3 = 0 ∨ t % 3 = 1) := by omega
  rcases hcases with ⟨hp1 | hp2, ht_0 | ht_1⟩
  ·
    apply hopt.not_lex_lt hSr
    left; simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]; split_ifs <;> omega
  ·
    apply hopt.not_lex_lt hSl
    left; simp only [vdpWaste_cons, hlen_l1, hlen_l2, pathWaste]; split_ifs <;> omega
  ·
    apply hopt.not_lex_lt hSr
    exact Or.inr ⟨by simp only [vdpWaste_cons, hlen_r1, hlen_r2, pathWaste]; split_ifs <;> omega,
      Or.inr ⟨by simp [vdpCount_cons],
      Or.inl (by simp only [vdpN2_cons, hlen_r1, hlen_r2]; split_ifs <;> omega)⟩⟩
  ·
    apply hopt.not_lex_lt hSl
    exact Or.inr ⟨by simp only [vdpWaste_cons, hlen_l1, hlen_l2, pathWaste]; split_ifs <;> omega,
      Or.inr ⟨by simp [vdpCount_cons],
      Or.inl (by simp only [vdpN2_cons, hlen_l1, hlen_l2]; split_ifs <;> omega)⟩⟩
end H1Vdp

namespace H1DomPath
open H1Base H1Vdp
variable {V : Type*} [Fintype V] [DecidableEq V]
def DomOn (G : SimpleGraph V) (D A : Finset V) : Prop :=
  ∀ v ∈ A, v ∈ D ∨ ∃ u ∈ D, G.Adj v u
theorem domOn_mono {G : SimpleGraph V} {D D' A : Finset V}
    (hsub : D ⊆ D') (h : DomOn G D A) : DomOn G D' A := by
  intro v hv
  rcases h v hv with hm | ⟨u, hu, hadj⟩
  · exact Or.inl (hsub hm)
  · exact Or.inr ⟨u, hsub hu, hadj⟩
theorem isChain_adj_succ {G : SimpleGraph V} {p : List V} (hch : p.IsChain G.Adj)
    {i : ℕ} (hi : i + 1 < p.length) : G.Adj p[i] p[i + 1] := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases l with
    | nil => simp at hi
    | cons b t =>
      rw [List.isChain_cons_cons] at hch
      cases i with
      | zero => exact hch.1
      | succ i' =>
        have hi' : i' + 1 < (b :: t).length := by simpa using hi
        exact ih hch.2 hi'
theorem mem_toFinset_iff_exists_getElem {p : List V} {v : V} :
    v ∈ p.toFinset ↔ ∃ i : Fin p.length, p[i.1] = v := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
def pathPick (p : List V) (r : ℕ) : Finset V :=
  (Finset.univ.filter (fun i : Fin p.length => i.1 % 3 = r)).image (fun i => p[i.1])
theorem pathPick_subset (p : List V) (r : ℕ) : pathPick p r ⊆ p.toFinset := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
  exact List.mem_toFinset.mpr (List.getElem_mem i.2)
theorem getElem_mem_pathPick {p : List V} {r i : ℕ} (hi : i < p.length) (hmod : i % 3 = r) :
    p[i] ∈ pathPick p r := by
  exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩, rfl⟩
theorem card_fin_mod3_eq (n r : ℕ) (hr : r < 3) :
    (Finset.univ.filter (fun i : Fin n => i.1 % 3 = r)).card = (n + 2 - r) / 3 := by
  induction n with
  | zero =>
    simp; omega
  | succ m ih =>
    have hsplit : (Finset.univ.filter (fun i : Fin (m + 1) => i.1 % 3 = r)).card =
        (Finset.univ.filter (fun i : Fin m => i.1 % 3 = r)).card +
        (if m % 3 = r then 1 else 0) := by
      let S := Finset.univ.filter (fun i : Fin (m + 1) => i.1 % 3 = r)
      let f : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
      let S0 := (Finset.univ.filter (fun i : Fin m => i.1 % 3 = r)).map f
      have hsub : S0 ⊆ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, by simpa [f] using hi.2⟩
      have hcard0 : S0.card = (Finset.univ.filter (fun i : Fin m => i.1 % 3 = r)).card :=
        Finset.card_map f
      by_cases hm : m % 3 = r
      · have hlast_mem : Fin.last m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hm⟩
        have hlast_not : Fin.last m ∉ S0 := by
          intro h
          rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
          have := congrArg Fin.val hi
          simp [f] at this; omega
        have heq : S = insert (Fin.last m) S0 := by
          ext x
          simp only [Finset.mem_insert]
          constructor
          · intro hx
            by_cases hxl : x = Fin.last m
            · exact Or.inl hxl
            · right
              have hlt : x.1 < m := by
                have := x.2
                have hne : x.1 ≠ m := fun he => hxl (Fin.ext he)
                omega
              refine Finset.mem_map.mpr ⟨⟨x.1, hlt⟩, ?_, Fin.ext rfl⟩
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ _, hx.2⟩
          · rintro (rfl | hx0)
            · exact hlast_mem
            · exact hsub hx0
        rw [show (Finset.univ.filter (fun i : Fin (m + 1) => i.1 % 3 = r)) = S from rfl,
            heq, Finset.card_insert_of_notMem hlast_not, hcard0, if_pos hm]
      · have heq : S = S0 := by
          ext x
          constructor
          · intro hx
            have hxmod : x.1 % 3 = r := (Finset.mem_filter.mp hx).2
            have hne : x.1 ≠ m := fun he => hm (he ▸ hxmod)
            have hlt : x.1 < m := by have := x.2; omega
            refine Finset.mem_map.mpr ⟨⟨x.1, hlt⟩, ?_, Fin.ext rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxmod⟩
          · exact fun hx => hsub hx
        rw [show (Finset.univ.filter (fun i : Fin (m + 1) => i.1 % 3 = r)) = S from rfl,
            heq, hcard0, if_neg hm, add_zero]
    rw [hsplit, ih]
    split_ifs <;> omega
theorem pathPick_card_le (p : List V) (r : ℕ) (hr : r < 3) :
    (pathPick p r).card ≤ (p.length + 2 - r) / 3 := by
  calc (pathPick p r).card
      ≤ (Finset.univ.filter (fun i : Fin p.length => i.1 % 3 = r)).card := Finset.card_image_le
    _ = (p.length + 2 - r) / 3 := card_fin_mod3_eq p.length r hr
theorem dom_zero_path {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hmod : p.length % 3 = 0) :
    (pathPick p 1).card ≤ p.length / 3 ∧ DomOn G (pathPick p 1) p.toFinset := by
  refine ⟨?_, ?_⟩
  · have h := pathPick_card_le p 1 (by omega)
    omega
  · intro v hv
    obtain ⟨⟨i, hi⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hv
    have hcases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hi1 : i + 1 < p.length := by omega
      exact Or.inr ⟨p[i + 1], getElem_mem_pathPick hi1 (by omega), isChain_adj_succ hch hi1⟩
    · exact Or.inl (getElem_mem_pathPick hi h1)
    · have hi1 : i - 1 + 1 < p.length := by omega
      have heq : i - 1 + 1 = i := by omega
      refine Or.inr ⟨p[i - 1], getElem_mem_pathPick (by omega) (by omega), ?_⟩
      have hadj := isChain_adj_succ hch hi1
      simpa [heq] using hadj.symm
theorem dom_one_path_drop0 {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hmod : p.length % 3 = 1) :
    (pathPick p 2).card ≤ p.length / 3 ∧
    ∀ (i : ℕ) (hi : i < p.length), 0 < i →
      p[i] ∈ pathPick p 2 ∨ ∃ u ∈ pathPick p 2, G.Adj p[i] u := by
  refine ⟨?_, ?_⟩
  · have h := pathPick_card_le p 2 (by omega)
    omega
  · intro i hi hi0
    have hcases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hi1 : i - 1 + 1 < p.length := by omega
      have heq : i - 1 + 1 = i := by omega
      refine Or.inr ⟨p[i - 1], getElem_mem_pathPick (by omega) (by omega), ?_⟩
      simpa [heq] using (isChain_adj_succ hch hi1).symm
    · have hi1 : i + 1 < p.length := by omega
      exact Or.inr ⟨p[i + 1], getElem_mem_pathPick hi1 (by omega), isChain_adj_succ hch hi1⟩
    · exact Or.inl (getElem_mem_pathPick hi h2)
theorem dom_two_path_interior {G : SimpleGraph V} {q : List V}
    (hch : q.IsChain G.Adj) (hmod : q.length % 3 = 2) :
    (pathPick q 2).card ≤ q.length / 3 ∧
    ∀ (i : ℕ) (hi : i < q.length), 0 < i → i + 1 < q.length →
      q[i] ∈ pathPick q 2 ∨ ∃ u ∈ pathPick q 2, G.Adj q[i] u := by
  refine ⟨?_, ?_⟩
  · have h := pathPick_card_le q 2 (by omega)
    omega
  · intro i hi hi0 hil
    have hcases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hi1 : i - 1 + 1 < q.length := by omega
      have heq : i - 1 + 1 = i := by omega
      refine Or.inr ⟨q[i - 1], getElem_mem_pathPick (by omega) (by omega), ?_⟩
      simpa [heq] using (isChain_adj_succ hch hi1).symm
    · have hi1 : i + 1 < q.length := by omega
      exact Or.inr ⟨q[i + 1], getElem_mem_pathPick hi1 (by omega), isChain_adj_succ hch hi1⟩
    · exact Or.inl (getElem_mem_pathPick hi h2)
theorem dom_one_path_drop_mod0 {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hmod : p.length % 3 = 1)
    {s : ℕ} (hs : s < p.length) (hs0 : s % 3 = 0) :
    let Idx := Finset.univ.filter (fun t : Fin p.length =>
      (t.1 < s ∧ t.1 % 3 = 1) ∨ (s < t.1 ∧ t.1 % 3 = 2))
    let D := Idx.image (fun t => p[t.1])
    D ⊆ p.toFinset ∧ D.card ≤ p.length / 3 ∧
      (∀ (t : ℕ) (ht : t < p.length), t ≠ s →
        p[t] ∈ D ∨ ∃ u ∈ D, G.Adj p[t] u) ∧
      (∀ (t : ℕ) (ht : t < p.length),
        ((t < s ∧ t % 3 = 1) ∨ (s < t ∧ t % 3 = 2)) → p[t] ∈ D) := by
  intro Idx D
  have hsub : D ⊆ p.toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    exact List.mem_toFinset.mpr (List.getElem_mem t.2)
  have hmem_D : ∀ (t : ℕ) (ht : t < p.length),
      ((t < s ∧ t % 3 = 1) ∨ (s < t ∧ t % 3 = 2)) → p[t] ∈ D := by
    intro t ht hcond
    exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, rfl⟩
  have hcard : D.card ≤ p.length / 3 := by
    let L := Finset.univ.filter (fun t : Fin p.length => t.1 < s ∧ t.1 % 3 = 1)
    let R := Finset.univ.filter (fun t : Fin p.length => s < t.1 ∧ t.1 % 3 = 2)
    have hU : Idx = L ∪ R := by
      ext t; simp [Idx, L, R]
    have hL_le : L.card ≤ s / 3 := by
      let f : Fin s ↪ Fin p.length := ⟨fun x => ⟨x.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsubL : L ⊆ (Finset.univ.filter (fun x : Fin s => x.1 % 3 = 1)).map f := by
        intro t ht
        rw [Finset.mem_filter] at ht
        refine Finset.mem_map.mpr ⟨⟨t.1, ht.2.1⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2⟩
      have hc := Finset.card_le_card hsubL
      rw [Finset.card_map, card_fin_mod3_eq s 1 (by omega)] at hc
      omega
    have hR_le : R.card ≤ (p.length - 1 - s) / 3 := by
      let m := p.length - 1 - s
      let f : Fin m ↪ Fin p.length :=
        ⟨fun x => ⟨s + 1 + x.1, by omega⟩, fun a b h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega)⟩
      have hsubR : R ⊆ (Finset.univ.filter (fun x : Fin m => x.1 % 3 = 1)).map f := by
        intro t ht
        rw [Finset.mem_filter] at ht
        refine Finset.mem_map.mpr ⟨⟨t.1 - (s + 1), by omega⟩, ?_, Fin.ext (by change s + 1 + (t.1 - (s + 1)) = t.1; omega)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hc := Finset.card_le_card hsubR
      rw [Finset.card_map, card_fin_mod3_eq m 1 (by omega)] at hc
      omega
    calc D.card ≤ Idx.card := Finset.card_image_le
      _ = (L ∪ R).card := by rw [hU]
      _ ≤ L.card + R.card := Finset.card_union_le L R
      _ ≤ s / 3 + (p.length - 1 - s) / 3 := Nat.add_le_add hL_le hR_le
      _ = p.length / 3 := by omega
  refine ⟨hsub, hcard, ?_, hmem_D⟩
  intro t ht hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  ·
    have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · have ht1 : t + 1 < p.length := by omega
      exact Or.inr ⟨p[t + 1], hmem_D (t + 1) ht1 (Or.inl ⟨by omega, by omega⟩), isChain_adj_succ hch ht1⟩
    · exact Or.inl (hmem_D t ht (Or.inl ⟨hlt, h1⟩))
    · have ht1 : t - 1 + 1 < p.length := by omega
      have heq : t - 1 + 1 = t := by omega
      refine Or.inr ⟨p[t - 1], hmem_D (t - 1) (by omega) (Or.inl ⟨by omega, by omega⟩), ?_⟩
      simpa [heq] using (isChain_adj_succ hch ht1).symm
  ·
    have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · have ht1 : t - 1 + 1 < p.length := by omega
      have heq : t - 1 + 1 = t := by omega
      refine Or.inr ⟨p[t - 1], hmem_D (t - 1) (by omega) (Or.inr ⟨by omega, by omega⟩), ?_⟩
      simpa [heq] using (isChain_adj_succ hch ht1).symm
    · have ht1 : t + 1 < p.length := by omega
      exact Or.inr ⟨p[t + 1], hmem_D (t + 1) ht1 (Or.inr ⟨by omega, by omega⟩), isChain_adj_succ hch ht1⟩
    · exact Or.inl (hmem_D t ht (Or.inr ⟨hgt, h2⟩))
theorem dom_of_chord_02_10 {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hmod : p.length % 3 = 1)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i < j)
    (hadj : G.Adj p[i] p[j])
    (hres : (i % 3 = 0 ∧ j % 3 = 2) ∨ (i % 3 = 1 ∧ j % 3 = 0)) :
    ∃ D : Finset V, D ⊆ p.toFinset ∧ D.card ≤ p.length / 3 ∧ DomOn G D p.toFinset := by
  rcases hres with ⟨hi0, hj2⟩ | ⟨hi1, hj0⟩
  · have h := dom_one_path_drop_mod0 hch hmod hi hi0
    refine ⟨_, h.1, h.2.1, ?_⟩
    intro v hv
    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hv
    by_cases hti : t = i
    · subst hti
      exact Or.inr ⟨p[j], h.2.2.2 j hj (Or.inr ⟨hij, hj2⟩), hadj⟩
    · exact h.2.2.1 t ht hti
  · have h := dom_one_path_drop_mod0 hch hmod hj hj0
    refine ⟨_, h.1, h.2.1, ?_⟩
    intro v hv
    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hv
    by_cases htj : t = j
    · subst htj
      exact Or.inr ⟨p[i], h.2.2.2 i hi (Or.inl ⟨hij, hi1⟩), hadj.symm⟩
    · exact h.2.2.1 t ht htj
def posaLeft (p : List V) (a : ℕ) : List V :=
  (p.take a).reverse ++ p.drop a
theorem posaLeft_props {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup)
    {a : ℕ} (ha1 : 1 ≤ a) (ha : a < p.length)
    (hchord : G.Adj p[0] p[a]) :
    (posaLeft p a) ≠ [] ∧
    (posaLeft p a).IsChain G.Adj ∧
    (posaLeft p a).Nodup ∧
    (∀ v, v ∈ posaLeft p a ↔ v ∈ p) ∧
    (posaLeft p a).length = p.length ∧
    (posaLeft p a)[0]'(by unfold posaLeft; simp; omega) = p[a - 1] ∧
    (posaLeft p a)[p.length - 1]'(by unfold posaLeft; simp; omega) = p[p.length - 1] := by
  have hta_ne : (p.take a).reverse ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_reverse, List.length_take_of_le (by omega), List.length_nil] at this; omega
  have hda_ne : p.drop a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hperm : (posaLeft p a).Perm p := by
    unfold posaLeft
    have hsplit : p = p.take a ++ p.drop a := (List.take_append_drop a p).symm
    conv_rhs => rw [hsplit]
    exact (List.reverse_perm _).append_right _
  have hlen : (posaLeft p a).length = p.length := hperm.length_eq
  have hlast : (p.take a).reverse.getLast hta_ne = p[0] := by
    have hta_ne' : p.take a ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
    rw [List.getLast_reverse, List.head_eq_getElem_zero]
    simp
  have hhead : (p.drop a).head hda_ne = p[a] := by
    rw [List.head_eq_getElem_zero]; simp
  refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega,
          isChain_append_of_adj (isChain_reverse (isChain_take hch a)) (isChain_drop hch a)
            hta_ne hda_ne (by rw [hlast, hhead]; exact hchord),
          hperm.nodup_iff.mpr hnd,
          fun v => hperm.mem_iff,
          hlen, ?_, ?_⟩
  · unfold posaLeft
    have hlt : 0 < (p.take a).reverse.length := by
      rw [List.length_reverse, List.length_take_of_le (by omega)]; omega
    rw [List.getElem_append_left hlt, List.getElem_reverse]
    simp [List.length_take_of_le (by omega : a ≤ p.length)]
  · unfold posaLeft
    have hlen1 : (p.take a).reverse.length = a := by
      rw [List.length_reverse, List.length_take_of_le (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp [hlen1, Nat.add_sub_cancel' (by omega : a ≤ p.length - 1)]
def posaRight (p : List V) (c : ℕ) : List V :=
  p.take (c + 1) ++ (p.drop (c + 1)).reverse
theorem posaRight_props {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup)
    {c : ℕ} (hc : c + 1 < p.length)
    (hchord : G.Adj p[c] p[p.length - 1]) :
    (posaRight p c) ≠ [] ∧
    (posaRight p c).IsChain G.Adj ∧
    (posaRight p c).Nodup ∧
    (∀ v, v ∈ posaRight p c ↔ v ∈ p) ∧
    (posaRight p c).length = p.length ∧
    (posaRight p c)[0]'(by unfold posaRight; simp; omega) = p[0] ∧
    (posaRight p c)[p.length - 1]'(by unfold posaRight; simp; omega) = p[c + 1] := by
  have htc_ne : p.take (c + 1) ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
  have hdc_ne : (p.drop (c + 1)).reverse ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hperm : (posaRight p c).Perm p := by
    unfold posaRight
    have hsplit : p = p.take (c + 1) ++ p.drop (c + 1) := (List.take_append_drop (c + 1) p).symm
    conv_rhs => rw [hsplit]
    exact (List.reverse_perm _).append_left _
  have hlen : (posaRight p c).length = p.length := hperm.length_eq
  have hlast : (p.take (c + 1)).getLast htc_ne = p[c] := by
    rw [List.getLast_eq_getElem]
    have hl : (p.take (c + 1)).length = c + 1 := List.length_take_of_le (by omega)
    simp [hl]
  have hhead : (p.drop (c + 1)).reverse.head hdc_ne = p[p.length - 1] := by
    have hdc_ne' : p.drop (c + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [List.head_reverse, List.getLast_eq_getElem]
    have hl : (p.drop (c + 1)).length = p.length - (c + 1) := by simp
    simp only [List.getElem_drop, hl]
    congr 1; omega
  refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega,
          isChain_append_of_adj (isChain_take hch (c + 1))
            (isChain_reverse (isChain_drop hch (c + 1)))
            htc_ne hdc_ne (by rw [hlast, hhead]; exact hchord),
          hperm.nodup_iff.mpr hnd,
          fun v => hperm.mem_iff,
          hlen, ?_, ?_⟩
  · unfold posaRight
    have hlt : 0 < (p.take (c + 1)).length := by
      rw [List.length_take_of_le (by omega)]; omega
    rw [List.getElem_append_left hlt]; simp
  · unfold posaRight
    have hl1 : (p.take (c + 1)).length = c + 1 := List.length_take_of_le (by omega)
    rw [List.getElem_append_right (by omega), List.getElem_reverse]
    simp only [List.length_drop, hl1, List.getElem_drop]
    congr 1; omega
theorem cycle_rotate_props {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup) (h2 : 2 ≤ p.length)
    (hcyc : G.Adj p[0] p[p.length - 1])
    {k : ℕ} (hk : k < p.length) :
    let q := p.drop k ++ p.take k
    q ≠ [] ∧ q.IsChain G.Adj ∧ q.Nodup ∧ (∀ v, v ∈ q ↔ v ∈ p) ∧
      q.length = p.length ∧ q[0]'(by simp [q]; omega) = p[k] := by
  intro q
  have hperm : q.Perm p := by
    have hsplit : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
    conv_rhs => rw [hsplit]
    exact List.perm_append_comm
  have hlen : q.length = p.length := hperm.length_eq
  have hch_q : q.IsChain G.Adj := by
    by_cases hk0 : k = 0
    · subst hk0; simpa [q] using hch
    · have hdk_ne : p.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have htk_ne : p.take k ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
      have hlast : (p.drop k).getLast hdk_ne = p[p.length - 1] := by
        rw [List.getLast_eq_getElem]
        simp only [List.length_drop, List.getElem_drop]
        congr 1; omega
      have hhead : (p.take k).head htk_ne = p[0] := by
        rw [List.head_eq_getElem_zero]; simp
      exact isChain_append_of_adj (isChain_drop hch k) (isChain_take hch k)
        hdk_ne htk_ne (by rw [hlast, hhead]; exact hcyc.symm)
  refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega,
          hch_q, hperm.nodup_iff.mpr hnd, fun v => hperm.mem_iff, hlen, ?_⟩
  have hlt : 0 < (p.drop k).length := by simp; omega
  rw [List.getElem_append_left hlt, List.getElem_drop]
  simp
end H1DomPath

namespace H1Short
open H1Base H1Vdp H1DomPath
variable {V : Type*} [Fintype V] [DecidableEq V]
def intDeg (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ A).card
def exits (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  ∑ v ∈ A, (3 - intDeg G A v)
def IsHamPathOn (G : SimpleGraph V) (A : Finset V) (p : List V) : Prop :=
  p ≠ [] ∧ p.IsChain G.Adj ∧ p.Nodup ∧ p.toFinset = A
def NoOutEnd (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  ∀ p : List V, (hp : IsHamPathOn G A p) → intDeg G A (p[0]'(List.length_pos_of_ne_nil hp.1)) = 3
def AtMostOneOutEnd (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  ∀ p : List V, (hp : IsHamPathOn G A p) →
    intDeg G A (p[0]'(List.length_pos_of_ne_nil hp.1)) = 3 ∨
    intDeg G A (p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp.1; omega)) = 3
theorem intDeg_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (A : Finset V) (v : V) :
    intDeg G A v ≤ 3 := by
  unfold intDeg
  calc (G.neighborFinset v ∩ A).card
      ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
    _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
    _ = 3 := hreg.degree_eq v
theorem IsHamPathOn.length_eq {G : SimpleGraph V} {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) : p.length = A.card := by
  rw [← hp.2.2.2, List.toFinset_card_of_nodup hp.2.2.1]
theorem IsHamPathOn.reverse {G : SimpleGraph V} {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) : IsHamPathOn G A p.reverse := by
  refine ⟨by simp [hp.1], isChain_reverse hp.2.1, List.nodup_reverse.mpr hp.2.2.1, ?_⟩
  rw [List.toFinset_reverse, hp.2.2.2]
theorem IsHamPathOn.posaLeft {G : SimpleGraph V} {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) {a : ℕ} (ha1 : 1 ≤ a) (ha : a < p.length)
    (hchord : G.Adj p[0] p[a]) : IsHamPathOn G A (H1DomPath.posaLeft p a) := by
  have h := posaLeft_props hp.2.1 hp.2.2.1 ha1 ha hchord
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  ext v; rw [← hp.2.2.2, List.mem_toFinset, List.mem_toFinset]; exact h.2.2.2.1 v
theorem IsHamPathOn.posaRight {G : SimpleGraph V} {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) {c : ℕ} (hc : c + 1 < p.length)
    (hchord : G.Adj p[c] p[p.length - 1]) : IsHamPathOn G A (H1DomPath.posaRight p c) := by
  have h := posaRight_props hp.2.1 hp.2.2.1 hc hchord
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  ext v; rw [← hp.2.2.2, List.mem_toFinset, List.mem_toFinset]; exact h.2.2.2.1 v
theorem IsHamPathOn.cycleRotate {G : SimpleGraph V} {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) (h2 : 2 ≤ p.length)
    (hcyc : G.Adj p[0] p[p.length - 1]) {k : ℕ} (hk : k < p.length) :
    IsHamPathOn G A (p.drop k ++ p.take k) := by
  have h := cycle_rotate_props hp.2.1 hp.2.2.1 h2 hcyc hk
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  ext v; rw [← hp.2.2.2, List.mem_toFinset, List.mem_toFinset]; exact h.2.2.2.1 v
theorem NoOutEnd.right_eq_three {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    (hno : NoOutEnd G A) {p : List V} (hp : IsHamPathOn G A p) :
    intDeg G A (p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp.1; omega)) = 3 := by
  have h := hno p.reverse hp.reverse
  have h0 : (p.reverse)[0]'(List.length_pos_of_ne_nil hp.reverse.1) =
      p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp.1; omega) := by
    rw [List.getElem_reverse]; simp
  simpa [h0] using h
theorem exits_ge_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    {A : Finset V} (hne : A.Nonempty) (hproper : A ≠ Finset.univ) :
    3 ≤ exits G A := by
  classical
  have hp3 := three_conn_cubic_p3cut_proper G hreg hconn A hproper
  have hsub := hp3 Finset.univ (by
    obtain ⟨v, hv⟩ := hne
    exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩)
  let f : {x : V // x ∈ (A : Set V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : Finset.univ.map f = A := by
    ext v; simp [f]
  have heq : ∀ x : {x : V // x ∈ (A : Set V)},
      3 - ((G.induce (A : Set V)).neighborFinset x ∩ Finset.univ).card =
      3 - intDeg G A x.1 := by
    intro x
    congr 1
    rw [Finset.inter_univ]
    have h1 : ((G.induce (A : Set V)).neighborFinset x).map f = G.neighborFinset x.1 ∩ A := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_inter, f,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨z, hz⟩, hadj, rfl⟩
        exact ⟨hadj, hz⟩
      · rintro ⟨hadj, hyA⟩
        exact ⟨⟨y, hyA⟩, hadj, rfl⟩
    rw [← Finset.card_map f, h1]; rfl
  have hsum : ∑ x : {x : V // x ∈ (A : Set V)},
      (3 - ((G.induce (A : Set V)).neighborFinset x ∩ Finset.univ).card) = exits G A := by
    trans (∑ x : {x : V // x ∈ (A : Set V)}, (3 - intDeg G A x.1))
    · exact Finset.sum_congr rfl (fun x _ => heq x)
    · have := Finset.sum_map Finset.univ f (fun v => 3 - intDeg G A v)
      rw [hmap] at this
      exact this.symm
  linarith
theorem sum_intDeg_add_exits (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (A : Finset V) :
    (∑ v ∈ A, intDeg G A v) + exits G A = 3 * A.card := by
  unfold exits
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ v ∈ A, intDeg G A v + (3 - intDeg G A v) = 3 := fun v _ => by
    have := intDeg_le_three G hreg A v; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
theorem sum_intDeg_even (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Even (∑ v ∈ A, intDeg G A v) := by
  classical
  have hsum := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
  let f : {x : V // x ∈ (A : Set V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : Finset.univ.map f = A := by ext v; simp [f]
  have hdeg : ∀ x : {x : V // x ∈ (A : Set V)},
      (G.induce (A : Set V)).degree x = intDeg G A x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : ((G.induce (A : Set V)).neighborFinset x).map f = G.neighborFinset x.1 ∩ A := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_inter, f,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨z, hz⟩, hadj, rfl⟩; exact ⟨hadj, hz⟩
      · rintro ⟨hadj, hyA⟩; exact ⟨⟨y, hyA⟩, hadj, rfl⟩
    rw [← Finset.card_map f, h1]; rfl
  have heq : ∑ v ∈ A, intDeg G A v = ∑ x : {x : V // x ∈ (A : Set V)}, (G.induce (A : Set V)).degree x := by
    trans (∑ x : {x : V // x ∈ (A : Set V)}, intDeg G A x.1)
    · have := Finset.sum_map Finset.univ f (fun v => intDeg G A v)
      rw [hmap] at this
      exact this
    · exact Finset.sum_congr rfl (fun x _ => (hdeg x).symm)
  rw [heq, hsum]
  exact ⟨(G.induce (A : Set V)).edgeFinset.card, two_mul _⟩
theorem exits_ge_four_of_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    {A : Finset V} (hne : A.Nonempty) (hproper : A ≠ Finset.univ)
    (heven : Even A.card) :
    4 ≤ exits G A := by
  have h3 := exits_ge_three G hreg hconn hne hproper
  have hsum := sum_intDeg_add_exits G hreg A
  obtain ⟨m, hm⟩ := sum_intDeg_even G A
  obtain ⟨k, hk⟩ := heven
  omega
def pathDeg (L i : ℕ) : ℕ :=
  if i = 0 ∨ i = L - 1 then 1 else 2
def chordDeg (G : SimpleGraph V) [DecidableRel G.Adj] (p : List V) (i : ℕ) : ℕ :=
  if h : i < p.length then intDeg G p.toFinset p[i] - pathDeg p.length i else 0
theorem pathDeg_le_intDeg {G : SimpleGraph V} [DecidableRel G.Adj] {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup) (h2 : 2 ≤ p.length)
    {i : ℕ} (hi : i < p.length) :
    pathDeg p.length i ≤ intDeg G p.toFinset p[i] := by
  unfold pathDeg intDeg
  split_ifs with hend
  · rcases hend with rfl | hlast
    · have h1 : p[1]'(by omega) ∈ G.neighborFinset p[0] ∩ p.toFinset := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        exact ⟨isChain_adj_succ hch (by omega), List.getElem_mem _⟩
      exact Finset.one_le_card.mpr ⟨_, h1⟩
    · have hlt : p.length - 2 + 1 < p.length := by omega
      have heq : p.length - 2 + 1 = i := by omega
      have h1 : p[p.length - 2]'(by omega) ∈ G.neighborFinset p[i] ∩ p.toFinset := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        exact ⟨by simpa [heq] using (isChain_adj_succ hch hlt).symm, List.getElem_mem _⟩
      exact Finset.one_le_card.mpr ⟨_, h1⟩
  · push Not at hend
    have hi0 : 0 < i := by omega
    have hil : i + 1 < p.length := by omega
    have hprev : p[i - 1]'(by omega) ∈ G.neighborFinset p[i] ∩ p.toFinset := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      have hlt : i - 1 + 1 < p.length := by omega
      have heq : i - 1 + 1 = i := by omega
      exact ⟨by simpa [heq] using (isChain_adj_succ hch hlt).symm, List.getElem_mem _⟩
    have hnext : p[i + 1]'hil ∈ G.neighborFinset p[i] ∩ p.toFinset := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      exact ⟨isChain_adj_succ hch hil, List.getElem_mem _⟩
    have hne : p[i - 1]'(by omega) ≠ p[i + 1]'hil := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    have hsub : ({p[i - 1]'(by omega), p[i + 1]'hil} : Finset V) ⊆ G.neighborFinset p[i] ∩ p.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hprev
      · rw [Finset.mem_singleton.mp hx']; exact hnext
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
theorem sum_pathDeg (L : ℕ) (h2 : 2 ≤ L) :
    ∑ i : Fin L, pathDeg L i.1 = 2 * (L - 1) := by
  have hsplit : ∀ i : Fin L, pathDeg L i.1 = 2 - (if i.1 = 0 ∨ i.1 = L - 1 then 1 else 0) := by
    intro i; unfold pathDeg; split_ifs <;> omega
  have hsum2 : ∑ i : Fin L, (pathDeg L i.1 + (if i.1 = 0 ∨ i.1 = L - 1 then 1 else 0)) = 2 * L := by
    have h1 : ∀ i : Fin L, pathDeg L i.1 + (if i.1 = 0 ∨ i.1 = L - 1 then 1 else 0) = 2 := by
      intro i; unfold pathDeg; split_ifs <;> omega
    simp [h1, mul_comm]
  rw [Finset.sum_add_distrib] at hsum2
  have hends : ∑ i : Fin L, (if i.1 = 0 ∨ i.1 = L - 1 then (1 : ℕ) else 0) = 2 := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hset : Finset.univ.filter (fun i : Fin L => i.1 = 0 ∨ i.1 = L - 1) =
        {⟨0, by omega⟩, ⟨L - 1, by omega⟩} := by
      ext x; simp [Fin.ext_iff]
    rw [hset, Finset.card_pair]
    intro h; have := congrArg Fin.val h; simp at this; omega
  omega
theorem sum_chordDeg_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup) (h2 : 2 ≤ p.length) :
    (∑ i : Fin p.length, chordDeg G p i.1) + exits G p.toFinset = p.length + 2 := by
  have hsum_int : ∑ i : Fin p.length, intDeg G p.toFinset p[i.1] =
      ∑ v ∈ p.toFinset, intDeg G p.toFinset v := by
    let f : Fin p.length ↪ V := ⟨fun i => p[i.1], fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)⟩
    have hmap : Finset.univ.map f = p.toFinset := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.coeFn_mk]
      exact mem_toFinset_iff_exists_getElem.symm
    rw [← hmap, Finset.sum_map]
    rfl
  have hadd : ∀ i : Fin p.length,
      chordDeg G p i.1 + pathDeg p.length i.1 = intDeg G p.toFinset p[i.1] := by
    intro i
    simp only [chordDeg, i.2, dite_true]
    have := pathDeg_le_intDeg hch hnd h2 i.2
    omega
  have h1 : (∑ i : Fin p.length, chordDeg G p i.1) + ∑ i : Fin p.length, pathDeg p.length i.1 =
      ∑ v ∈ p.toFinset, intDeg G p.toFinset v := by
    rw [← Finset.sum_add_distrib, ← hsum_int]
    exact Finset.sum_congr rfl (fun i _ => hadd i)
  rw [sum_pathDeg p.length h2] at h1
  have h2' := sum_intDeg_add_exits G hreg p.toFinset
  rw [List.toFinset_card_of_nodup hnd] at h2'
  omega
theorem chordDeg_pos_of_chord {G : SimpleGraph V} [DecidableRel G.Adj] {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup) (h2 : 2 ≤ p.length)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (hnonadj : i + 2 ≤ j ∨ j + 2 ≤ i) (hadj : G.Adj p[i] p[j]) :
    1 ≤ chordDeg G p i := by
  simp only [chordDeg, hi, dite_true]
  unfold pathDeg intDeg
  have hjmem : p[j] ∈ G.neighborFinset p[i] ∩ p.toFinset := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    exact ⟨hadj, List.getElem_mem hj⟩
  split_ifs with hend
  · rcases hend with rfl | hlast
    · have h1mem : p[1]'(by omega) ∈ G.neighborFinset p[0] ∩ p.toFinset := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        exact ⟨isChain_adj_succ hch (by omega), List.getElem_mem _⟩
      have hne : p[1]'(by omega) ≠ p[j] := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      have hc := Finset.card_le_card (Finset.insert_subset h1mem (Finset.singleton_subset_iff.mpr hjmem))
      rw [Finset.card_pair hne] at hc; omega
    · have hpmem : p[p.length - 2]'(by omega) ∈ G.neighborFinset p[i] ∩ p.toFinset := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        have hlt : p.length - 2 + 1 < p.length := by omega
        have heq : p.length - 2 + 1 = i := by omega
        exact ⟨by simpa [heq] using (isChain_adj_succ hch hlt).symm, List.getElem_mem _⟩
      have hne : p[p.length - 2]'(by omega) ≠ p[j] := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      have hc := Finset.card_le_card (Finset.insert_subset hpmem (Finset.singleton_subset_iff.mpr hjmem))
      rw [Finset.card_pair hne] at hc; omega
  · push Not at hend
    have hprev : p[i - 1]'(by omega) ∈ G.neighborFinset p[i] ∩ p.toFinset := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      have hlt : i - 1 + 1 < p.length := by omega
      have heq : i - 1 + 1 = i := by omega
      exact ⟨by simpa [heq] using (isChain_adj_succ hch hlt).symm, List.getElem_mem _⟩
    have hnext : p[i + 1]'(by omega) ∈ G.neighborFinset p[i] ∩ p.toFinset := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      exact ⟨isChain_adj_succ hch (by omega), List.getElem_mem _⟩
    have hne1 : p[i - 1]'(by omega) ≠ p[i + 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hne2 : p[i - 1]'(by omega) ≠ p[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hne3 : p[i + 1]'(by omega) ≠ p[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hsub : ({p[i - 1]'(by omega), p[i + 1]'(by omega), p[j]} : Finset V) ⊆
        G.neighborFinset p[i] ∩ p.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hprev
      · exact hnext
      · exact hjmem
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3] at hc
    omega
theorem exists_two_left_chords {G : SimpleGraph V} [DecidableRel G.Adj] {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup) (h2 : 2 ≤ p.length)
    (hdeg : intDeg G p.toFinset (p[0]'(by omega)) = 3)
    (hnc : ¬ G.Adj (p[0]'(by omega)) (p[p.length - 1]'(by omega))) :
    ∃ (a b : ℕ) (_ : 2 ≤ a) (_ : a < b) (_ : b + 1 < p.length),
      G.Adj (p[0]'(by omega)) (p[a]'(by omega)) ∧
      G.Adj (p[0]'(by omega)) (p[b]'(by omega)) := by
  let S := (G.neighborFinset p[0] ∩ p.toFinset).erase (p[1]'(by omega))
  have h1mem : p[1]'(by omega) ∈ G.neighborFinset p[0] ∩ p.toFinset := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    exact ⟨isChain_adj_succ hch (by omega), List.getElem_mem _⟩
  have hScard : S.card = 2 := by
    rw [Finset.card_erase_of_mem h1mem]; unfold intDeg at hdeg; omega
  obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hScard
  have hxS : x ∈ S := by rw [hSxy]; simp
  have hyS : y ∈ S := by rw [hSxy]; simp
  have hx_mem : x ∈ G.neighborFinset p[0] ∩ p.toFinset := (Finset.mem_erase.mp hxS).2
  have hy_mem : y ∈ G.neighborFinset p[0] ∩ p.toFinset := (Finset.mem_erase.mp hyS).2
  obtain ⟨⟨ix, hix⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (Finset.mem_inter.mp hx_mem).2
  obtain ⟨⟨iy, hiy⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (Finset.mem_inter.mp hy_mem).2
  have hax : G.Adj p[0] p[ix] := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx_mem).1
  have hay : G.Adj p[0] p[iy] := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy_mem).1
  have hix0 : ix ≠ 0 := fun h => by subst h; exact G.ne_of_adj hax rfl
  have hiy0 : iy ≠ 0 := fun h => by subst h; exact G.ne_of_adj hay rfl
  have hix1 : ix ≠ 1 := fun h => (Finset.mem_erase.mp hxS).1 (by simp [h])
  have hiy1 : iy ≠ 1 := fun h => (Finset.mem_erase.mp hyS).1 (by simp [h])
  have hixl : ix ≠ p.length - 1 := fun h => hnc (by simpa [h] using hax)
  have hiyl : iy ≠ p.length - 1 := fun h => hnc (by simpa [h] using hay)
  have hne : ix ≠ iy := fun h => hxy (by simp [h])
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨ix, iy, by omega, hlt, by omega, hax, hay⟩
  · exact ⟨iy, ix, by omega, hgt, by omega, hay, hax⟩
theorem exists_two_right_chords {G : SimpleGraph V} [DecidableRel G.Adj] {p : List V}
    (hch : p.IsChain G.Adj) (hnd : p.Nodup) (h2 : 2 ≤ p.length)
    (hdeg : intDeg G p.toFinset (p[p.length - 1]'(by omega)) = 3)
    (hnc : ¬ G.Adj (p[0]'(by omega)) (p[p.length - 1]'(by omega))) :
    ∃ (c d : ℕ) (_ : 1 ≤ c) (_ : c < d) (_ : d + 2 < p.length),
      G.Adj (p[c]'(by omega)) (p[p.length - 1]'(by omega)) ∧
      G.Adj (p[d]'(by omega)) (p[p.length - 1]'(by omega)) := by
  let q := p.reverse
  have hqlen : q.length = p.length := List.length_reverse
  have hq2 : 2 ≤ q.length := by omega
  have hq0 : q[0]'(by omega) = p[p.length - 1]'(by omega) := by
    simp [q, List.getElem_reverse]
  have hql : q[q.length - 1]'(by omega) = p[0]'(by omega) := by
    simp [q, List.getElem_reverse]
  have hqdeg : intDeg G q.toFinset (q[0]'(by omega)) = 3 := by
    rw [hq0, List.toFinset_reverse]; exact hdeg
  have hqnc : ¬ G.Adj (q[0]'(by omega)) (q[q.length - 1]'(by omega)) := by
    rw [hq0, hql]; exact fun h => hnc h.symm
  obtain ⟨a, b, ha2, hab, hbl, hadja, hadjb⟩ :=
    exists_two_left_chords (isChain_reverse hch) (List.nodup_reverse.mpr hnd) hq2 hqdeg hqnc
  have hbl' : b + 1 < p.length := by rw [← hqlen]; exact hbl
  refine ⟨p.length - 1 - b, p.length - 1 - a, by omega, by omega, by omega, ?_, ?_⟩
  · have h1 : q[b]'(by omega) = p[p.length - 1 - b]'(by omega) := by
      simp [q, List.getElem_reverse]
    rw [hq0, h1] at hadjb
    exact hadjb.symm
  · have h1 : q[a]'(by omega) = p[p.length - 1 - a]'(by omega) := by
      simp [q, List.getElem_reverse]
    rw [hq0, h1] at hadja
    exact hadja.symm
theorem noOutEnd_not_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) (hno : NoOutEnd G A)
    (hex : 1 ≤ exits G A) (h2 : 2 ≤ p.length)
    (hcyc : G.Adj (p[0]'(by omega)) (p[p.length - 1]'(by omega))) : False := by
  have hex_v : ∃ v ∈ A, intDeg G A v < 3 := by
    by_contra hall
    push Not at hall
    have h0 : exits G A = 0 := by
      unfold exits
      apply Finset.sum_eq_zero
      intro v hv
      have hge := hall v hv
      omega
    omega
  obtain ⟨v, hvA, hvlt⟩ := hex_v
  rw [← hp.2.2.2] at hvA
  obtain ⟨⟨k, hk⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hvA
  have hrot := hp.cycleRotate h2 hcyc hk
  have h0 := hno _ hrot
  have hget : (p.drop k ++ p.take k)[0]'(List.length_pos_of_ne_nil hrot.1) = p[k] :=
    (cycle_rotate_props hp.2.1 hp.2.2.1 h2 hcyc hk).2.2.2.2.2
  rw [hget] at h0
  dsimp only at hvlt
  omega
theorem noOutEnd_not_cross_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) (hno : NoOutEnd G A)
    (hex : 1 ≤ exits G A)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x + 2 < p.length)
    (h1 : G.Adj (p[0]'(by omega)) (p[x + 1]'(by omega)))
    (h2 : G.Adj (p[x]'(by omega)) (p[p.length - 1]'(by omega))) : False := by
  have hp' := hp.posaLeft (by omega) (by omega) h1
  have hprops := posaLeft_props hp.2.1 hp.2.2.1 (by omega) (by omega) h1
  have hlen' : (posaLeft p (x + 1)).length = p.length := hprops.2.2.2.2.1
  have hstart : (posaLeft p (x + 1))[0]'(by omega) = p[x] := by
    simpa using hprops.2.2.2.2.2.1
  have hend : (posaLeft p (x + 1))[(posaLeft p (x + 1)).length - 1]'(by omega) =
      p[p.length - 1]'(by omega) := by
    simp only [hlen']; exact hprops.2.2.2.2.2.2
  have hcyc : G.Adj ((posaLeft p (x + 1))[0]'(by omega))
      ((posaLeft p (x + 1))[(posaLeft p (x + 1)).length - 1]'(by omega)) := by
    rw [hstart, hend]; exact h2
  exact noOutEnd_not_cycle hreg hp' hno hex (by omega) hcyc
theorem no_noOutEnd_small (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    {A : Finset V} (hproper : A ≠ Finset.univ)
    {p : List V} (hp : IsHamPathOn G A p) (hno : NoOutEnd G A)
    (hL : p.length ≤ 10 ∧ p.length ≠ 9 ∧ p.length ≠ 6 ∧ p.length ≠ 3) : False := by
  have hAcard : A.card = p.length := hp.length_eq.symm
  have hne : A.Nonempty := by
    rw [← hp.2.2.2]
    exact ⟨p[0]'(List.length_pos_of_ne_nil hp.1), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hex3 : 3 ≤ exits G A := exits_ge_three G hreg hconn hne hproper
  by_cases hL1 : p.length = 1
  · have hdeg0 := hno p hp
    have hle : intDeg G A (p[0]'(by omega)) ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have h2 : 2 ≤ p.length := by have := List.length_pos_of_ne_nil hp.1; omega
  have hnc : ¬ G.Adj (p[0]'(by omega)) (p[p.length - 1]'(by omega)) :=
    fun hcyc => noOutEnd_not_cycle hreg hp hno (by omega) h2 hcyc
  have hd0 : intDeg G p.toFinset (p[0]'(by omega)) = 3 := by
    rw [hp.2.2.2]; exact hno p hp
  have hdl : intDeg G p.toFinset (p[p.length - 1]'(by omega)) = 3 := by
    rw [hp.2.2.2]; exact hno.right_eq_three hp
  obtain ⟨a, b, ha2, hab, hbl, hadja, hadjb⟩ := exists_two_left_chords hp.2.1 hp.2.2.1 h2 hd0 hnc
  obtain ⟨c, d, hc1, hcd, hdl', hadjc, hadjd⟩ := exists_two_right_chords hp.2.1 hp.2.2.1 h2 hdl hnc
  have hnot_both : ∀ i (hi1 : 1 ≤ i) (hil : i + 1 < p.length),
      G.Adj (p[0]'(by omega)) (p[i]'(by omega)) →
      G.Adj (p[i]'(by omega)) (p[p.length - 1]'(by omega)) →
      i = 1 ∨ i = p.length - 2 := by
    intro i hi1 hil h0i hil'
    by_contra hneither
    push Not at hneither
    have h4 : ({p[i - 1]'(by omega), p[i + 1]'(by omega), p[0]'(by omega), p[p.length - 1]'(by omega)} : Finset V) ⊆
        G.neighborFinset p[i] ∩ p.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · have hlt : i - 1 + 1 < p.length := by omega
        have heq : i - 1 + 1 = i := by omega
        exact ⟨by simpa [heq] using (isChain_adj_succ hp.2.1 hlt).symm, List.getElem_mem _⟩
      · exact ⟨isChain_adj_succ hp.2.1 hil, List.getElem_mem _⟩
      · exact ⟨h0i.symm, List.getElem_mem _⟩
      · exact ⟨hil', List.getElem_mem _⟩
    have hc4 := Finset.card_le_card h4
    have hnd := hp.2.2.1
    have hne_idx : ∀ u v (hu : u < p.length) (hv : v < p.length), u ≠ v → p[u] ≠ p[v] :=
      fun u v hu hv hne h => hne ((List.Nodup.getElem_inj_iff hnd).mp h)
    rw [Finset.card_insert_of_notMem (by simp [hne_idx _ _ _ _ (by omega : i - 1 ≠ i + 1),
          hne_idx _ _ _ _ (by omega : i - 1 ≠ 0), hne_idx _ _ _ _ (by omega : i - 1 ≠ p.length - 1)]),
        Finset.card_insert_of_notMem (by simp [hne_idx _ _ _ _ (by omega : i + 1 ≠ 0),
          hne_idx _ _ _ _ (by omega : i + 1 ≠ p.length - 1)]),
        Finset.card_pair (hne_idx _ _ _ _ (by omega : 0 ≠ p.length - 1))] at hc4
    have hle3 := intDeg_le_three G hreg p.toFinset p[i]
    unfold intDeg at hle3
    omega
  have hac : a ≠ c := by
    intro h; subst h
    rcases hnot_both a (by omega) (by omega) hadja hadjc with h1 | h2' <;> omega
  have had : a ≠ d := by
    intro h; subst h
    rcases hnot_both a (by omega) (by omega) hadja hadjd with h1 | h2' <;> omega
  have hbc : b ≠ c := by
    intro h; subst h
    rcases hnot_both b (by omega) (by omega) hadjb hadjc with h1 | h2' <;> omega
  have hbd : b ≠ d := by
    intro h; subst h
    rcases hnot_both b (by omega) (by omega) hadjb hadjd with h1 | h2' <;> omega
  let I6 : Finset (Fin p.length) :=
    {⟨0, by omega⟩, ⟨p.length - 1, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩}
  have hcd0 : chordDeg G p 0 = 2 := by
    simp [chordDeg, pathDeg, hd0, show 0 < p.length by omega]
  have hcdl : chordDeg G p (p.length - 1) = 2 := by
    simp [chordDeg, pathDeg, hdl, show p.length - 1 < p.length by omega]
  have hcda : 1 ≤ chordDeg G p a := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 h2 (by omega) (by omega) (Or.inr (by omega)) hadja.symm
  have hcdb : 1 ≤ chordDeg G p b := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 h2 (by omega) (by omega) (Or.inr (by omega)) hadjb.symm
  have hcdc : 1 ≤ chordDeg G p c := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 h2 (by omega) (by omega) (Or.inl (by omega)) hadjc
  have hcdd : 1 ≤ chordDeg G p d := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 h2 (by omega) (by omega) (Or.inl (by omega)) hadjd
  have hI6_sum : 8 ≤ ∑ i ∈ I6, chordDeg G p i.1 := by
    rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_singleton]
    dsimp only; omega
  have hsum_all := sum_chordDeg_eq hreg hp.2.1 hp.2.2.1 h2
  rw [hp.2.2.2] at hsum_all
  have hle_all : ∑ i ∈ I6, chordDeg G p i.1 ≤ ∑ i : Fin p.length, chordDeg G p i.1 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  by_cases hL10 : p.length = 10
  ·
    have hex4 : 4 ≤ exits G A := exits_ge_four_of_even G hreg hconn hne hproper (by rw [hAcard, hL10]; exact ⟨5, by omega⟩)
    have hsum8 : ∑ i : Fin p.length, chordDeg G p i.1 = 8 := by omega
    have hzero_out : ∀ i : Fin p.length, i ∉ I6 → chordDeg G p i.1 = 0 := by
      intro i hi
      by_contra hpos
      have hsub : insert i I6 ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun x : Fin p.length => chordDeg G p x.1)
      rw [Finset.sum_insert hi] at hle
      omega
    have hin_I6 : ∀ k (hk0 : 0 < k) (hkl : k + 1 < p.length),
        intDeg G A (p[k]'(by omega)) = 3 → k = a ∨ k = b ∨ k = c ∨ k = d := by
      intro k hk0 hkl hdk
      have hcd1 : chordDeg G p k = 1 := by
        simp only [chordDeg, show k < p.length by omega, dite_true, pathDeg]
        rw [if_neg (by omega), hp.2.2.2, hdk]
      have hmem : (⟨k, by omega⟩ : Fin p.length) ∈ I6 := by
        by_contra hnm; have h0 := hzero_out ⟨k, by omega⟩ hnm; dsimp only at h0; omega
      simp only [I6, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
      omega
    have ha1_deg : intDeg G A (p[a - 1]'(by omega)) = 3 := by
      have hp' := hp.posaLeft (by omega) (by omega) hadja
      have h0 := hno _ hp'
      have hget := (posaLeft_props hp.2.1 hp.2.2.1 (by omega) (by omega) hadja).2.2.2.2.2.1
      simpa [hget] using h0
    have hb1_deg : intDeg G A (p[b - 1]'(by omega)) = 3 := by
      have hp' := hp.posaLeft (by omega) (by omega) hadjb
      have h0 := hno _ hp'
      have hget := (posaLeft_props hp.2.1 hp.2.2.1 (by omega) (by omega) hadjb).2.2.2.2.2.1
      simpa [hget] using h0
    have hc1_deg : intDeg G A (p[c + 1]'(by omega)) = 3 := by
      have hp' := hp.posaRight (by omega) hadjc
      have h0 := hno.right_eq_three hp'
      have hprops := posaRight_props hp.2.1 hp.2.2.1 (by omega) hadjc
      have hget : (posaRight p c)[(posaRight p c).length - 1]'(by omega) = p[c + 1] := by
        simp only [hprops.2.2.2.2.1]; exact hprops.2.2.2.2.2.2
      simpa [hget] using h0
    have hd1_deg : intDeg G A (p[d + 1]'(by omega)) = 3 := by
      have hp' := hp.posaRight (by omega) hadjd
      have h0 := hno.right_eq_three hp'
      have hprops := posaRight_props hp.2.1 hp.2.2.1 (by omega) hadjd
      have hget : (posaRight p d)[(posaRight p d).length - 1]'(by omega) = p[d + 1] := by
        simp only [hprops.2.2.2.2.1]; exact hprops.2.2.2.2.2.2
      simpa [hget] using h0
    have ha1_in := hin_I6 (a - 1) (by omega) (by omega) ha1_deg
    have hb1_in := hin_I6 (b - 1) (by omega) (by omega) hb1_deg
    have hc1_in := hin_I6 (c + 1) (by omega) (by omega) hc1_deg
    have hd1_in := hin_I6 (d + 1) (by omega) (by omega) hd1_deg
    have hcross : (c + 1 = a ∨ c + 1 = b) ∨ (d + 1 = a ∨ d + 1 = b) := by omega
    rcases hcross with (hca | hcb) | (hda | hdb)
    · exact noOutEnd_not_cross_succ hreg hp hno (by omega) hc1 (by omega) (by simpa [hca] using hadja) hadjc
    · exact noOutEnd_not_cross_succ hreg hp hno (by omega) hc1 (by omega) (by simpa [hcb] using hadjb) hadjc
    · exact noOutEnd_not_cross_succ hreg hp hno (by omega) (by omega) (by omega) (by simpa [hda] using hadja) hadjd
    · exact noOutEnd_not_cross_succ hreg hp hno (by omega) (by omega) (by omega) (by simpa [hdb] using hadjb) hadjd
  ·
    by_cases hL8 : p.length = 8
    · have hex4 : 4 ≤ exits G A := exits_ge_four_of_even G hreg hconn hne hproper (by rw [hAcard, hL8]; exact ⟨4, by omega⟩)
      omega
    · omega
theorem no_mo1_len2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hmo : AtMostOneOutEnd G A)
    (hL : p.length = 2) : False := by
  have hAcard : A.card = 2 := by rw [← hp.length_eq, hL]
  have hle : ∀ v ∈ A, intDeg G A v ≤ 1 := by
    intro v hv
    have hsub : G.neighborFinset v ∩ A ⊆ A.erase v := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hadj)).symm, hwA⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hAcard] at hc
    exact hc
  rcases hmo p hp with h0 | h1
  · have := hle p[0] (hp.2.2.2 ▸ List.mem_toFinset.mpr (List.getElem_mem _)); omega
  · have := hle p[p.length - 1] (hp.2.2.2 ▸ List.mem_toFinset.mpr (List.getElem_mem _)); omega
theorem no_mo1_len5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} (hproper : A ≠ Finset.univ)
    {p : List V} (hp : IsHamPathOn G A p) (hmo : AtMostOneOutEnd G A)
    (hL : p.length = 5) : False := by
  have hne : A.Nonempty := by
    rw [← hp.2.2.2]; exact ⟨p[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hex3 : 3 ≤ exits G A := exits_ge_three G hreg hconn hne hproper
  by_cases hcyc : G.Adj (p[0]'(by omega)) (p[4]'(by omega))
  ·
    have hge2 : ∀ i : Fin 5, 2 ≤ intDeg G A (p[i.1]'(by omega)) := by
      intro i
      by_cases hi : i.1 = 0 ∨ i.1 = 4
      · rcases hi with h0 | h4
        · have h1 := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 (by omega) (show 0 < p.length by omega)
            (show 4 < p.length by omega) (Or.inl (by omega)) hcyc
          simp [chordDeg, pathDeg, hL, hp.2.2.2] at h1
          simp only [h0]; omega
        · have h1 := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 (by omega) (show 4 < p.length by omega)
            (show 0 < p.length by omega) (Or.inr (by omega)) hcyc.symm
          simp [chordDeg, pathDeg, hL, hp.2.2.2] at h1
          simp only [h4]; omega
      · have := pathDeg_le_intDeg hp.2.1 hp.2.2.1 (by omega) (show i.1 < p.length by omega)
        simp only [pathDeg, hL, hp.2.2.2] at this
        rw [if_neg hi] at this; exact this
    have hex_adj : ∃ k : Fin 5, intDeg G A (p[k.1]'(by omega)) < 3 ∧
        intDeg G A (p[(k.1 + 1) % 5]'(by omega)) < 3 := by
      by_contra hnone
      push Not at hnone
      have hpair : ∀ k : Fin 5, (3 - intDeg G A (p[k.1]'(by omega))) +
          (3 - intDeg G A (p[(k.1 + 1) % 5]'(by omega))) ≤ 1 := by
        intro k
        have h1 := hge2 k
        have h2 := hge2 ⟨(k.1 + 1) % 5, by omega⟩
        have hle1 := intDeg_le_three G hreg A (p[k.1]'(by omega))
        have hle2 := intDeg_le_three G hreg A (p[(k.1 + 1) % 5]'(by omega))
        by_cases hk : intDeg G A (p[k.1]'(by omega)) < 3
        · have := hnone k hk; dsimp only at h2; omega
        · dsimp only at h2; omega
      have hsum_ex : exits G A = ∑ k : Fin 5, (3 - intDeg G A (p[k.1]'(by omega))) := by
        unfold exits
        let f : Fin 5 ↪ V := ⟨fun k => p[k.1]'(by omega), fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hp.2.2.1).mp h)⟩
        have hmap : Finset.univ.map f = A := by
          ext v; rw [← hp.2.2.2, mem_toFinset_iff_exists_getElem]
          simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
          · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
        rw [← hmap, Finset.sum_map]; rfl
      have hrot : ∑ k : Fin 5, (3 - intDeg G A (p[(k.1 + 1) % 5]'(by omega))) =
          ∑ k : Fin 5, (3 - intDeg G A (p[k.1]'(by omega))) := by
        have h0 := hpair 0; have h1 := hpair 1; have h2 := hpair 2; have h3 := hpair 3; have h4 := hpair 4
        simp [Fin.sum_univ_five]; omega
      have h2sum : 2 * exits G A ≤ 5 := by
        have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun k _ => hpair k)
        rw [Finset.sum_add_distrib, hrot, ← hsum_ex] at hle
        simp at hle; omega
      omega
    obtain ⟨k, hk1, hk2⟩ := hex_adj
    have hrot := hp.cycleRotate (by omega) (by simpa [hL] using hcyc) (show (k.1 + 1) % 5 < p.length by omega)
    have hprops := cycle_rotate_props hp.2.1 hp.2.2.1 (by omega) (by simpa [hL] using hcyc) (show (k.1 + 1) % 5 < p.length by omega)
    have hstart : (p.drop ((k.1 + 1) % 5) ++ p.take ((k.1 + 1) % 5))[0]'(List.length_pos_of_ne_nil hrot.1) =
        p[(k.1 + 1) % 5]'(by omega) := hprops.2.2.2.2.2
    have hend : (p.drop ((k.1 + 1) % 5) ++ p.take ((k.1 + 1) % 5))[(p.drop ((k.1 + 1) % 5) ++ p.take ((k.1 + 1) % 5)).length - 1]'(by
        have := List.length_pos_of_ne_nil hrot.1; omega) = p[k.1]'(by omega) := by
      have hlen_r : (p.drop ((k.1 + 1) % 5) ++ p.take ((k.1 + 1) % 5)).length = 5 := by rw [hprops.2.2.2.2.1, hL]
      by_cases hk4 : k.1 = 4
      · have hmod0 : (k.1 + 1) % 5 = 0 := by omega
        have heq_l : p.drop ((k.1 + 1) % 5) ++ p.take ((k.1 + 1) % 5) = p := by
          rw [hmod0]; simp
        simp [heq_l, hL, hk4]
      · have hmod : (k.1 + 1) % 5 = k.1 + 1 := by omega
        have hdl : (p.drop ((k.1 + 1) % 5)).length = 4 - k.1 := by rw [hmod, List.length_drop, hL]; omega
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_take]
        congr 1; omega
    rcases hmo _ hrot with h0 | h1
    · rw [hstart] at h0; omega
    · rw [hend] at h1; omega
  ·
    suffices hdir : ∀ (q : List V) (_ : IsHamPathOn G A q) (_ : q.length = 5),
        ¬ G.Adj (q[0]'(by omega)) (q[4]'(by omega)) →
        intDeg G A (q[0]'(by omega)) = 3 → False by
      rcases hmo p hp with h0 | h1
      · exact hdir p hp hL hcyc h0
      · have hr := hp.reverse
        have hrl : p.reverse.length = 5 := by simp [hL]
        have hr0 : p.reverse[0]'(by omega) = p[4]'(by omega) := by simp [List.getElem_reverse, hL]
        have hr4 : p.reverse[4]'(by omega) = p[0]'(by omega) := by simp [List.getElem_reverse, hL]
        exact hdir p.reverse hr hrl (by rw [hr0, hr4]; exact fun h => hcyc h.symm)
          (by rw [hr0]; simpa [hL] using h1)
    intro q hq hqL hqnc hqd0
    rw [← hq.2.2.2] at hqd0
    obtain ⟨a, b, ha2, hab, hbl, hadja, hadjb⟩ :=
      exists_two_left_chords hq.2.1 hq.2.2.1 (by omega) hqd0 (by simpa [hqL] using hqnc)
    have ha_eq : a = 2 := by omega
    have hb_eq : b = 3 := by omega
    have h02 : G.Adj (q[0]'(by omega)) (q[2]'(by omega)) := by simpa [ha_eq] using hadja
    have h03 : G.Adj (q[0]'(by omega)) (q[3]'(by omega)) := by simpa [hb_eq] using hadjb
    have h01 : G.Adj (q[0]'(by omega)) (q[1]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
    have h12 : G.Adj (q[1]'(by omega)) (q[2]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
    have h23 : G.Adj (q[2]'(by omega)) (q[3]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
    have hsub : ({q[1]'(by omega), q[3]'(by omega)} : Finset V) ⊆
        G.neighborFinset (q[0]'(by omega)) ∩ G.neighborFinset (q[2]'(by omega)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨h01, h12.symm⟩
      · rw [Finset.mem_singleton.mp hx', Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨h03, h23⟩
    have hne13 : q[1]'(by omega) ≠ q[3]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hq.2.2.1).mp h; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne13] at hc
    have h1 := hdf _ _ h02
    omega
end H1Short

namespace H1Len8_11
open H1Base H1Vdp H1DomPath H1Short
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem isHamPathOn_of_idxList {G : SimpleGraph V} {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) (σ : List (Fin p.length))
    (hnd : σ.Nodup) (hlen : σ.length = p.length)
    (hch : (σ.map (fun i => p[i.1])).IsChain G.Adj) :
    IsHamPathOn G A (σ.map (fun i => p[i.1])) := by
  have hne : σ.map (fun i => p[i.1]) ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_map, hlen, List.length_nil] at this
    exact hp.1 (List.eq_nil_of_length_eq_zero this)
  have hnd_map : (σ.map (fun i => p[i.1])).Nodup := by
    refine List.Nodup.map ?_ hnd
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.2.2.1).mp hab)
  have hfin : (σ.map (fun i => p[i.1])).toFinset = A := by
    have hsub : (σ.map (fun i => p[i.1])).toFinset ⊆ A := by
      intro v hv
      rw [List.mem_toFinset, List.mem_map] at hv
      rcases hv with ⟨i, _, rfl⟩
      rw [← hp.2.2.2, List.mem_toFinset]
      exact List.getElem_mem i.2
    have hcard : (σ.map (fun i => p[i.1])).toFinset.card = A.card := by
      rw [List.toFinset_card_of_nodup hnd_map, List.length_map, hlen, hp.length_eq]
    exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  exact ⟨hne, hch, hnd_map, hfin⟩
theorem not_diamond {G : SimpleGraph V} [DecidableRel G.Adj] (hdf : DiamondFree G)
    {u v w1 w2 : V} (huv : G.Adj u v) (hne : w1 ≠ w2)
    (hu1 : G.Adj u w1) (hv1 : G.Adj v w1) (hu2 : G.Adj u w2) (hv2 : G.Adj v w2) : False := by
  have hsub : ({w1, w2} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨hu1, hv1⟩
    · rw [Finset.mem_singleton.mp hx', Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          SimpleGraph.mem_neighborFinset]
      exact ⟨hu2, hv2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  have h1 := hdf u v huv
  omega
theorem exists_interior_chord {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    (hp : IsHamPathOn G A p) {k : ℕ} (hk0 : 0 < k) (hkl : k + 1 < p.length)
    (hdeg : intDeg G A (p[k]'(by omega)) = 3) :
    ∃ (w : ℕ) (_ : w < p.length), (w + 2 ≤ k ∨ k + 2 ≤ w) ∧ G.Adj (p[k]'(by omega)) (p[w]'(by omega)) := by
  have hpmem : p[k - 1]'(by omega) ∈ G.neighborFinset p[k] ∩ A := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ← hp.2.2.2, List.mem_toFinset]
    have hlt : k - 1 + 1 < p.length := by omega
    have heq : k - 1 + 1 = k := by omega
    exact ⟨by simpa [heq] using (isChain_adj_succ hp.2.1 hlt).symm, List.getElem_mem _⟩
  have hnmem : p[k + 1]'(by omega) ∈ G.neighborFinset p[k] ∩ A := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ← hp.2.2.2, List.mem_toFinset]
    exact ⟨isChain_adj_succ hp.2.1 hkl, List.getElem_mem _⟩
  have hne : p[k - 1]'(by omega) ≠ p[k + 1]'(by omega) := fun h => by
    have := (List.Nodup.getElem_inj_iff hp.2.2.1).mp h; omega
  let S := ((G.neighborFinset p[k] ∩ A).erase (p[k - 1]'(by omega))).erase (p[k + 1]'(by omega))
  have hScard : S.card = 1 := by
    have hn' : p[k + 1]'(by omega) ∈ (G.neighborFinset p[k] ∩ A).erase (p[k - 1]'(by omega)) :=
      Finset.mem_erase.mpr ⟨hne.symm, hnmem⟩
    rw [Finset.card_erase_of_mem hn', Finset.card_erase_of_mem hpmem]
    unfold intDeg at hdeg; omega
  obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp hScard
  have hx : x ∈ S := by rw [hxS]; simp
  have hx1 := Finset.mem_erase.mp hx
  have hx2 := Finset.mem_erase.mp hx1.2
  have hxA : x ∈ p.toFinset := hp.2.2.2.symm ▸ (Finset.mem_inter.mp hx2.2).2
  obtain ⟨⟨w, hw⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hxA
  have hadj : G.Adj p[k] p[w] := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx2.2).1
  have hwk : w ≠ k := fun h => by subst h; exact G.ne_of_adj hadj rfl
  have hwp : w ≠ k - 1 := fun h => hx2.1 (by simp [h])
  have hwn : w ≠ k + 1 := fun h => hx1.1 (by simp [h])
  exact ⟨w, hw, by omega, hadj⟩
private theorem cycle8_alternating {d0 d1 d2 d3 d4 d5 d6 d7 : ℕ}
    (h0 : 2 ≤ d0) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) (h3 : 2 ≤ d3)
    (h4 : 2 ≤ d4) (h5 : 2 ≤ d5) (h6 : 2 ≤ d6) (h7 : 2 ≤ d7)
    (l0 : d0 ≤ 3) (l1 : d1 ≤ 3) (l2 : d2 ≤ 3) (l3 : d3 ≤ 3)
    (l4 : d4 ≤ 3) (l5 : d5 ≤ 3) (l6 : d6 ≤ 3) (l7 : d7 ≤ 3)
    (a0 : ¬ (d0 < 3 ∧ d1 < 3)) (a1 : ¬ (d1 < 3 ∧ d2 < 3))
    (a2 : ¬ (d2 < 3 ∧ d3 < 3)) (a3 : ¬ (d3 < 3 ∧ d4 < 3))
    (a4 : ¬ (d4 < 3 ∧ d5 < 3)) (a5 : ¬ (d5 < 3 ∧ d6 < 3))
    (a6 : ¬ (d6 < 3 ∧ d7 < 3)) (a7 : ¬ (d7 < 3 ∧ d0 < 3))
    (hsum : 4 ≤ (3 - d0) + (3 - d1) + (3 - d2) + (3 - d3) + (3 - d4) + (3 - d5) + (3 - d6) + (3 - d7)) :
    (d0 = 2 ∧ d2 = 2 ∧ d4 = 2 ∧ d6 = 2 ∧ d1 = 3 ∧ d3 = 3 ∧ d5 = 3 ∧ d7 = 3) ∨
    (d1 = 2 ∧ d3 = 2 ∧ d5 = 2 ∧ d7 = 2 ∧ d0 = 3 ∧ d2 = 3 ∧ d4 = 3 ∧ d6 = 3) := by
  have hd0 : d0 = 2 ∨ d0 = 3 := by omega
  have hd1 : d1 = 2 ∨ d1 = 3 := by omega
  rcases hd0 with rfl | rfl
  · have : d1 = 3 := by omega
    have : d7 = 3 := by omega
    have : (3 - d2) + (3 - d3) ≤ 1 := by omega
    have : (3 - d4) + (3 - d5) ≤ 1 := by omega
    have : 3 - d6 ≤ 1 := by omega
    have : d6 = 2 := by omega
    have : d5 = 3 := by omega
    have : d4 = 2 := by omega
    have : d3 = 3 := by omega
    have : d2 = 2 := by omega
    exact Or.inl ⟨rfl, ‹d2 = 2›, ‹d4 = 2›, ‹d6 = 2›, ‹d1 = 3›, ‹d3 = 3›, ‹d5 = 3›, ‹d7 = 3›⟩
  · have : (3 - d1) + (3 - d2) ≤ 1 := by omega
    have : (3 - d3) + (3 - d4) ≤ 1 := by omega
    have : (3 - d5) + (3 - d6) ≤ 1 := by omega
    have : 3 - d7 ≤ 1 := by omega
    have : d7 = 2 := by omega
    have : d6 = 3 := by omega
    have : d5 = 2 := by omega
    have : d4 = 3 := by omega
    have : d3 = 2 := by omega
    have : d2 = 3 := by omega
    have : d1 = 2 := by omega
    exact Or.inr ⟨‹d1 = 2›, ‹d3 = 2›, ‹d5 = 2›, ‹d7 = 2›, rfl, ‹d2 = 3›, ‹d4 = 3›, ‹d6 = 3›⟩
theorem no_mo1_len8_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    {A : Finset V} (hproper : A ≠ Finset.univ)
    {p : List V} (hp : IsHamPathOn G A p) (hmo : AtMostOneOutEnd G A)
    (hL : p.length = 8) (hcyc : G.Adj (p[0]'(by omega)) (p[7]'(by omega))) : False := by
  have hne : A.Nonempty := by
    rw [← hp.2.2.2]; exact ⟨p[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hex4 : 4 ≤ exits G A :=
    exits_ge_four_of_even G hreg hconn hne hproper (by rw [← hp.length_eq, hL]; exact ⟨4, by omega⟩)
  have hge2 : ∀ i : Fin 8, 2 ≤ intDeg G A (p[i.1]'(by omega)) := by
    intro i
    by_cases hi : i.1 = 0 ∨ i.1 = 7
    · rcases hi with h0 | h7
      · have h1 := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 (by omega) (show 0 < p.length by omega)
          (show 7 < p.length by omega) (Or.inl (by omega)) hcyc
        simp [chordDeg, pathDeg, hL, hp.2.2.2] at h1; simp only [h0]; omega
      · have h1 := chordDeg_pos_of_chord hp.2.1 hp.2.2.1 (by omega) (show 7 < p.length by omega)
          (show 0 < p.length by omega) (Or.inr (by omega)) hcyc.symm
        simp [chordDeg, pathDeg, hL, hp.2.2.2] at h1; simp only [h7]; omega
    · have := pathDeg_le_intDeg hp.2.1 hp.2.2.1 (by omega) (show i.1 < p.length by omega)
      simp only [pathDeg, hL, hp.2.2.2] at this; rw [if_neg hi] at this; exact this
  have hno_adj : ∀ k : Fin 8, ¬ (intDeg G A (p[k.1]'(by omega)) < 3 ∧
      intDeg G A (p[(k.1 + 1) % 8]'(by omega)) < 3) := by
    intro k ⟨hk1, hk2⟩
    have hrot := hp.cycleRotate (by omega) (by simpa [hL] using hcyc) (show (k.1 + 1) % 8 < p.length by omega)
    have hprops := cycle_rotate_props hp.2.1 hp.2.2.1 (by omega) (by simpa [hL] using hcyc) (show (k.1 + 1) % 8 < p.length by omega)
    have hstart : (p.drop ((k.1 + 1) % 8) ++ p.take ((k.1 + 1) % 8))[0]'(List.length_pos_of_ne_nil hrot.1) =
        p[(k.1 + 1) % 8]'(by omega) := hprops.2.2.2.2.2
    have hend : (p.drop ((k.1 + 1) % 8) ++ p.take ((k.1 + 1) % 8))[(p.drop ((k.1 + 1) % 8) ++ p.take ((k.1 + 1) % 8)).length - 1]'(by
        have := List.length_pos_of_ne_nil hrot.1; omega) = p[k.1]'(by omega) := by
      have hlen_r : (p.drop ((k.1 + 1) % 8) ++ p.take ((k.1 + 1) % 8)).length = 8 := by rw [hprops.2.2.2.2.1, hL]
      by_cases hk7 : k.1 = 7
      · simp [hL, hk7]
      · have hmod : (k.1 + 1) % 8 = k.1 + 1 := by omega
        have hdl : (p.drop ((k.1 + 1) % 8)).length = 7 - k.1 := by rw [hmod, List.length_drop, hL]; omega
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_take]
        congr 1; omega
    rcases hmo _ hrot with h0 | h1
    · rw [hstart] at h0; omega
    · rw [hend] at h1; omega
  have hsum_ex : exits G A = ∑ k : Fin 8, (3 - intDeg G A (p[k.1]'(by omega))) := by
    unfold exits
    let f : Fin 8 ↪ V := ⟨fun k => p[k.1]'(by omega), fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hp.2.2.1).mp h)⟩
    have hmap : Finset.univ.map f = A := by
      ext v; rw [← hp.2.2.2, mem_toFinset_iff_exists_getElem]
      simp only [Finset.mem_map, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
    rw [← hmap, Finset.sum_map]; rfl
  suffices hmain : ∀ (q : List V) (_ : IsHamPathOn G A q) (_ : q.length = 8),
      G.Adj (q[0]'(by omega)) (q[7]'(by omega)) →
      intDeg G A (q[0]'(by omega)) = 2 → intDeg G A (q[2]'(by omega)) = 2 →
      intDeg G A (q[4]'(by omega)) = 2 → intDeg G A (q[6]'(by omega)) = 2 →
      intDeg G A (q[1]'(by omega)) = 3 → intDeg G A (q[3]'(by omega)) = 3 →
      intDeg G A (q[5]'(by omega)) = 3 → intDeg G A (q[7]'(by omega)) = 3 → False by
    have h0 := hge2 0; have h1 := hge2 1; have h2 := hge2 2; have h3 := hge2 3
    have h4 := hge2 4; have h5 := hge2 5; have h6 := hge2 6; have h7 := hge2 7
    have hl0 := intDeg_le_three G hreg A (p[0]'(by omega))
    have hl1 := intDeg_le_three G hreg A (p[1]'(by omega))
    have hl2 := intDeg_le_three G hreg A (p[2]'(by omega))
    have hl3 := intDeg_le_three G hreg A (p[3]'(by omega))
    have hl4 := intDeg_le_three G hreg A (p[4]'(by omega))
    have hl5 := intDeg_le_three G hreg A (p[5]'(by omega))
    have hl6 := intDeg_le_three G hreg A (p[6]'(by omega))
    have hl7 := intDeg_le_three G hreg A (p[7]'(by omega))
    have ha0 := hno_adj 0; have ha1 := hno_adj 1; have ha2 := hno_adj 2; have ha3 := hno_adj 3
    have ha4 := hno_adj 4; have ha5 := hno_adj 5; have ha6 := hno_adj 6; have ha7 := hno_adj 7
    rw [Fin.sum_univ_eight] at hsum_ex
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 h4 h5 h6 h7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hsum_ex
    change 2 ≤ intDeg G A p[3] at h3; change 2 ≤ intDeg G A p[4] at h4
    change 2 ≤ intDeg G A p[5] at h5; change 2 ≤ intDeg G A p[6] at h6; change 2 ≤ intDeg G A p[7] at h7
    change ¬(intDeg G A p[0] < 3 ∧ intDeg G A p[1] < 3) at ha0
    change ¬(intDeg G A p[1] < 3 ∧ intDeg G A p[2] < 3) at ha1
    change ¬(intDeg G A p[2] < 3 ∧ intDeg G A p[3] < 3) at ha2
    change ¬(intDeg G A p[3] < 3 ∧ intDeg G A p[4] < 3) at ha3
    change ¬(intDeg G A p[4] < 3 ∧ intDeg G A p[5] < 3) at ha4
    change ¬(intDeg G A p[5] < 3 ∧ intDeg G A p[6] < 3) at ha5
    change ¬(intDeg G A p[6] < 3 ∧ intDeg G A p[7] < 3) at ha6
    change ¬(intDeg G A p[7] < 3 ∧ intDeg G A p[0] < 3) at ha7
    change exits G A = (3 - intDeg G A p[0]) + (3 - intDeg G A p[1]) + (3 - intDeg G A p[2]) +
      (3 - intDeg G A p[3]) + (3 - intDeg G A p[4]) + (3 - intDeg G A p[5]) +
      (3 - intDeg G A p[6]) + (3 - intDeg G A p[7]) at hsum_ex
    have hsplit := cycle8_alternating h0 h1 h2 h3 h4 h5 h6 h7
      hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 (by omega)
    rcases hsplit with ⟨e0, e2, e4, e6, o1, o3, o5, o7⟩ | ⟨e1, e3, e5, e7, o0, o2, o4, o6⟩
    · exact hmain p hp hL hcyc e0 e2 e4 e6 o1 o3 o5 o7
    ·
      let q := p.drop 1 ++ p.take 1
      have hq := hp.cycleRotate (by omega) (by simpa [hL] using hcyc) (show 1 < p.length by omega)
      have hqL : q.length = 8 := by simp [q, hL]
      have hqg : ∀ i (hi : i < 7), q[i]'(by omega) = p[i + 1]'(by omega) := by
        intro i hi
        have hdl : (p.drop 1).length = 7 := by simp [hL]
        rw [List.getElem_append_left (by omega), List.getElem_drop]; congr 1; omega
      have hq7 : q[7]'(by omega) = p[0]'(by omega) := by
        have hdl : (p.drop 1).length = 7 := by simp [hL]
        rw [List.getElem_append_right (by omega)]; simp only [List.getElem_take, hdl]
      have hq0 : q[0]'(by omega) = p[1]'(by omega) := hqg 0 (by omega)
      have hq1 : q[1]'(by omega) = p[2]'(by omega) := hqg 1 (by omega)
      have hq2 : q[2]'(by omega) = p[3]'(by omega) := hqg 2 (by omega)
      have hq3 : q[3]'(by omega) = p[4]'(by omega) := hqg 3 (by omega)
      have hq4 : q[4]'(by omega) = p[5]'(by omega) := hqg 4 (by omega)
      have hq5 : q[5]'(by omega) = p[6]'(by omega) := hqg 5 (by omega)
      have hq6 : q[6]'(by omega) = p[7]'(by omega) := hqg 6 (by omega)
      exact hmain q hq hqL (by rw [hq0, hq7]; exact (isChain_adj_succ hp.2.1 (by omega)).symm)
        (by rw [hq0]; exact e1) (by rw [hq2]; exact e3) (by rw [hq4]; exact e5) (by rw [hq6]; exact e7)
        (by rw [hq1]; exact o2) (by rw [hq3]; exact o4) (by rw [hq5]; exact o6) (by rw [hq7]; exact o0)
  intro q hq hqL hqcyc d0 d2 d4 d6 d1 d3 d5 d7
  obtain ⟨w, hw, hwna, h1w⟩ := exists_interior_chord hq (by omega) (by omega) d1
  have hno_even : ∀ k (hk : k < q.length), k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 → k ≠ w := by
    intro k hk hev hkw
    subst hkw
    have hcd := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) hk (by omega) (by omega) h1w.symm
    rcases hev with rfl | rfl | rfl | rfl
    · have := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (show 0 < q.length by omega)
        (show 7 < q.length by omega) (Or.inl (by omega)) hqcyc
      omega
    · simp [chordDeg, pathDeg, hqL, hq.2.2.2, d2] at hcd
    · simp [chordDeg, pathDeg, hqL, hq.2.2.2, d4] at hcd
    · simp [chordDeg, pathDeg, hqL, hq.2.2.2, d6] at hcd
  have hw357 : w = 3 ∨ w = 5 ∨ w = 7 := by
    have hne0 := hno_even 0 (by omega) (Or.inl rfl)
    have hne2 := hno_even 2 (by omega) (Or.inr (Or.inl rfl))
    have hne4 := hno_even 4 (by omega) (Or.inr (Or.inr (Or.inl rfl)))
    have hne6 := hno_even 6 (by omega) (Or.inr (Or.inr (Or.inr rfl)))
    omega
  have e01 : G.Adj (q[0]'(by omega)) (q[1]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e12 : G.Adj (q[1]'(by omega)) (q[2]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e23 : G.Adj (q[2]'(by omega)) (q[3]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e34 : G.Adj (q[3]'(by omega)) (q[4]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e45 : G.Adj (q[4]'(by omega)) (q[5]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e56 : G.Adj (q[5]'(by omega)) (q[6]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e67 : G.Adj (q[6]'(by omega)) (q[7]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  rcases hw357 with rfl | rfl | rfl
  ·
    let σ : List (Fin q.length) :=
      [⟨0, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩, ⟨5, by omega⟩,
       ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    have hnd : σ.Nodup := by
      simp [σ, List.nodup_cons, Fin.ext_iff]
    have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
      simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hqcyc, e67.symm, e56.symm, e45.symm, e34.symm, h1w.symm, e12⟩
    have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
    rcases hmo _ hpath with h0 | h1
    · simp only [σ, List.getElem_map, List.getElem_cons_zero] at h0; omega
    · simp only [σ, List.length_map, List.length_cons, List.length_nil] at h1
      norm_num at h1; omega
  ·
    let σ : List (Fin q.length) :=
      [⟨0, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩, ⟨5, by omega⟩,
       ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
    have hnd : σ.Nodup := by simp [σ, List.nodup_cons, Fin.ext_iff]
    have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
      simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hqcyc, e67.symm, e56.symm, h1w.symm, e12, e23, e34⟩
    have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
    rcases hmo _ hpath with h0 | h1
    · simp only [σ, List.getElem_map, List.getElem_cons_zero] at h0; omega
    · simp only [σ, List.length_map, List.length_cons, List.length_nil] at h1
      norm_num at h1; omega
  ·
    let σ : List (Fin q.length) :=
      [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
       ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
    have hnd : σ.Nodup := by simp [σ, List.nodup_cons, Fin.ext_iff]
    have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
      simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨e23, e34, e45, e56, e67, h1w.symm, e01.symm⟩
    have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
    rcases hmo _ hpath with h0 | h1
    · simp only [σ, List.getElem_map, List.getElem_cons_zero] at h0; omega
    · simp only [σ, List.length_map, List.length_cons, List.length_nil] at h1
      norm_num at h1; omega
theorem no_mo1_len8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} (hproper : A ≠ Finset.univ)
    {p : List V} (hp : IsHamPathOn G A p) (hmo : AtMostOneOutEnd G A)
    (hL : p.length = 8) : False := by
  by_cases hcyc : G.Adj (p[0]'(by omega)) (p[7]'(by omega))
  · exact no_mo1_len8_cycle G hreg hconn hproper hp hmo hL hcyc
  suffices hdir : ∀ (q : List V) (_ : IsHamPathOn G A q) (_ : q.length = 8),
      ¬ G.Adj (q[0]'(by omega)) (q[7]'(by omega)) →
      intDeg G A (q[0]'(by omega)) = 3 → False by
    rcases hmo p hp with h0 | h1
    · exact hdir p hp hL hcyc h0
    · have hr := hp.reverse
      have hrL : p.reverse.length = 8 := by simp [hL]
      have hr0 : p.reverse[0]'(by omega) = p[7]'(by omega) := by simp [List.getElem_reverse, hL]
      have hr7 : p.reverse[7]'(by omega) = p[0]'(by omega) := by simp [List.getElem_reverse, hL]
      exact hdir p.reverse hr hrL (by rw [hr0, hr7]; exact fun h => hcyc h.symm)
        (by rw [hr0]; simpa [hL] using h1)
  intro q hq hqL hqnc hqd0
  have hne : A.Nonempty := by
    rw [← hq.2.2.2]; exact ⟨q[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hex4 : 4 ≤ exits G A :=
    exits_ge_four_of_even G hreg hconn hne hproper (by rw [← hq.length_eq, hqL]; exact ⟨4, by omega⟩)
  have hsum_cd := sum_chordDeg_eq hreg hq.2.1 hq.2.2.1 (by omega)
  rw [hq.2.2.2] at hsum_cd
  have hsum_le6 : ∑ i : Fin q.length, chordDeg G q i.1 ≤ 6 := by omega
  have hqd0' : intDeg G q.toFinset (q[0]'(by omega)) = 3 := by rw [hq.2.2.2]; exact hqd0
  obtain ⟨a, b, ha2, hab, hbl, hadja, hadjb⟩ :=
    exists_two_left_chords hq.2.1 hq.2.2.1 (by omega) hqd0' (by simpa [hqL] using hqnc)
  have hq7_lt3 : intDeg G A (q[7]'(by omega)) < 3 := by
    by_contra hge
    have hqd7 : intDeg G q.toFinset (q[7]'(by omega)) = 3 := by
      have := intDeg_le_three G hreg A (q[7]'(by omega)); rw [hq.2.2.2]; omega
    obtain ⟨c, d, hc1, hcd, hdl', hadjc, hadjd⟩ :=
      exists_two_right_chords hq.2.1 hq.2.2.1 (by omega) (by simpa [hqL] using hqd7) (by simpa [hqL] using hqnc)
    have hdisj : ∀ x (hx1 : 2 ≤ x) (hxl : x ≤ 5),
        G.Adj (q[0]'(by omega)) (q[x]'(by omega)) → G.Adj (q[x]'(by omega)) (q[7]'(by omega)) → False := by
      intro x hx1 hxl h0x hx7
      have h4 : ({q[x - 1]'(by omega), q[x + 1]'(by omega), q[0]'(by omega), q[7]'(by omega)} : Finset V) ⊆
          G.neighborFinset q[x] ∩ q.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · have hlt : x - 1 + 1 < q.length := by omega
          have heq : x - 1 + 1 = x := by omega
          exact ⟨by simpa [heq] using (isChain_adj_succ hq.2.1 hlt).symm, List.getElem_mem _⟩
        · exact ⟨isChain_adj_succ hq.2.1 (by omega), List.getElem_mem _⟩
        · exact ⟨h0x.symm, List.getElem_mem _⟩
        · exact ⟨hx7, List.getElem_mem _⟩
      have hc4 := Finset.card_le_card h4
      have hne_i : ∀ u v (hu : u < q.length) (hv : v < q.length), u ≠ v → q[u] ≠ q[v] :=
        fun u v hu hv hne h => hne ((List.Nodup.getElem_inj_iff hq.2.2.1).mp h)
      rw [Finset.card_insert_of_notMem (by simp [hne_i _ _ _ _ (by omega : x-1≠x+1),
            hne_i _ _ _ _ (by omega : x-1≠0), hne_i _ _ _ _ (by omega : x-1≠7)]),
          Finset.card_insert_of_notMem (by simp [hne_i _ _ _ _ (by omega : x+1≠0),
            hne_i _ _ _ _ (by omega : x+1≠7)]),
          Finset.card_pair (hne_i _ _ _ _ (by omega : 0≠7))] at hc4
      have := intDeg_le_three G hreg q.toFinset q[x]; unfold intDeg at this; omega
    have hac : a ≠ c := fun h => by subst h; exact hdisj a (by omega) (by omega) hadja (by simpa [hqL] using hadjc)
    have had : a ≠ d := fun h => by subst h; exact hdisj a (by omega) (by omega) hadja (by simpa [hqL] using hadjd)
    have hbc : b ≠ c := fun h => by subst h; exact hdisj b (by omega) (by omega) hadjb (by simpa [hqL] using hadjc)
    have hbd : b ≠ d := fun h => by subst h; exact hdisj b (by omega) (by omega) hadjb (by simpa [hqL] using hadjd)
    let I6 : Finset (Fin q.length) :=
      {⟨0, by omega⟩, ⟨7, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩}
    have h0cd : chordDeg G q 0 = 2 := by simp [chordDeg, pathDeg, hqL, hqd0']
    have h7cd : chordDeg G q 7 = 2 := by simp [chordDeg, pathDeg, hqL, hqd7]
    have hacd : 1 ≤ chordDeg G q a := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (by omega) (by omega) (Or.inr (by omega)) hadja.symm
    have hbcd : 1 ≤ chordDeg G q b := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (by omega) (by omega) (Or.inr (by omega)) hadjb.symm
    have hccd : 1 ≤ chordDeg G q c := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega)
      (show c < q.length by omega) (show 7 < q.length by omega) (Or.inl (by omega)) (by simpa [hqL] using hadjc)
    have hdcd : 1 ≤ chordDeg G q d := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega)
      (show d < q.length by omega) (show 7 < q.length by omega) (Or.inl (by omega)) (by simpa [hqL] using hadjd)
    have hsum6 : 8 ≤ ∑ i ∈ I6, chordDeg G q i.1 := by
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_singleton]
      dsimp only; omega
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := I6) (f := fun i : Fin q.length => chordDeg G q i.1) (fun _ => Nat.zero_le _)
    omega
  have hend7_deg3 : ∀ r : List V, (hr : IsHamPathOn G A r) →
      r[r.length - 1]'(by have := List.length_pos_of_ne_nil hr.1; omega) = q[7]'(by omega) →
      intDeg G A (r[0]'(List.length_pos_of_ne_nil hr.1)) = 3 := by
    intro r hr hlast
    rcases hmo r hr with h0 | h1
    · exact h0
    · rw [hlast] at h1; omega
  have ha1_deg : intDeg G A (q[a - 1]'(by omega)) = 3 := by
    have hr := hq.posaLeft (by omega) (by omega) hadja
    have hprops := posaLeft_props hq.2.1 hq.2.2.1 (by omega) (by omega) hadja
    have h0 := hend7_deg3 _ hr (by simp only [hprops.2.2.2.2.1, hqL]; simpa [hqL] using hprops.2.2.2.2.2.2)
    simpa [hprops.2.2.2.2.2.1] using h0
  have hb1_deg : intDeg G A (q[b - 1]'(by omega)) = 3 := by
    have hr := hq.posaLeft (by omega) (by omega) hadjb
    have hprops := posaLeft_props hq.2.1 hq.2.2.1 (by omega) (by omega) hadjb
    have h0 := hend7_deg3 _ hr (by simp only [hprops.2.2.2.2.1, hqL]; simpa [hqL] using hprops.2.2.2.2.2.2)
    simpa [hprops.2.2.2.2.2.1] using h0
  obtain ⟨w, hw, hwna, ha1w⟩ := exists_interior_chord hq (by omega) (by omega) ha1_deg
  have hne_0ab : w ≠ 0 ∧ w ≠ a ∧ w ≠ b := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0; subst h0
      have h4 : ({q[1]'(by omega), q[a]'(by omega), q[b]'(by omega), q[a - 1]'(by omega)} : Finset V) ⊆
          G.neighborFinset q[0] ∩ q.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨isChain_adj_succ hq.2.1 (by omega), List.getElem_mem _⟩
        · exact ⟨hadja, List.getElem_mem _⟩
        · exact ⟨hadjb, List.getElem_mem _⟩
        · exact ⟨ha1w.symm, List.getElem_mem _⟩
      have hc4 := Finset.card_le_card h4
      have hne_i : ∀ u v (hu : u < q.length) (hv : v < q.length), u ≠ v → q[u] ≠ q[v] :=
        fun u v hu hv hne h => hne ((List.Nodup.getElem_inj_iff hq.2.2.1).mp h)
      rw [Finset.card_insert_of_notMem (by simp [hne_i _ _ _ _ (by omega : 1≠a),
            hne_i _ _ _ _ (by omega : 1≠b), hne_i _ _ _ _ (by omega : 1≠a-1)]),
          Finset.card_insert_of_notMem (by simp [hne_i _ _ _ _ (by omega : a≠b),
            hne_i _ _ _ _ (by omega : a≠a-1)]),
          Finset.card_pair (hne_i _ _ _ _ (by omega : b≠a-1))] at hc4
      unfold intDeg at hqd0'; omega
    · intro ha; omega
    · intro hb
      have ha1b : G.Adj (q[a - 1]'(by omega)) (q[b]'(by omega)) := by simpa [hb] using ha1w
      have h4 : ({q[b - 1]'(by omega), q[b + 1]'(by omega), q[0]'(by omega), q[a - 1]'(by omega)} : Finset V) ⊆
          G.neighborFinset q[b] ∩ q.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · have hlt : b - 1 + 1 < q.length := by omega
          have heq : b - 1 + 1 = b := by omega
          exact ⟨by simpa [heq] using (isChain_adj_succ hq.2.1 hlt).symm, List.getElem_mem _⟩
        · exact ⟨isChain_adj_succ hq.2.1 (by omega), List.getElem_mem _⟩
        · exact ⟨hadjb.symm, List.getElem_mem _⟩
        · exact ⟨ha1b.symm, List.getElem_mem _⟩
      have hc4 := Finset.card_le_card h4
      have hne_i : ∀ u v (hu : u < q.length) (hv : v < q.length), u ≠ v → q[u] ≠ q[v] :=
        fun u v hu hv hne h => hne ((List.Nodup.getElem_inj_iff hq.2.2.1).mp h)
      rw [Finset.card_insert_of_notMem (by simp [hne_i _ _ _ _ (by omega : b-1≠b+1),
            hne_i _ _ _ _ (by omega : b-1≠0), hne_i _ _ _ _ (by omega : b-1≠a-1)]),
          Finset.card_insert_of_notMem (by simp [hne_i _ _ _ _ (by omega : b+1≠0),
            hne_i _ _ _ _ (by omega : b+1≠a-1)]),
          Finset.card_pair (hne_i _ _ _ _ (by omega : 0≠a-1))] at hc4
      have := intDeg_le_three G hreg q.toFinset q[b]; unfold intDeg at this; omega
  let I5 : Finset (Fin q.length) :=
    {⟨0, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩, ⟨a - 1, by omega⟩, ⟨w, by omega⟩}
  have h0cd : chordDeg G q 0 = 2 := by simp [chordDeg, pathDeg, hqL, hqd0']
  have hacd : 1 ≤ chordDeg G q a := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (by omega) (by omega) (Or.inr (by omega)) hadja.symm
  have hbcd : 1 ≤ chordDeg G q b := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (by omega) (by omega) (Or.inr (by omega)) hadjb.symm
  have ha1cd : 1 ≤ chordDeg G q (a - 1) := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (by omega) (by omega) (by omega) ha1w
  have hwcd : 1 ≤ chordDeg G q w := chordDeg_pos_of_chord hq.2.1 hq.2.2.1 (by omega) (by omega) (by omega) (by omega) ha1w.symm
  have hI5_sum : 6 ≤ ∑ i ∈ I5, chordDeg G q i.1 := by
    rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_singleton]
    dsimp only; omega
  have hdeg3_in_I5 : ∀ k (hk : k < q.length), intDeg G A (q[k]'(by omega)) = 3 →
      k = 0 ∨ k = a ∨ k = b ∨ k = a - 1 ∨ k = w := by
    intro k hk hdk
    have hcd1 : 1 ≤ chordDeg G q k := by
      simp only [chordDeg, hk, dite_true, pathDeg, hq.2.2.2, hdk]; split_ifs <;> omega
    have hmem : (⟨k, hk⟩ : Fin q.length) ∈ I5 := by
      by_contra hnm
      have hle := Finset.sum_le_univ_sum_of_nonneg (s := insert ⟨k, hk⟩ I5)
        (f := fun i : Fin q.length => chordDeg G q i.1) (fun _ => Nat.zero_le _)
      rw [Finset.sum_insert hnm] at hle; dsimp only at hle; omega
    simp only [I5, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    omega
  by_cases hw7 : w = 7
  · subst hw7
    have hr := hq.posaLeft (by omega) (by omega) hadja
    have hprops := posaLeft_props hq.2.1 hq.2.2.1 (by omega) (by omega) hadja
    have hcyc' : G.Adj ((posaLeft q a)[0]'(by omega)) ((posaLeft q a)[7]'(by omega)) := by
      have h0' : (posaLeft q a)[0]'(by omega) = q[a - 1]'(by omega) := hprops.2.2.2.2.2.1
      have h7' : (posaLeft q a)[7]'(by omega) = q[7]'(by omega) := by simpa [hqL] using hprops.2.2.2.2.2.2
      rw [h0', h7']; exact ha1w
    exact no_mo1_len8_cycle G hreg hconn hproper hr hmo (by rw [hprops.2.2.2.2.1, hqL]) hcyc'
  have hposa2_gt : w > a → intDeg G A (q[w - 1]'(by omega)) = 3 := by
    intro hwa
    have hr1 := hq.posaLeft (by omega) (by omega) hadja
    have hp1 := posaLeft_props hq.2.1 hq.2.2.1 (by omega) (by omega) hadja
    have hr1L : (posaLeft q a).length = 8 := by rw [hp1.2.2.2.2.1, hqL]
    have hr1_0 : (posaLeft q a)[0]'(by omega) = q[a - 1]'(by omega) := hp1.2.2.2.2.2.1
    have hr1_w : (posaLeft q a)[w]'(by omega) = q[w]'(by omega) := by
      unfold posaLeft
      have hl : (q.take a).reverse.length = a := by rw [List.length_reverse, List.length_take_of_le (by omega)]
      rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
    have hr1_w1 : (posaLeft q a)[w - 1]'(by omega) = q[w - 1]'(by omega) := by
      unfold posaLeft
      have hl : (q.take a).reverse.length = a := by rw [List.length_reverse, List.length_take_of_le (by omega)]
      rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
    have hch1 : G.Adj ((posaLeft q a)[0]'(by omega)) ((posaLeft q a)[w]'(by omega)) := by
      rw [hr1_0, hr1_w]; exact ha1w
    have hr2 := hr1.posaLeft (by omega) (by omega) hch1
    have hp2 := posaLeft_props hr1.2.1 hr1.2.2.1 (by omega) (by omega) hch1
    have hlast2 : (posaLeft (posaLeft q a) w)[(posaLeft (posaLeft q a) w).length - 1]'(by omega) = q[7]'(by omega) := by
      have hlen2 : (posaLeft (posaLeft q a) w).length = (posaLeft q a).length := hp2.2.2.2.2.1
      simp only [hlen2, hr1L]
      have h2l := hp2.2.2.2.2.2.2; simp only [hr1L] at h2l
      rw [h2l]; simpa [hqL] using hp1.2.2.2.2.2.2
    have h0 := hend7_deg3 _ hr2 hlast2
    have hst := hp2.2.2.2.2.2.1; rw [hr1_w1] at hst
    simpa [hst] using h0
  have hposa2_lt : w + 2 ≤ a - 1 → intDeg G A (q[w + 1]'(by omega)) = 3 := by
    intro hwa
    have hr1 := hq.posaLeft (by omega) (by omega) hadja
    have hp1 := posaLeft_props hq.2.1 hq.2.2.1 (by omega) (by omega) hadja
    have hr1L : (posaLeft q a).length = 8 := by rw [hp1.2.2.2.2.1, hqL]
    have hr1_0 : (posaLeft q a)[0]'(by omega) = q[a - 1]'(by omega) := hp1.2.2.2.2.2.1
    have hidx : a - 1 - w < (posaLeft q a).length := by omega
    have hr1_w : (posaLeft q a)[a - 1 - w]'(by omega) = q[w]'(by omega) := by
      have hl : (q.take a).reverse.length = a := by rw [List.length_reverse, List.length_take_of_le (by omega)]
      simp only [posaLeft]
      rw [List.getElem_append_left (by omega), List.getElem_reverse]
      simp only [List.length_take_of_le (by omega : a ≤ q.length), List.getElem_take]
      congr 1; omega
    have hr1_w1 : (posaLeft q a)[a - 1 - w - 1]'(by omega) = q[w + 1]'(by omega) := by
      have hl : (q.take a).reverse.length = a := by rw [List.length_reverse, List.length_take_of_le (by omega)]
      simp only [posaLeft]
      rw [List.getElem_append_left (by omega), List.getElem_reverse]
      simp only [List.length_take_of_le (by omega : a ≤ q.length), List.getElem_take]
      congr 1; omega
    have hch1 : G.Adj ((posaLeft q a)[0]'(by omega)) ((posaLeft q a)[a - 1 - w]'(by omega)) := by
      rw [hr1_0, hr1_w]; exact ha1w
    have hr2 := hr1.posaLeft (by omega) (by omega) hch1
    have hp2 := posaLeft_props hr1.2.1 hr1.2.2.1 (by omega) (by omega) hch1
    have hlast2 : (posaLeft (posaLeft q a) (a - 1 - w))[(posaLeft (posaLeft q a) (a - 1 - w)).length - 1]'(by omega) = q[7]'(by omega) := by
      have hlen2 : (posaLeft (posaLeft q a) (a - 1 - w)).length = (posaLeft q a).length := hp2.2.2.2.2.1
      simp only [hlen2, hr1L]
      have h2l := hp2.2.2.2.2.2.2; simp only [hr1L] at h2l
      rw [h2l]; simpa [hqL] using hp1.2.2.2.2.2.2
    have h0 := hend7_deg3 _ hr2 hlast2
    have hst := hp2.2.2.2.2.2.1; rw [hr1_w1] at hst
    simpa [hst] using h0
  have e01 : G.Adj (q[0]'(by omega)) (q[1]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e12 : G.Adj (q[1]'(by omega)) (q[2]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e23 : G.Adj (q[2]'(by omega)) (q[3]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e34 : G.Adj (q[3]'(by omega)) (q[4]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e45 : G.Adj (q[4]'(by omega)) (q[5]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e56 : G.Adj (q[5]'(by omega)) (q[6]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have e67 : G.Adj (q[6]'(by omega)) (q[7]'(by omega)) := isChain_adj_succ hq.2.1 (by omega)
  have hne_i : ∀ u v (hu : u < q.length) (hv : v < q.length), u ≠ v → q[u] ≠ q[v] :=
    fun u v hu hv hne h => hne ((List.Nodup.getElem_inj_iff hq.2.2.1).mp h)
  have hb1_in := hdeg3_in_I5 (b - 1) (by omega) hb1_deg
  have hbw : b = a + 1 ∨ w = b - 1 := by omega
  rcases hbw with hba1 | hwb1
  ·
    by_cases ha2_eq : a = 2
    · exact not_diamond hdf (by simpa [ha2_eq] using hadja) (hne_i 1 3 (by omega) (by omega) (by omega))
        e01 e12.symm (by simpa [hba1, ha2_eq] using hadjb) e23
    rcases Nat.lt_or_gt_of_ne (show w ≠ a by omega) with hwlt | hwgt
    ·
      have hdeg_w1 := hposa2_lt (by omega)
      have := hdeg3_in_I5 (w + 1) (by omega) hdeg_w1
      omega
    ·
      have hdeg_w1 := hposa2_gt hwgt
      have hin := hdeg3_in_I5 (w - 1) (by omega) hdeg_w1
      have hwa2 : w = a + 2 := by omega
      have ha34 : a = 3 ∨ a = 4 := by omega
      rcases ha34 with rfl | rfl
      ·
        let σ : List (Fin q.length) :=
          [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
           ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
        have hnd : σ.Nodup := by simp [σ, List.nodup_cons, Fin.ext_iff]
        have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
          simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e01.symm, by simpa [hba1] using hadjb, e34.symm, e23.symm, by simpa [hwa2] using ha1w, e56, e67⟩
        have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
        have h1d := hend7_deg3 _ hpath (by simp [σ])
        simp only [σ, List.getElem_map, List.getElem_cons_zero] at h1d
        have := hdeg3_in_I5 1 (by omega) h1d; omega
      ·
        let σ : List (Fin q.length) :=
          [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩,
           ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
        have hnd : σ.Nodup := by simp [σ, List.nodup_cons, Fin.ext_iff]
        have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
          simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e12.symm, e01.symm, by simpa [hba1] using hadjb, e45.symm, e34.symm, by simpa [hwa2] using ha1w, e67⟩
        have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
        have h2d := hend7_deg3 _ hpath (by simp [σ])
        simp only [σ, List.getElem_map, List.getElem_cons_zero] at h2d
        have := hdeg3_in_I5 2 (by omega) h2d; omega
  ·
    have hdeg_w1 := hposa2_gt (by omega)
    have hin := hdeg3_in_I5 (w - 1) (by omega) hdeg_w1
    have hba2 : b = a + 2 := by omega
    have ha234 : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha234 with rfl | rfl | rfl
    ·
      exact not_diamond hdf e12 (hne_i 0 3 (by omega) (by omega) (by omega))
        e01.symm (by simpa using hadja.symm) (by simpa [hwb1, hba2] using ha1w) e23
    ·
      let σ : List (Fin q.length) :=
        [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
         ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
      have hnd : σ.Nodup := by simp [σ, List.nodup_cons, Fin.ext_iff]
      have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
        simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨e12, by simpa [hwb1, hba2] using ha1w, e34.symm, hadja.symm, by simpa [hba2] using hadjb, e56, e67⟩
      have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
      have h1d := hend7_deg3 _ hpath (by simp [σ])
      simp only [σ, List.getElem_map, List.getElem_cons_zero] at h1d
      have := hdeg3_in_I5 1 (by omega) h1d; omega
    ·
      let σ : List (Fin q.length) :=
        [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩,
         ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
      have hnd : σ.Nodup := by simp [σ, List.nodup_cons, Fin.ext_iff]
      have hch : (σ.map (fun i => q[i.1])).IsChain G.Adj := by
        simp only [σ, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨e12, e23, by simpa [hwb1, hba2] using ha1w, e45.symm, hadja.symm, by simpa [hba2] using hadjb, e67⟩
      have hpath := isHamPathOn_of_idxList hq σ hnd (by simp [σ, hqL]) hch
      have h1d := hend7_deg3 _ hpath (by simp [σ])
      simp only [σ, List.getElem_map, List.getElem_cons_zero] at h1d
      have := hdeg3_in_I5 1 (by omega) h1d; omega
end H1Len8_11

open H1Base H1Vdp H1DomPath H1Short H1Len8_11
namespace H1PTree
def unpackChunk : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, v, acc => unpackChunk n (v >>> 6) ((v &&& 63) :: acc)
def revAppend : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAppend xs (x :: acc)
def unpackAll : List (Nat × Nat) → List Nat
  | [] => []
  | (n, v) :: rest => revAppend (unpackChunk n v []) (unpackAll rest)
inductive ExtReason where
  | cyc (rec : List Nat)
  | d0210 (rec : List Nat) (i j : Nat)
mutual
inductive PTree where
  | fail
  | dom (D : List Nat)
  | dom0210 (rec : List Nat) (i j : Nat)
  | cyc (rec : List Nat)
  | b3 (rec : List Nat)
  | twoOut (rec : List Nat)
  | degSum (qs : List (List Nat × Bool))
  | branch (rec : List Nat) (side : Bool) (exts : List (Nat × ExtReason)) (children : PChildren)
inductive PChildren where
  | nil
  | cons (v : Nat) (t : PTree) (rest : PChildren)
end
def takeN : Nat → List Nat → List Nat × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let p := takeN n xs; (x :: p.1, p.2)
  | _, [] => ([], [])
def parseRec : List Nat → List Nat × List Nat
  | n :: xs => takeN n xs
  | [] => ([], [])
def parseExts : Nat → List Nat → List (Nat × ExtReason) × List Nat
  | 0, xs => ([], xs)
  | n + 1, v :: 0 :: xs =>
    let p1 := parseRec xs
    let p2 := parseExts n p1.2
    ((v, .cyc p1.1) :: p2.1, p2.2)
  | n + 1, v :: 1 :: xs =>
    let p1 := parseRec xs
    match p1.2 with
    | i :: j :: xs2 =>
      let p2 := parseExts n xs2
      ((v, .d0210 p1.1 i j) :: p2.1, p2.2)
    | _ => ([], [])
  | _, _ => ([], [])
def parseDegSum : Nat → List Nat → List (List Nat × Bool) × List Nat
  | 0, xs => ([], xs)
  | n + 1, xs =>
    let p1 := parseRec xs
    match p1.2 with
    | s :: xs2 =>
      let p2 := parseDegSum n xs2
      ((p1.1, s == 1) :: p2.1, p2.2)
    | _ => ([], [])
def parseChWith (f : List Nat → PTree × List Nat) : Nat → List Nat → PChildren × List Nat
  | 0, xs => (.nil, xs)
  | n + 1, v :: xs =>
    let p1 := f xs
    let p2 := parseChWith f n p1.2
    (.cons v p1.1 p2.1, p2.2)
  | _, _ => (.nil, [])
def parseNodeS : Nat → List Nat → PTree × List Nat
  | 0, xs => (.fail, xs)
  | _ + 1, 0 :: k :: xs =>
    let p1 := takeN k xs; (.dom p1.1, p1.2)
  | _ + 1, 1 :: xs =>
    let p1 := parseRec xs
    match p1.2 with
    | i :: j :: xs2 => (.dom0210 p1.1 i j, xs2)
    | _ => (.fail, [])
  | _ + 1, 2 :: xs =>
    let p1 := parseRec xs; (.cyc p1.1, p1.2)
  | _ + 1, 3 :: xs =>
    let p1 := parseRec xs; (.b3 p1.1, p1.2)
  | _ + 1, 4 :: xs =>
    let p1 := parseRec xs; (.twoOut p1.1, p1.2)
  | _ + 1, 5 :: k :: xs =>
    let p1 := parseDegSum k xs; (.degSum p1.1, p1.2)
  | d + 1, 6 :: xs =>
    let p1 := parseRec xs
    match p1.2 with
    | s :: ne :: xs2 =>
      let p2 := parseExts ne xs2
      match p2.2 with
      | nc :: xs4 =>
        let p3 := parseChWith (parseNodeS d) nc xs4
        (.branch p1.1 (s == 1) p2.1 p3.1, p3.2)
      | _ => (.fail, [])
    | _ => (.fail, [])
  | _, _ => (.fail, [])
def parseTreeS (chunks : List (Nat × Nat)) : PTree :=
  (parseNodeS 20 (unpackAll chunks)).1
structure PTreeCfg where
  L : Nat
  C : Nat
  targetEnd : Nat
  kDom : Nat
  hasDom : Bool
  mode : Nat
  reqY : Nat
def rowMask (adjM u : Nat) : Nat := (adjM >>> (u * 20)) &&& 0xFFFFF
def testEdge (M u v : Nat) : Bool := ((M >>> (u * 20 + v)) &&& 1) == 1
def addEdge (M u v : Nat) : Nat := M ||| (1 <<< (u * 20 + v)) ||| (1 <<< (v * 20 + u))
def pathAdjM : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => pathAdjM i (addEdge acc i (i + 1))
def initPathM (L : Nat) : Nat := pathAdjM (L - 1) 0
def ctz20 (m : Nat) : Nat :=
  let n0 := if (m &&& 0xFFFF) == 0 then 16 else 0
  let m0 := m >>> n0
  let n1 := if (m0 &&& 0xFF) == 0 then 8 else 0
  let m1 := m0 >>> n1
  let n2 := if (m1 &&& 0xF) == 0 then 4 else 0
  let m2 := m1 >>> n2
  let n3 := if (m2 &&& 0x3) == 0 then 2 else 0
  let m3 := m2 >>> n3
  let n4 := if (m3 &&& 0x1) == 0 then 1 else 0
  n0 + n1 + n2 + n3 + n4
def pop4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4
def pop20 (m : Nat) : Nat :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15) +
  pop4 ((m >>> 12) &&& 15) + pop4 ((m >>> 16) &&& 15)
def degM (adjM u : Nat) : Nat := pop20 (rowMask adjM u)
def getNth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getNth xs n
def mkRangeAux : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => mkRangeAux n (n :: acc)
def splitAtAux : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, xs, acc => (acc, xs)
  | n + 1, x :: xs, acc => splitAtAux n xs (x :: acc)
  | _, [], acc => (acc, [])
def posaLeftList (p : List Nat) (a : Nat) : List Nat :=
  let pr := splitAtAux a p []
  pr.1 ++ pr.2
def posaRightList (p : List Nat) (b : Nat) : List Nat :=
  let pr := splitAtAux (b + 1) p []
  revAppend pr.1 (revAppend pr.2 [])
def applyRecAux (L mode adjM : Nat) : List Nat → List Nat → Option (List Nat)
  | [], p => some p
  | step :: rest, p =>
    if step < 20 then
      let a := step
      let okA := if mode == 1 then (2 ≤ a && a < L) else (2 ≤ a && a + 1 < L)
      if okA then
        let u := getNth p 0
        let w := getNth p a
        if testEdge adjM u w then applyRecAux L mode adjM rest (posaLeftList p a) else none
      else none
    else
      if mode == 1 then none
      else
        let b := step - 20
        if 1 ≤ b && b + 2 ≤ L then
          let v := getNth p (L - 1)
          let w := getNth p b
          if testEdge adjM v w then applyRecAux L mode adjM rest (posaRightList p b) else none
        else none
def applyRec (L mode adjM : Nat) (rec : List Nat) : Option (List Nat) :=
  applyRecAux L mode adjM rec (mkRangeAux L [])
def hasDiamondM (adjM u v : Nat) : Bool :=
  let ru := rowMask adjM u
  let rv := rowMask adjM v
  let com := ru &&& rv
  if com == 0 then false
  else if (com &&& (com - 1)) != 0 then true
  else
    let w := ctz20 com
    let rw := rowMask adjM w
    (((ru &&& rw) &&& (0xFFFFF ^^^ (1 <<< v))) != 0) ||
    (((rv &&& rw) &&& (0xFFFFF ^^^ (1 <<< u))) != 0)
def check0210 (targetEnd i j : Nat) : Bool :=
  i + 2 ≤ j && j < targetEnd && ((i % 3 == 0 && j % 3 == 2) || (i % 3 == 1 && j % 3 == 0))
def checkExt (cfg : PTreeCfg) (adjM u v : Nat) : ExtReason → Bool
  | .cyc rec =>
    if cfg.mode == 1 then false
    else
      match applyRec cfg.L cfg.mode adjM rec with
      | some p =>
        let a := getNth p 0; let b := getNth p (cfg.L - 1)
        (a == u && b == v) || (a == v && b == u)
      | none => false
  | .d0210 rec i j =>
    if !(cfg.hasDom && cfg.reqY ≥ cfg.L && cfg.targetEnd % 3 == 1 && cfg.kDom == cfg.targetEnd / 3) then false
    else
      match applyRec cfg.L cfg.mode adjM rec with
      | some p =>
        let a := getNth p i; let b := getNth p j
        check0210 cfg.targetEnd i j && ((a == u && b == v) || (a == v && b == u))
      | none => false
def lookupExt : List (Nat × ExtReason) → Nat → Option ExtReason
  | [], _ => none
  | (w, r) :: rest, v => if w == v then some r else lookupExt rest v
def domMask (adjM : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => domMask adjM ds (acc ||| (1 <<< d) ||| rowMask adjM d)
def listLen : List Nat → Nat
  | [] => 0
  | _ :: xs => listLen xs + 1
def allLt (L : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => x < L && allLt L xs
def memNat : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, y => x == y || memNat xs y
def findPos : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, y, idx => if x == y then some idx else findPos xs y (idx + 1)
def maxDegAt (cfg : PTreeCfg) (v : Nat) : Nat :=
  if cfg.mode == 1 then (if v == cfg.L - 1 then 2 else 3)
  else if cfg.mode == 2 then (if v == cfg.reqY || v == cfg.L - 1 then 2 else 3)
  else 3
def endpointForced (cfg : PTreeCfg) (p : List Nat) (side : Bool) : Option Nat :=
  let u0 := getNth p 0
  let u1 := getNth p (cfg.L - 1)
  if cfg.mode == 0 then some (if side then u1 else u0)
  else if cfg.mode == 1 then if side then none else some u0
  else if cfg.mode == 2 then
    if side then (if u0 == cfg.reqY || u0 == cfg.L - 1 then some u1 else none)
    else (if u1 == cfg.reqY || u1 == cfg.L - 1 then some u0 else none)
  else none
def checkDegSumAux (cfg : PTreeCfg) (adjM : Nat) : List (List Nat × Bool) → Nat → Nat → Option Nat
  | [], _, acc => some acc
  | (rec, side) :: rest, seenMask, acc =>
    match applyRec cfg.L cfg.mode adjM rec with
    | none => none
    | some p =>
      match endpointForced cfg p side with
      | none => none
      | some u =>
        let bit := 1 <<< u
        if (seenMask &&& bit) != 0 then none
        else checkDegSumAux cfg adjM rest (seenMask ||| bit) (acc + (3 - degM adjM u))
def chMask : PChildren → Nat → Nat
  | .nil, acc => acc
  | .cons v _ rest, acc => chMask rest (acc ||| (1 <<< v))
def checkAllV (cfg : PTreeCfg) (adjM forbM u chM : Nat) (exts : List (Nat × ExtReason)) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let ok :=
      v == u || testEdge adjM u v || testEdge forbM u v ||
      degM adjM v ≥ maxDegAt cfg v || hasDiamondM adjM u v || (((chM >>> v) &&& 1) == 1) ||
      match lookupExt exts v with
      | some r => checkExt cfg adjM u v r
      | none => false
    ok && checkAllV cfg adjM forbM u chM exts v
mutual
def checkTreeS (cfg : PTreeCfg) (numE adjM forbM : Nat) : PTree → Bool
  | .fail => false
  | .dom D =>
    cfg.hasDom && listLen D ≤ cfg.kDom && allLt cfg.L D &&
    (cfg.reqY ≥ cfg.L || memNat D cfg.reqY) &&
    ((domMask adjM D 0) &&& ((1 <<< cfg.targetEnd) - 1)) == ((1 <<< cfg.targetEnd) - 1)
  | .dom0210 rec i j =>
    cfg.hasDom && cfg.reqY ≥ cfg.L && cfg.targetEnd % 3 == 1 && cfg.kDom == cfg.targetEnd / 3 &&
    match applyRec cfg.L cfg.mode adjM rec with
    | some p => check0210 cfg.targetEnd i j && testEdge adjM (getNth p i) (getNth p j)
    | none => false
  | .cyc rec =>
    cfg.mode != 1 &&
    match applyRec cfg.L cfg.mode adjM rec with
    | some p => testEdge adjM (getNth p 0) (getNth p (cfg.L - 1))
    | none => false
  | .b3 rec =>
    cfg.mode == 2 &&
    match applyRec cfg.L cfg.mode adjM rec with
    | some p =>
      match findPos p cfg.reqY 0 with
      | some idx => idx % 3 != 2 || idx == 0 || idx == cfg.L - 1
      | none => false
    | none => false
  | .twoOut rec =>
    cfg.mode == 2 &&
    match applyRec cfg.L cfg.mode adjM rec with
    | some p =>
      let u0 := getNth p 0; let u1 := getNth p (cfg.L - 1)
      (u0 == cfg.reqY || u0 == cfg.L - 1) && (u1 == cfg.reqY || u1 == cfg.L - 1)
    | none => false
  | .degSum qs =>
    match checkDegSumAux cfg adjM qs 0 0 with
    | some tot => tot > 2 * (cfg.C - numE)
    | none => false
  | .branch rec side exts children =>
    match applyRec cfg.L cfg.mode adjM rec with
    | none => false
    | some p =>
      match endpointForced cfg p side with
      | none => false
      | some u =>
        if degM adjM u ≥ 3 then false
        else
          checkAllV cfg adjM forbM u (chMask children 0) exts cfg.L &&
          checkChildrenS cfg numE u adjM forbM children
def checkChildrenS (cfg : PTreeCfg) (numE u adjM forbM : Nat) : PChildren → Bool
  | .nil => true
  | .cons v t rest =>
    v < cfg.L && v != u && !(testEdge adjM u v) &&
    checkTreeS cfg (numE + 1) (addEdge adjM u v) forbM t &&
    checkChildrenS cfg numE u adjM (addEdge forbM u v) rest
end
def initForbRow (targetEnd u : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | v + 1, acc =>
    let acc' := if u + 2 ≤ v && v < targetEnd &&
                   ((u % 3 == 0 && v % 3 == 2) || (u % 3 == 1 && v % 3 == 0))
                then addEdge acc u v else acc
    initForbRow targetEnd u v acc'
def initForbAll (targetEnd : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | u + 1, acc => initForbAll targetEnd u (initForbRow targetEnd u targetEnd acc)
def initForb0210 (L targetEnd : Nat) (addCyc : Bool) : Nat :=
  let m := initForbAll targetEnd targetEnd 0
  if addCyc then addEdge m 0 (L - 1) else m
def addSymForb (L : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc' := if 2 ≤ j then addEdge acc (L - 1 - j) (L - 1) else acc
    addSymForb L j acc'
def chKeys : PChildren → List Nat
  | .nil => []
  | .cons v _ rest => v :: chKeys rest
private lemma testBit_rowMask (adjM u v : Nat) (hv : v < 20) :
    (rowMask adjM u).testBit v = testEdge adjM u v := by
  unfold rowMask testEdge
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0xFFFFF : Nat).testBit v = true := by
    revert v; decide
  rw [hmask, Bool.and_true]
  have h1 : (((adjM >>> (u * 20 + v)) &&& 1) == 1) = adjM.testBit (u * 20 + v) := by
    rw [Nat.testBit, Nat.and_one_is_mod]
    cases h : (adjM >>> (u * 20 + v)) % 2 with
    | zero => simp [h]
    | succ k =>
      have hk : (adjM >>> (u * 20 + v)) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hk0 : k = 0 := by omega
      subst hk0; simp [h]
  exact h1.symm
lemma testEdge_addEdge (M u v a b : Nat) (hu : u < 20) (hv : v < 20)
    (ha : a < 20) (hb : b < 20) :
    testEdge (addEdge M u v) a b =
      (testEdge M a b || (a == u && b == v) || (a == v && b == u)) := by
  have htb : ∀ x, (((x &&& 1) == 1)) = x.testBit 0 := by
    intro x
    rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]
    cases h : x % 2 with
    | zero => simp [h]
    | succ k =>
      have : x % 2 < 2 := Nat.mod_lt _ (by omega)
      have : k = 0 := by omega
      subst this; simp [h]
  have hte : ∀ X x y, testEdge X x y = X.testBit (x * 20 + y) := by
    intro X x y; unfold testEdge; rw [htb, Nat.testBit_shiftRight]; simp
  rw [hte, hte]
  unfold addEdge
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have h1 : ∀ x y p q, x < 20 → y < 20 → p < 20 → q < 20 →
      (x * 20 + y = p * 20 + q ↔ x = p ∧ y = q) := by
    intro x y p q hx hy hp hq
    constructor <;> intro h <;> omega
  by_cases h1eq : a = u ∧ b = v
  · rcases h1eq with ⟨rfl, rfl⟩
    simp
  · by_cases h2eq : a = v ∧ b = u
    · rcases h2eq with ⟨rfl, rfl⟩
      simp
    · have hne1 : a * 20 + b ≠ u * 20 + v := by intro h; exact h1eq ((h1 a b u v ha hb hu hv).mp h)
      have hne2 : a * 20 + b ≠ v * 20 + u := by intro h; exact h2eq ((h1 a b v u ha hb hv hu).mp h)
      have hb1 : (u * 20 + v ≤ a * 20 + b && (1 : Nat).testBit (a * 20 + b - (u * 20 + v))) = false := by
        cases hle : decide (u * 20 + v ≤ a * 20 + b)
        · simp
        · simp only [Bool.true_and]
          have hpos : a * 20 + b - (u * 20 + v) ≠ 0 := by
            have := of_decide_eq_true hle; omega
          cases ht : (1 : Nat).testBit (a * 20 + b - (u * 20 + v))
          · rfl
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht; omega
      have hb2 : (v * 20 + u ≤ a * 20 + b && (1 : Nat).testBit (a * 20 + b - (v * 20 + u))) = false := by
        cases hle : decide (v * 20 + u ≤ a * 20 + b)
        · simp
        · simp only [Bool.true_and]
          have hpos : a * 20 + b - (v * 20 + u) ≠ 0 := by
            have := of_decide_eq_true hle; omega
          cases ht : (1 : Nat).testBit (a * 20 + b - (v * 20 + u))
          · rfl
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht; omega
      have ha1 : (a == u && b == v) = false := by
        cases h : (a == u && b == v)
        · rfl
        · exfalso; simp at h; exact h1eq h
      have ha2 : (a == v && b == u) = false := by
        cases h : (a == v && b == u)
        · rfl
        · exfalso; simp at h; exact h2eq h
      simp [hb1, hb2, ha1, ha2]
private lemma pop4_eq_card (n : Nat) (hn : n < 16) :
    pop4 n = ((Finset.range 4).filter (fun i => n.testBit i)).card := by
  revert n hn; decide
private lemma pop20_eq_card (m : Nat) :
    pop20 m = ((Finset.range 20).filter (fun i => m.testBit i)).card := by
  have hblock : ∀ k, pop4 ((m >>> (4 * k)) &&& 15) =
      ((Finset.Ico (4 * k) (4 * k + 4)).filter (fun i => m.testBit i)).card := by
    intro k
    have hlt : ((m >>> (4 * k)) &&& 15) < 16 := by
      have := Nat.and_le_right (n := m >>> (4 * k)) (m := 15); omega
    rw [pop4_eq_card _ hlt]
    refine Finset.card_bij (fun i _ => 4 * k + i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have htb := hi.2
      rw [Nat.testBit_and, Nat.testBit_shiftRight] at htb
      exact (Bool.and_eq_true _ _ |>.mp htb).1
    · intro i1 _ i2 _ h; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
      refine ⟨j - 4 * k, ⟨by omega, ?_⟩, by omega⟩
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have h15 : (15 : Nat).testBit (j - 4 * k) = true := by
        have : j - 4 * k < 4 := by omega
        revert this; generalize j - 4 * k = t; intro ht; revert t ht; decide
      have heq : 4 * k + (j - 4 * k) = j := by omega
      rw [heq, hj.2, h15]; rfl
  have hsplit : Finset.range 20 =
      Finset.Ico 0 4 ∪ (Finset.Ico 4 8 ∪ (Finset.Ico 8 12 ∪ (Finset.Ico 12 16 ∪ Finset.Ico 16 20))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : ∀ a b c d : Nat, b ≤ c → Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
    intro a b c d hbc
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit]
  repeat rw [Finset.filter_union]
  have hd1 : Disjoint ((Finset.Ico 12 16).filter (fun i => m.testBit i))
      ((Finset.Ico 16 20).filter (fun i => m.testBit i)) :=
    Finset.disjoint_filter_filter (hdisj 12 16 16 20 (by omega))
  have hd2 : Disjoint ((Finset.Ico 8 12).filter (fun i => m.testBit i))
      (((Finset.Ico 12 16).filter (fun i => m.testBit i)) ∪ ((Finset.Ico 16 20).filter (fun i => m.testBit i))) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter_filter (hdisj 8 12 12 16 (by omega)),
           Finset.disjoint_filter_filter (hdisj 8 12 16 20 (by omega))⟩
  have hd3 : Disjoint ((Finset.Ico 4 8).filter (fun i => m.testBit i))
      (((Finset.Ico 8 12).filter (fun i => m.testBit i)) ∪
       (((Finset.Ico 12 16).filter (fun i => m.testBit i)) ∪ ((Finset.Ico 16 20).filter (fun i => m.testBit i)))) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter_filter (hdisj 4 8 8 12 (by omega)),
           Finset.disjoint_filter_filter (hdisj 4 8 12 16 (by omega)),
           Finset.disjoint_filter_filter (hdisj 4 8 16 20 (by omega))⟩
  have hd4 : Disjoint ((Finset.Ico 0 4).filter (fun i => m.testBit i))
      (((Finset.Ico 4 8).filter (fun i => m.testBit i)) ∪
       (((Finset.Ico 8 12).filter (fun i => m.testBit i)) ∪
        (((Finset.Ico 12 16).filter (fun i => m.testBit i)) ∪ ((Finset.Ico 16 20).filter (fun i => m.testBit i))))) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter_filter (hdisj 0 4 4 8 (by omega)),
           Finset.disjoint_filter_filter (hdisj 0 4 8 12 (by omega)),
           Finset.disjoint_filter_filter (hdisj 0 4 12 16 (by omega)),
           Finset.disjoint_filter_filter (hdisj 0 4 16 20 (by omega))⟩
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have h0 := hblock 0; have h1 := hblock 1; have h2 := hblock 2; have h3 := hblock 3; have h4 := hblock 4
  simp only [Nat.mul_zero, Nat.zero_add, Nat.shiftRight_zero] at h0
  change pop4 ((m >>> 4) &&& 15) = ((Finset.Ico 4 8).filter (fun i => m.testBit i)).card at h1
  change pop4 ((m >>> 8) &&& 15) = ((Finset.Ico 8 12).filter (fun i => m.testBit i)).card at h2
  change pop4 ((m >>> 12) &&& 15) = ((Finset.Ico 12 16).filter (fun i => m.testBit i)).card at h3
  change pop4 ((m >>> 16) &&& 15) = ((Finset.Ico 16 20).filter (fun i => m.testBit i)).card at h4
  unfold pop20
  omega
private lemma exists_two_bits_of_and_sub_ne_zero :
    ∀ m : Nat, m ≠ 0 → (m &&& (m - 1)) ≠ 0 →
      ∃ w1 w2 : Nat, w1 ≠ w2 ∧ m.testBit w1 = true ∧ m.testBit w2 = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hand
    by_cases hodd : m % 2 = 1
    · have hm1 : m - 1 = 2 * (m / 2) := by omega
      have hdiv_pos : m / 2 ≠ 0 := by
        intro hz
        have : m = 1 := by omega
        subst this; simp at hand
      have hex : ∀ k : Nat, k ≠ 0 → ∃ j, k.testBit j = true := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro hk
          by_cases hk1 : k % 2 = 1
          · exact ⟨0, by rw [Nat.testBit_zero]; simp [hk1]⟩
          · obtain ⟨j, hj⟩ := ihk (k / 2) (by omega) (by omega)
            refine ⟨j + 1, ?_⟩
            rw [Nat.testBit_succ]; exact hj
      obtain ⟨j, hj⟩ := hex (m / 2) hdiv_pos
      refine ⟨0, j + 1, by omega, ?_, ?_⟩
      · rw [Nat.testBit_zero]; simp [hodd]
      · rw [Nat.testBit_succ]; exact hj
    ·
      have hk_pos : m / 2 ≠ 0 := by omega
      have hland_div : (m &&& (m - 1)) / 2 = (m / 2) &&& (m / 2 - 1) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and]
        have hm_sub : (m - 1).testBit (i + 1) = (m / 2 - 1).testBit i := by
          have : (m - 1) / 2 = m / 2 - 1 := by omega
          rw [← this, Nat.testBit_div_two]
        rw [hm_sub, ← Nat.testBit_div_two]
      have hland_mod : (m &&& (m - 1)) % 2 = 0 := by
        have htb0 : (m &&& (m - 1)).testBit 0 = false := by
          rw [Nat.testBit_and, Nat.testBit_zero]
          have : m % 2 = 0 := by omega
          simp [this]
        rw [Nat.testBit_zero] at htb0
        cases h : (m &&& (m - 1)) % 2 with
        | zero => rfl
        | succ k =>
          have : (m &&& (m - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : k = 0 := by omega
          subst this; simp [h] at htb0
      have hk_hand : ((m / 2) &&& (m / 2 - 1)) ≠ 0 := by
        rw [← hland_div]; omega
      obtain ⟨a, b, hab, ha, hb⟩ := ih (m / 2) (by omega) hk_pos hk_hand
      refine ⟨a + 1, b + 1, by omega, ?_, ?_⟩
      · rw [Nat.testBit_succ]; exact ha
      · rw [Nat.testBit_succ]; exact hb
private lemma testBit_ctz20_of_single (m : Nat) (hlt : m < 2 ^ 20) (hm : m ≠ 0)
    (hsingle : (m &&& (m - 1)) = 0) : ctz20 m < 20 ∧ m.testBit (ctz20 m) = true := by
  have hpow : ∀ n : Nat, n ≠ 0 → (n &&& (n - 1)) = 0 → ∃ k, n = 1 <<< k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro hn hs
      by_cases hodd : n % 2 = 1
      · have hdiv0 : n / 2 = 0 := by
          have : (n &&& (n - 1)) = 2 * (n / 2) := by
            apply Nat.eq_of_testBit_eq
            intro i
            cases i with
            | zero =>
              rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
              have h1 : (n - 1) % 2 = 0 := by omega
              simp [hodd, h1]
            | succ j =>
              rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
              have h1 : (n - 1) / 2 = n / 2 := by omega
              have h2 : 2 * (n / 2) / 2 = n / 2 := by omega
              rw [h1, h2]; simp
          omega
        exact ⟨0, by omega⟩
      · have hk_pos : n / 2 ≠ 0 := by omega
        have hland_div : (n &&& (n - 1)) / 2 = (n / 2) &&& (n / 2 - 1) := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and]
          have hsub : (n - 1).testBit (i + 1) = (n / 2 - 1).testBit i := by
            have : (n - 1) / 2 = n / 2 - 1 := by omega
            rw [← this, Nat.testBit_div_two]
          rw [hsub, ← Nat.testBit_div_two]
        have hs' : (n / 2) &&& (n / 2 - 1) = 0 := by rw [← hland_div, hs]
        obtain ⟨k, hk⟩ := ihn (n / 2) (by omega) hk_pos hs'
        refine ⟨k + 1, ?_⟩
        rw [Nat.shiftLeft_succ, ← hk]; omega
  obtain ⟨k, rfl⟩ := hpow m hm hsingle
  have hk20 : k < 20 := by
    by_contra hge
    have : 2 ^ 20 ≤ 1 <<< k := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hctz : ∀ j < 20, ctz20 (1 <<< j) = j := by decide
  rw [hctz k hk20]
  exact ⟨hk20, by simp [Nat.testBit_shiftLeft]⟩
private lemma testBit_false_of_lt {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
private lemma exists_bit_of_ne_zero_lt20 (m : Nat) (hlt : m < 2 ^ 20) (hm : m ≠ 0) :
    ∃ x < 20, m.testBit x = true := by
  by_contra hall
  push Not at hall
  apply hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 20
  · exact Bool.eq_false_iff.mpr (hall i hi)
  · exact testBit_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
private lemma mkRangeAux_eq (n : Nat) (acc : List Nat) :
    mkRangeAux n acc = List.range n ++ acc := by
  induction n generalizing acc with
  | zero => simp [mkRangeAux]
  | succ k ih =>
    simp only [mkRangeAux, ih, List.range_succ, List.append_assoc, List.singleton_append]
private lemma revAppend_eq (xs acc : List Nat) : revAppend xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revAppend]
  | cons x xs ih => simp [revAppend, ih, List.append_assoc]
private lemma splitAtAux_eq (n : Nat) (xs acc : List Nat) :
    splitAtAux n xs acc = ((xs.take n).reverse ++ acc, xs.drop n) := by
  induction n generalizing xs acc with
  | zero => simp [splitAtAux]
  | succ k ih =>
    cases xs with
    | nil => simp [splitAtAux]
    | cons x xs => simp [splitAtAux, ih, List.append_assoc]
private lemma posaLeftList_eq (p : List Nat) (a : Nat) :
    posaLeftList p a = (p.take a).reverse ++ p.drop a := by
  simp [posaLeftList, splitAtAux_eq]
private lemma posaRightList_eq (p : List Nat) (b : Nat) :
    posaRightList p b = p.take (b + 1) ++ (p.drop (b + 1)).reverse := by
  simp [posaRightList, splitAtAux_eq, revAppend_eq]
private lemma getNth_eq {p : List Nat} {i : Nat} (hi : i < p.length) :
    getNth p i = p[i] := by
  induction p generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (by simpa using hi)
private lemma memNat_iff (xs : List Nat) (y : Nat) :
    memNat xs y = true ↔ y ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons x xs ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    tauto
private lemma listLen_eq (xs : List Nat) : listLen xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listLen, ih]
private lemma allLt_iff (L : Nat) (xs : List Nat) :
    allLt L xs = true ↔ ∀ x ∈ xs, x < L := by
  induction xs with
  | nil => simp [allLt]
  | cons x xs ih =>
    simp only [allLt, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons, forall_eq_or_imp]
private lemma findPos_sound (xs : List Nat) (y base idx : Nat)
    (h : findPos xs y base = some idx) :
    base ≤ idx ∧ ∃ (hlt : idx - base < xs.length), xs[idx - base]'hlt = y := by
  induction xs generalizing base with
  | nil => simp [findPos] at h
  | cons x xs ih =>
    unfold findPos at h
    by_cases hxy : x = y
    · simp only [hxy, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨le_rfl, by simp, by simp [hxy]⟩
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih (base + 1) h
      have hlen : idx - base < (x :: xs).length := by simp only [List.length_cons]; omega
      refine ⟨by omega, hlen, ?_⟩
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
      exact h3
private lemma domMask_testBit (adjM : Nat) (D : List Nat) (acc i : Nat) (hi : i < 20) :
    (domMask adjM D acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ d ∈ D, d = i ∨ testEdge adjM d i = true := by
  induction D generalizing acc with
  | nil => simp [domMask]
  | cons d ds ih =>
    simp only [domMask, ih, Nat.testBit_or, Bool.or_eq_true, testBit_rowMask adjM d i hi,
      List.mem_cons, exists_eq_or_imp]
    have hbit : (1 <<< d).testBit i = true ↔ d = i := by
      rw [Nat.testBit_shiftLeft]
      by_cases hdi : d = i
      · subst hdi; simp
      · constructor
        · intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
          omega
        · intro h; exact absurd h hdi
    rw [hbit]
    simp only [or_assoc]
section Soundness
variable {V : Type*} [Fintype V] [DecidableEq V]
structure ValidState (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p : List V)
    (L C numE adjM forbM : Nat) : Prop where
  hL2 : 2 ≤ L
  hL19 : L ≤ 19
  hpL : p.length = L
  hham : IsHamPathOn G A p
  hC : ∑ k : Fin L, chordDeg G p k.1 ≤ 2 * C
  hsym : ∀ u v, u < 20 → v < 20 → testEdge adjM u v = testEdge adjM v u
  hirr : ∀ u, u < 20 → testEdge adjM u u = false
  hsupp : ∀ u v, u < 20 → v < 20 → testEdge adjM u v = true → u < L ∧ v < L
  hadj : ∀ u v, (hu : u < L) → (hv : v < L) → testEdge adjM u v = true →
    G.Adj (p[u]'(by omega)) (p[v]'(by omega))
  hforb : ∀ u v, (hu : u < L) → (hv : v < L) → testEdge forbM u v = true →
    ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega))
  hsum : ∑ k : Fin L, degM adjM k.1 = 2 * (L - 1) + 2 * numE
private lemma degM_le_intDeg {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    {u : Nat} (hu : u < L) :
    degM adjM u ≤ intDeg G A (p[u]'(by have := st.hpL; omega)) := by
  unfold degM
  rw [pop20_eq_card]
  unfold intDeg
  have hpL := st.hpL; have hL19 := st.hL19
  refine Finset.card_le_card_of_injOn (fun v => if hv : v < L then p[v]'(by omega) else p[u]'(by omega)) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hv
    rw [testBit_rowMask adjM u v hv.1] at hv
    have hvL : v < L := (st.hsupp u v (by omega) hv.1 hv.2).2
    simp only [hvL, ↓reduceDIte, Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    refine ⟨st.hadj u v hu hvL hv.2, ?_⟩
    rw [← st.hham.2.2.2]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hv1 hv2
    rw [testBit_rowMask adjM u v1 hv1.1] at hv1
    rw [testBit_rowMask adjM u v2 hv2.1] at hv2
    have h1L : v1 < L := (st.hsupp u v1 (by omega) hv1.1 hv1.2).2
    have h2L : v2 < L := (st.hsupp u v2 (by omega) hv2.1 hv2.2).2
    simp only [h1L, h2L, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff st.hham.2.2.1).mp heq
private lemma degM_lt_intDeg_of_new_edge {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    {u v : Nat} (hu : u < L) (hv : v < L)
    (hnew : testEdge adjM u v = false) (hadj : G.Adj (p[u]'(by have := st.hpL; omega)) (p[v]'(by have := st.hpL; omega))) :
    degM adjM u < intDeg G A (p[u]'(by have := st.hpL; omega)) := by
  unfold degM
  rw [pop20_eq_card]
  unfold intDeg
  have hpL := st.hpL; have hL19 := st.hL19
  let S := ((Finset.range 20).filter (fun w => (rowMask adjM u).testBit w)).image
    (fun w => if hw : w < L then p[w]'(by omega) else p[u]'(by omega))
  have hcard : S.card = ((Finset.range 20).filter (fun w => (rowMask adjM u).testBit w)).card := by
    apply Finset.card_image_of_injOn
    intro w1 hw1 w2 hw2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hw1 hw2
    rw [testBit_rowMask adjM u w1 hw1.1] at hw1
    rw [testBit_rowMask adjM u w2 hw2.1] at hw2
    have h1L : w1 < L := (st.hsupp u w1 (by omega) hw1.1 hw1.2).2
    have h2L : w2 < L := (st.hsupp u w2 (by omega) hw2.1 hw2.2).2
    simp only [h1L, h2L, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff st.hham.2.2.1).mp heq
  rw [← hcard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    rw [testBit_rowMask adjM u w hw.1] at hw
    have hwL : w < L := (st.hsupp u w (by omega) hw.1 hw.2).2
    simp only [hwL, ↓reduceDIte, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨st.hadj u w hu hwL hw.2,
           by rw [← st.hham.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  · intro heq
    have hmem : p[v]'(by omega) ∈ G.neighborFinset (p[u]'(by omega)) ∩ A := by
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨hadj, by rw [← st.hham.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hpw⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    rw [testBit_rowMask adjM u w hw.1] at hw
    have hwL : w < L := (st.hsupp u w (by omega) hw.1 hw.2).2
    simp only [hwL, ↓reduceDIte] at hpw
    have hwv : w = v := (List.Nodup.getElem_inj_iff st.hham.2.2.1).mp hpw
    subst hwv
    rw [hnew] at hw; exact Bool.false_ne_true hw.2
private lemma exists_new_neighbor {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    {u : Nat} (hu : u < L) (hlt : degM adjM u < intDeg G A (p[u]'(by have := st.hpL; omega))) :
    ∃ (v : Nat) (_ : v < L), v ≠ u ∧ testEdge adjM u v = false ∧ G.Adj (p[u]'(by have := st.hpL; omega)) (p[v]'(by have := st.hpL; omega)) := by
  by_contra hnone
  push Not at hnone
  unfold degM at hlt
  rw [pop20_eq_card] at hlt
  unfold intDeg at hlt
  have hpL := st.hpL; have hL19 := st.hL19
  have hle : (G.neighborFinset (p[u]'(by omega)) ∩ A).card ≤
      ((Finset.range 20).filter (fun w => (rowMask adjM u).testBit w)).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => if hx : x ∈ p then p.idxOf x else 0) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      have hxp : x ∈ p := List.mem_toFinset.mp (st.hham.2.2.2.symm ▸ hx.2)
      have hidx : p.idxOf x < L := by rw [← hpL]; exact List.idxOf_lt_length_of_mem hxp
      have hget : p[p.idxOf x]'(by omega) = x := List.getElem_idxOf (by omega)
      simp only [hxp, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [testBit_rowMask adjM u (p.idxOf x) (by omega)]
      have hne : p.idxOf x ≠ u := by
        intro heq
        have hpu : p[u]'(by omega) = x := by simpa [heq] using hget
        exact G.ne_of_adj (hpu ▸ hx.1) rfl
      cases hte : testEdge adjM u (p.idxOf x)
      · exfalso
        exact hnone (p.idxOf x) hidx hne hte (hget.symm ▸ hx.1)
      · rfl
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx1 hx2
      have h1 : x1 ∈ p := List.mem_toFinset.mp (st.hham.2.2.2.symm ▸ hx1.2)
      have h2 : x2 ∈ p := List.mem_toFinset.mp (st.hham.2.2.2.symm ▸ hx2.2)
      simp only [h1, h2, ↓reduceDIte] at heq
      have h1l : p.idxOf x1 < p.length := List.idxOf_lt_length_of_mem h1
      have h2l : p.idxOf x2 < p.length := List.idxOf_lt_length_of_mem h2
      rw [← List.getElem_idxOf h1l, ← List.getElem_idxOf h2l]
      simp [heq]
  omega
private lemma degM_addEdge {adjM u v x : Nat} (hu : u < 20) (hv : v < 20) (hx : x < 20)
    (hne : u ≠ v) (hnew : testEdge adjM u v = false)
    (hsym : ∀ a b, a < 20 → b < 20 → testEdge adjM a b = testEdge adjM b a) :
    degM (addEdge adjM u v) x =
      degM adjM x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  unfold degM
  rw [pop20_eq_card, pop20_eq_card]
  have hnew_sym : testEdge adjM v u = false := by rw [hsym v u hv hu]; exact hnew
  by_cases hxu : x = u
  · subst hxu
    have hxv : x ≠ v := hne
    simp only [↓reduceIte, hxv, Nat.add_zero]
    have hset : (Finset.range 20).filter (fun i => (rowMask (addEdge adjM x v) x).testBit i) =
        insert v ((Finset.range 20).filter (fun i => (rowMask adjM x).testBit i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      by_cases hi : i < 20
      · rw [testBit_rowMask _ x i hi, testBit_rowMask _ x i hi, testEdge_addEdge adjM x v x i hu hv hx hi]
        have : (x == v) = false := beq_false_of_ne hxv
        simp [hi, this]; tauto
      · simp [hi]; omega
    rw [hset, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro _; rw [testBit_rowMask adjM x v hv, hnew]; exact Bool.false_ne_true
  · by_cases hxv : x = v
    · subst hxv
      simp only [hxu, ↓reduceIte, Nat.add_zero]
      have hset : (Finset.range 20).filter (fun i => (rowMask (addEdge adjM u x) x).testBit i) =
          insert u ((Finset.range 20).filter (fun i => (rowMask adjM x).testBit i)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        by_cases hi : i < 20
        · rw [testBit_rowMask _ x i hi, testBit_rowMask _ x i hi, testEdge_addEdge adjM u x x i hu hv hx hi]
          have : (x == u) = false := beq_false_of_ne hxu
          simp [hi, this]; tauto
        · simp [hi]; omega
      rw [hset, Finset.card_insert_of_notMem]
      simp only [Finset.mem_filter, Finset.mem_range, not_and]
      intro _; rw [testBit_rowMask adjM x u hu, hnew_sym]; exact Bool.false_ne_true
    · simp only [hxu, hxv, ↓reduceIte, Nat.add_zero]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases hi : i < 20
      · rw [testBit_rowMask _ x i hi, testBit_rowMask _ x i hi, testEdge_addEdge adjM u v x i hu hv hx hi]
        have h1 : (x == u) = false := beq_false_of_ne hxu
        have h2 : (x == v) = false := beq_false_of_ne hxv
        simp [h1, h2]
      · simp [hi]
private lemma validState_addEdge {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    {u v : Nat} (hu : u < L) (hv : v < L) (hne : u ≠ v)
    (hnew : testEdge adjM u v = false) (hadj : G.Adj (p[u]'(by have := st.hpL; omega)) (p[v]'(by have := st.hpL; omega))) :
    ValidState G A p L C (numE + 1) (addEdge adjM u v) forbM := by
  have hL19 := st.hL19
  have hu20 : u < 20 := by omega
  have hv20 : v < 20 := by omega
  refine ⟨st.hL2, st.hL19, st.hpL, st.hham, st.hC, ?_, ?_, ?_, ?_, st.hforb, ?_⟩
  · intro a b ha hb
    rw [testEdge_addEdge adjM u v a b hu20 hv20 ha hb,
        testEdge_addEdge adjM u v b a hu20 hv20 hb ha, st.hsym a b ha hb]
    cases (testEdge adjM b a) <;> cases (a == u) <;> cases (b == v) <;> cases (a == v) <;> cases (b == u) <;> rfl
  · intro a ha
    rw [testEdge_addEdge adjM u v a a hu20 hv20 ha ha, st.hirr a ha]
    by_cases h1 : a = u
    · subst h1; simp [beq_false_of_ne hne]
    · simp [beq_false_of_ne h1]
  · intro a b ha hb hte
    rw [testEdge_addEdge adjM u v a b hu20 hv20 ha hb] at hte
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
    rcases hte with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact st.hsupp a b ha hb h
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  · intro a b ha hb hte
    rw [testEdge_addEdge adjM u v a b hu20 hv20 (by omega) (by omega)] at hte
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
    rcases hte with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact st.hadj a b ha hb h
    · exact hadj
    · exact hadj.symm
  · have hsum_add : ∑ k : Fin L, degM (addEdge adjM u v) k.1 =
        (∑ k : Fin L, degM adjM k.1) + (∑ k : Fin L, (if k.1 = u then 1 else 0)) +
        (∑ k : Fin L, (if k.1 = v then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact degM_addEdge hu20 hv20 (by omega) hne hnew st.hsym
    have hsu : (∑ k : Fin L, (if k.1 = u then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single ⟨u, hu⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ u from fun h => hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsv : (∑ k : Fin L, (if k.1 = v then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ v from fun h => hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_add, hsu, hsv, st.hsum]; omega
private lemma validState_addForb {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    {u v : Nat} (hu : u < L) (hv : v < L)
    (hnadj : ¬ G.Adj (p[u]'(by have := st.hpL; omega)) (p[v]'(by have := st.hpL; omega))) :
    ValidState G A p L C numE adjM (addEdge forbM u v) := by
  have hL19 := st.hL19
  refine ⟨st.hL2, st.hL19, st.hpL, st.hham, st.hC, st.hsym, st.hirr, st.hsupp, st.hadj, ?_, st.hsum⟩
  intro a b ha hb hte
  rw [testEdge_addEdge forbM u v a b (by omega) (by omega) (by omega) (by omega)] at hte
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
  rcases hte with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact st.hforb a b ha hb h
  · exact hnadj
  · exact fun h => hnadj h.symm
private lemma hasDiamondM_sound {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    (hdf : DiamondFree G) {u v : Nat} (hu : u < L) (hv : v < L)
    (hd : hasDiamondM adjM u v = true) :
    ¬ G.Adj (p[u]'(by have := st.hpL; omega)) (p[v]'(by have := st.hpL; omega)) := by
  intro huv
  have hpL := st.hpL
  have hL19 := st.hL19
  unfold hasDiamondM at hd
  dsimp only at hd
  set ru := rowMask adjM u
  set rv := rowMask adjM v
  set com := ru &&& rv
  have hcom_lt : com < 2 ^ 20 := by
    have hru : ru ≤ 0xFFFFF := Nat.and_le_right
    have hle : com ≤ ru := Nat.and_le_left
    omega
  have hcom_adj : ∀ w, w < 20 → com.testBit w = true →
      ∃ hw : w < L, G.Adj (p[u]'(by omega)) (p[w]'(by omega)) ∧ G.Adj (p[v]'(by omega)) (p[w]'(by omega)) := by
    intro w hw htb
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_rowMask adjM u w hw, testBit_rowMask adjM v w hw] at htb
    have hwL : w < L := (st.hsupp u w (by omega) hw htb.1).2
    exact ⟨hwL, st.hadj u w hu hwL htb.1, st.hadj v w hv hwL htb.2⟩
  by_cases h0 : com = 0
  · simp [h0] at hd
  · have h0b : (com == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hd
    by_cases h2 : (com &&& (com - 1)) ≠ 0
    · obtain ⟨w1, w2, hne, hb1, hb2⟩ := exists_two_bits_of_and_sub_ne_zero com h0 h2
      have hw1_20 : w1 < 20 := by
        by_contra hge
        have hle20 : 20 ≤ w1 := by omega
        have := testBit_false_of_lt (lt_of_lt_of_le hcom_lt (Nat.pow_le_pow_right (by omega) hle20))
        rw [this] at hb1; exact Bool.false_ne_true hb1
      have hw2_20 : w2 < 20 := by
        by_contra hge
        have hle20 : 20 ≤ w2 := by omega
        have := testBit_false_of_lt (lt_of_lt_of_le hcom_lt (Nat.pow_le_pow_right (by omega) hle20))
        rw [this] at hb2; exact Bool.false_ne_true hb2
      obtain ⟨hw1L, hu1, hv1⟩ := hcom_adj w1 hw1_20 hb1
      obtain ⟨hw2L, hu2, hv2⟩ := hcom_adj w2 hw2_20 hb2
      have hpw_ne : p[w1]'(by omega) ≠ p[w2]'(by omega) := fun h =>
        hne ((List.Nodup.getElem_inj_iff st.hham.2.2.1).mp h)
      exact not_diamond hdf huv hpw_ne hu1 hv1 hu2 hv2
    · push Not at h2
      simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd
      obtain ⟨hw20, hwb⟩ := testBit_ctz20_of_single com hcom_lt h0 h2
      set w := ctz20 com
      obtain ⟨hwL, huw, hvw⟩ := hcom_adj w hw20 hwb
      set rw_ := rowMask adjM w
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hd
      rcases hd with hleft | hright
      · have hlt20 : ((ru &&& rw_) &&& (0xFFFFF ^^^ (1 <<< v))) < 2 ^ 20 := by
          have h1 : ru ≤ 0xFFFFF := Nat.and_le_right
          have h2 : ru &&& rw_ ≤ ru := Nat.and_le_left
          have h3 : (ru &&& rw_) &&& (0xFFFFF ^^^ (1 <<< v)) ≤ ru &&& rw_ := Nat.and_le_left
          omega
        obtain ⟨x, hx20, hxb⟩ := exists_bit_of_ne_zero_lt20 _ hlt20 hleft
        rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
            testBit_rowMask adjM u x hx20, testBit_rowMask adjM w x hx20] at hxb
        have hxL : x < L := (st.hsupp u x (by omega) hx20 hxb.1.1).2
        have hxv : x ≠ v := by
          intro heq; subst heq
          have hfalse : (0xFFFFF ^^^ (1 <<< x)).testBit x = false := by
            rw [Nat.testBit_xor]
            have hall1 : ∀ y < 20, (0xFFFFF : Nat).testBit y = true := by decide
            have h1 : (0xFFFFF : Nat).testBit x = true := hall1 x hx20
            have h2 : (1 <<< x).testBit x = true := by simp [Nat.testBit_shiftLeft]
            rw [h1, h2]; rfl
          rw [hfalse] at hxb; exact Bool.false_ne_true hxb.2
        have hp_ne : p[v]'(by omega) ≠ p[x]'(by omega) := fun h =>
          hxv ((List.Nodup.getElem_inj_iff st.hham.2.2.1).mp h).symm
        exact not_diamond hdf huw hp_ne huv hvw.symm (st.hadj u x hu hxL hxb.1.1) (st.hadj w x hwL hxL hxb.1.2)
      · have hlt20 : ((rv &&& rw_) &&& (0xFFFFF ^^^ (1 <<< u))) < 2 ^ 20 := by
          have h1 : rv ≤ 0xFFFFF := Nat.and_le_right
          have h2 : rv &&& rw_ ≤ rv := Nat.and_le_left
          have h3 : (rv &&& rw_) &&& (0xFFFFF ^^^ (1 <<< u)) ≤ rv &&& rw_ := Nat.and_le_left
          omega
        obtain ⟨x, hx20, hxb⟩ := exists_bit_of_ne_zero_lt20 _ hlt20 hright
        rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
            testBit_rowMask adjM v x hx20, testBit_rowMask adjM w x hx20] at hxb
        have hxL : x < L := (st.hsupp v x (by omega) hx20 hxb.1.1).2
        have hxu : x ≠ u := by
          intro heq; subst heq
          have hfalse : (0xFFFFF ^^^ (1 <<< x)).testBit x = false := by
            rw [Nat.testBit_xor]
            have hall1 : ∀ y < 20, (0xFFFFF : Nat).testBit y = true := by decide
            have h1 : (0xFFFFF : Nat).testBit x = true := hall1 x hx20
            have h2 : (1 <<< x).testBit x = true := by simp [Nat.testBit_shiftLeft]
            rw [h1, h2]; rfl
          rw [hfalse] at hxb; exact Bool.false_ne_true hxb.2
        have hp_ne : p[u]'(by omega) ≠ p[x]'(by omega) := fun h =>
          hxu ((List.Nodup.getElem_inj_iff st.hham.2.2.1).mp h).symm
        exact not_diamond hdf hvw hp_ne huv.symm huw.symm (st.hadj v x hv hxL hxb.1.1) (st.hadj w x hwL hxL hxb.1.2)
private lemma applyRec_sound {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {p : List V}
    {L C numE adjM forbM : Nat} (st : ValidState G A p L C numE adjM forbM)
    {mode : Nat} {rec q : List Nat} (h : applyRec L mode adjM rec = some q) :
    q.length = L ∧ (∀ i ∈ q, i < L) ∧ q.Nodup ∧
    IsHamPathOn G A (q.map (fun i => if hi : i < L then p[i]'(by have := st.hpL; omega) else p[0]'(by have := st.hpL; have := st.hL2; omega))) ∧
    (mode = 1 → getNth q (L - 1) = L - 1) := by
  have hpL := st.hpL
  have hL2 := st.hL2
  let f : Nat → V := fun i => if hi : i < L then p[i]'(by omega) else p[0]'(by omega)
  suffices hgen : ∀ (steps cur res : List Nat),
      cur.length = L → (∀ i ∈ cur, i < L) → cur.Nodup →
      IsHamPathOn G A (cur.map f) →
      (mode = 1 → getNth cur (L - 1) = L - 1) →
      applyRecAux L mode adjM steps cur = some res →
      res.length = L ∧ (∀ i ∈ res, i < L) ∧ res.Nodup ∧
      IsHamPathOn G A (res.map f) ∧
      (mode = 1 → getNth res (L - 1) = L - 1) by
    have hinit_len : (mkRangeAux L []).length = L := by rw [mkRangeAux_eq, List.append_nil, List.length_range]
    have hinit_lt : ∀ i ∈ mkRangeAux L [], i < L := by
      intro i hi; rw [mkRangeAux_eq, List.append_nil, List.mem_range] at hi; exact hi
    have hinit_nd : (mkRangeAux L []).Nodup := by
      rw [mkRangeAux_eq, List.append_nil]; exact List.nodup_range
    have hinit_map : (mkRangeAux L []).map f = p := by
      rw [mkRangeAux_eq, List.append_nil]
      apply List.ext_getElem (by simp [hpL])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, f]
      have hiL : i < L := by omega
      simp [hiL]
    have hinit_last : mode = 1 → getNth (mkRangeAux L []) (L - 1) = L - 1 := by
      intro _; rw [getNth_eq (by rw [hinit_len]; omega)]; simp [mkRangeAux_eq]
    exact hgen rec (mkRangeAux L []) q hinit_len hinit_lt hinit_nd (hinit_map ▸ st.hham) hinit_last h
  intro steps
  induction steps with
  | nil =>
    intro cur res hlen hlt hnd hham hlast hres
    simp only [applyRecAux, Option.some.injEq] at hres
    subst hres; exact ⟨hlen, hlt, hnd, hham, hlast⟩
  | cons step rest ih =>
    intro cur res hlen hlt hnd hham hlast hres
    unfold applyRecAux at hres
    by_cases hlt20 : step < 20
    · simp only [hlt20, ↓reduceIte] at hres
      set a := step
      cases hokA : (if mode == 1 then (2 ≤ a && a < L) else (2 ≤ a && a + 1 < L))
      · exfalso; by_cases hm1 : mode = 1 <;> simp [hm1] at hokA hres <;> omega
      · simp only [hokA, ↓reduceIte] at hres
        have ha2 : 2 ≤ a := by
          by_cases hm1 : mode = 1
          · simp [hm1] at hokA; exact hokA.1
          · simp [beq_false_of_ne hm1] at hokA; exact hokA.1
        have haL : a < L := by
          by_cases hm1 : mode = 1
          · simp [hm1] at hokA; exact hokA.2
          · simp [beq_false_of_ne hm1] at hokA; omega
        set u := getNth cur 0
        set w := getNth cur a
        cases hte : testEdge adjM u w
        · simp [hte] at hres
        · simp only [hte, ↓reduceIte] at hres
          have hu_eq : u = cur[0]'(by omega) := getNth_eq (by omega)
          have hw_eq : w = cur[a]'(by omega) := getNth_eq (by omega)
          have huL : u < L := hu_eq ▸ hlt _ (List.getElem_mem _)
          have hwL : w < L := hw_eq ▸ hlt _ (List.getElem_mem _)
          have hadj_uw : G.Adj ((cur.map f)[0]'(by simp [hlen]; omega))
              ((cur.map f)[a]'(by simp [hlen]; omega)) := by
            simp only [List.getElem_map, f]
            rw [← hu_eq, ← hw_eq]
            simp only [huL, hwL, ↓reduceDIte]
            exact st.hadj u w huL hwL hte
          have hpl_map : (posaLeftList cur a).map f = posaLeft (cur.map f) a := by
            rw [posaLeftList_eq, posaLeft, List.map_append, List.map_reverse, List.map_take, List.map_drop]
          have hpl_ham : IsHamPathOn G A ((posaLeftList cur a).map f) := by
            rw [hpl_map]
            exact hham.posaLeft (by omega) (by simp [hlen]; omega) hadj_uw
          have hpl_len : (posaLeftList cur a).length = L := by
            rw [posaLeftList_eq, List.length_append, List.length_reverse, List.length_take, List.length_drop, hlen]
            omega
          have hpl_lt : ∀ i ∈ posaLeftList cur a, i < L := by
            intro i hi
            rw [posaLeftList_eq, List.mem_append, List.mem_reverse] at hi
            rcases hi with h1 | h2
            · exact hlt i (List.mem_of_mem_take h1)
            · exact hlt i (List.mem_of_mem_drop h2)
          have hpl_nd : (posaLeftList cur a).Nodup := by
            exact List.Nodup.of_map f hpl_ham.2.2.1
          have hpl_last : mode = 1 → getNth (posaLeftList cur a) (L - 1) = L - 1 := by
            intro hm1
            rw [getNth_eq (by rw [hpl_len]; omega)]
            simp only [posaLeftList_eq]
            have htk : ((cur.take a).reverse).length = a := by
              rw [List.length_reverse, List.length_take, hlen]; omega
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            have hidx : a + (L - 1 - ((cur.take a).reverse).length) = L - 1 := by omega
            simp only [hidx]
            rw [← getNth_eq (by omega : L - 1 < cur.length)]
            exact hlast hm1
          exact ih (posaLeftList cur a) res hpl_len hpl_lt hpl_nd hpl_ham hpl_last hres
    · simp only [hlt20, ↓reduceIte] at hres
      by_cases hm1 : mode = 1
      · simp [hm1] at hres
      · have hm1b : (mode == 1) = false := beq_false_of_ne hm1
        simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hres
        set b := step - 20
        by_cases hokB : (1 ≤ b && b + 2 ≤ L) = true
        · simp only [hokB, ↓reduceIte] at hres
          have hb1 : 1 ≤ b := by simp at hokB; exact hokB.1
          have hbL : b + 2 ≤ L := by simp at hokB; exact hokB.2
          set v := getNth cur (L - 1)
          set w := getNth cur b
          cases hte : testEdge adjM v w
          · simp [hte] at hres
          · simp only [hte, ↓reduceIte] at hres
            have hv_eq : v = cur[L - 1]'(by omega) := getNth_eq (by omega)
            have hw_eq : w = cur[b]'(by omega) := getNth_eq (by omega)
            have hvL : v < L := hv_eq ▸ hlt _ (List.getElem_mem _)
            have hwL : w < L := hw_eq ▸ hlt _ (List.getElem_mem _)
            have hadj_vw : G.Adj ((cur.map f)[b]'(by simp [hlen]; omega))
                ((cur.map f)[(cur.map f).length - 1]'(by simp [hlen]; omega)) := by
              simp only [List.length_map, hlen, List.getElem_map, f]
              rw [← hv_eq, ← hw_eq]
              simp only [hvL, hwL, ↓reduceDIte]
              exact (st.hadj v w hvL hwL hte).symm
            have hpr_map : (posaRightList cur b).map f = posaRight (cur.map f) b := by
              rw [posaRightList_eq, posaRight, List.map_append, List.map_reverse, List.map_take, List.map_drop]
            have hpr_ham : IsHamPathOn G A ((posaRightList cur b).map f) := by
              rw [hpr_map]
              exact hham.posaRight (by simp [hlen]; omega) hadj_vw
            have hpr_len : (posaRightList cur b).length = L := by
              rw [posaRightList_eq, List.length_append, List.length_reverse, List.length_take, List.length_drop, hlen]
              omega
            have hpr_lt : ∀ i ∈ posaRightList cur b, i < L := by
              intro i hi
              rw [posaRightList_eq, List.mem_append, List.mem_reverse] at hi
              rcases hi with h1 | h2
              · exact hlt i (List.mem_of_mem_take h1)
              · exact hlt i (List.mem_of_mem_drop h2)
            have hpr_nd : (posaRightList cur b).Nodup := List.Nodup.of_map f hpr_ham.2.2.1
            exact ih (posaRightList cur b) res hpr_len hpr_lt hpr_nd hpr_ham (fun h => absurd h hm1) hres
        · simp [hokB] at hres
def PTreeGoal (G : SimpleGraph V) (A : Finset V) (p : List V) (cfg : PTreeCfg) : Prop :=
  if cfg.hasDom then
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ cfg.kDom ∧
      (∀ (hy : cfg.reqY < cfg.L) (hp : cfg.reqY < p.length), p[cfg.reqY]'hp ∈ D) ∧
      DomOn G D ((p.take cfg.targetEnd).toFinset)
  else False
structure ModeHyp (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p : List V)
    (cfg : PTreeCfg) : Prop where
  hreg : G.IsRegularOfDegree 3
  hconn : IsKConnected G 3
  hdf : DiamondFree G
  hproper : A.card < Fintype.card V
  htarg : cfg.targetEnd ≤ cfg.L
  hm_valid : cfg.mode = 0 ∨ cfg.mode = 1 ∨ cfg.mode = 2
  hmode0 : cfg.mode = 0 → NoOutEnd G A ∧ cfg.targetEnd = cfg.L
  hmode1 : cfg.mode = 1 →
    cfg.targetEnd = cfg.L - 1 ∧
    (∀ hp : cfg.L - 1 < p.length, intDeg G A (p[cfg.L - 1]'hp) ≤ 2) ∧
    (∀ q, IsHamPathOn G A q →
      ∀ (hq : 0 < q.length) (hp : cfg.L - 1 < p.length),
      q[q.length - 1]'(by omega) = p[cfg.L - 1]'hp → intDeg G A (q[0]'hq) = 3)
  hmode2 : cfg.mode = 2 →
    AtMostOneOutEnd G A ∧ cfg.reqY < cfg.L ∧
    (∀ hp : cfg.L - 1 < p.length, intDeg G A (p[cfg.L - 1]'hp) ≤ 2) ∧
    (∀ hp : cfg.reqY < p.length, intDeg G A (p[cfg.reqY]'hp) ≤ 2) ∧
    (∀ q, IsHamPathOn G A q →
      ∀ (hp : cfg.reqY < p.length),
      ∃ i, ∃ hi : i < q.length, q[i]'hi = p[cfg.reqY]'hp ∧
        i % 3 = 2 ∧ i ≠ 0 ∧ i ≠ q.length - 1)
private lemma endpointForced_sound {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg} {numE adjM forbM : Nat}
    (st : ValidState G A p cfg.L cfg.C numE adjM forbM)
    (mh : ModeHyp G A p cfg)
    {rec q : List Nat} {side : Bool} {u : Nat}
    (hrec : applyRec cfg.L cfg.mode adjM rec = some q)
    (hef : endpointForced cfg q side = some u) :
    ∃ hu : u < cfg.L, intDeg G A (p[u]'(by have := st.hpL; omega)) = 3 := by
  obtain ⟨hqL, hqlt, _, hqham, hqlast⟩ := applyRec_sound st hrec
  have hpL := st.hpL
  have hL2 := st.hL2
  let f : Nat → V := fun i => if hi : i < cfg.L then p[i]'(by omega) else p[0]'(by omega)
  have hq0_eq : getNth q 0 = q[0]'(by omega) := getNth_eq (by omega)
  have hq1_eq : getNth q (cfg.L - 1) = q[cfg.L - 1]'(by omega) := getNth_eq (by omega)
  have hq0_lt : getNth q 0 < cfg.L := hq0_eq ▸ hqlt _ (List.getElem_mem _)
  have hq1_lt : getNth q (cfg.L - 1) < cfg.L := hq1_eq ▸ hqlt _ (List.getElem_mem _)
  have hmap0 : (q.map f)[0]'(by simp [hqL]; omega) = p[getNth q 0]'(by omega) := by
    simp only [List.getElem_map, f, ← hq0_eq, hq0_lt, ↓reduceDIte]
  have hmap1 : (q.map f)[(q.map f).length - 1]'(by simp [hqL]; omega) = p[getNth q (cfg.L - 1)]'(by omega) := by
    simp only [List.length_map, hqL, List.getElem_map, f, ← hq1_eq, hq1_lt, ↓reduceDIte]
  unfold endpointForced at hef
  dsimp only at hef
  by_cases hm0 : cfg.mode = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hef
    subst hef
    have hno := (mh.hmode0 hm0).1
    cases side
    · refine ⟨hq0_lt, ?_⟩
      have := hno (q.map f) hqham
      simpa [hmap0] using this
    · refine ⟨hq1_lt, ?_⟩
      have h3 := hno.right_eq_three hqham
      rw [hmap1] at h3; exact h3
  · have hm0b : (cfg.mode == 0) = false := beq_false_of_ne hm0
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hef
    by_cases hm1 : cfg.mode = 1
    · simp only [hm1, beq_self_eq_true, ↓reduceIte] at hef
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hef
        subst hef
        refine ⟨hq0_lt, ?_⟩
        have h1 := mh.hmode1 hm1
        have hlast_val : (q.map f)[(q.map f).length - 1]'(by simp [hqL]; omega) = p[cfg.L - 1]'(by omega) := by
          rw [hmap1]; simp [hqlast hm1]
        have := h1.2.2 (q.map f) hqham (by simp [hqL]; omega) (by omega) hlast_val
        simpa [hmap0] using this
      · simp at hef
    · have hm1b : (cfg.mode == 1) = false := beq_false_of_ne hm1
      simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hef
      by_cases hm2 : cfg.mode = 2
      · simp only [hm2, beq_self_eq_true, ↓reduceIte] at hef
        obtain ⟨hmo, hreq, hdL, hdY, _⟩ := mh.hmode2 hm2
        cases side
        · cases hcond : (getNth q (cfg.L - 1) == cfg.reqY || getNth q (cfg.L - 1) == cfg.L - 1)
          · simp [hcond] at hef
          · simp only [Bool.false_eq_true, ↓reduceIte, hcond, Option.some.injEq] at hef
            subst hef
            refine ⟨hq0_lt, ?_⟩
            have hlt3 : intDeg G A (p[getNth q (cfg.L - 1)]'(by omega)) < 3 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hcond
              rcases hcond with h | h
              · have : intDeg G A (p[getNth q (cfg.L - 1)]'(by omega)) ≤ 2 := by simpa [h] using hdY (by omega)
                omega
              · have : intDeg G A (p[getNth q (cfg.L - 1)]'(by omega)) ≤ 2 := by simpa [h] using hdL (by omega)
                omega
            rcases hmo (q.map f) hqham with h0 | h1
            · rw [hmap0] at h0; exact h0
            · rw [hmap1] at h1; omega
        · cases hcond : (getNth q 0 == cfg.reqY || getNth q 0 == cfg.L - 1)
          · simp [hcond] at hef
          · simp only [↓reduceIte, hcond, Option.some.injEq] at hef
            subst hef
            refine ⟨hq1_lt, ?_⟩
            have hlt3 : intDeg G A (p[getNth q 0]'(by omega)) < 3 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hcond
              rcases hcond with h | h
              · have : intDeg G A (p[getNth q 0]'(by omega)) ≤ 2 := by simpa [h] using hdY (by omega)
                omega
              · have : intDeg G A (p[getNth q 0]'(by omega)) ≤ 2 := by simpa [h] using hdL (by omega)
                omega
            rcases hmo (q.map f) hqham with h0 | h1
            · rw [hmap0] at h0; omega
            · rw [hmap1] at h1; exact h1
      · have hm2b : (cfg.mode == 2) = false := beq_false_of_ne hm2
        simp [hm2b] at hef
private lemma maxDegAt_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg}
    (hpL : p.length = cfg.L) (mh : ModeHyp G A p cfg) {v : Nat} (hv : v < cfg.L) :
    intDeg G A (p[v]'(by omega)) ≤ maxDegAt cfg v := by
  unfold maxDegAt
  by_cases hm1 : cfg.mode = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte]
    by_cases hvL : v = cfg.L - 1
    · subst hvL; simp only [beq_self_eq_true, ↓reduceIte]
      exact (mh.hmode1 hm1).2.1 (by omega)
    · simp only [beq_false_of_ne hvL, Bool.false_eq_true, ↓reduceIte]
      exact intDeg_le_three G mh.hreg A _
  · simp only [beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte]
    by_cases hm2 : cfg.mode = 2
    · simp only [hm2, beq_self_eq_true, ↓reduceIte]
      by_cases hvY : v = cfg.reqY
      · subst hvY; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        exact (mh.hmode2 hm2).2.2.2.1 (by omega)
      · by_cases hvL : v = cfg.L - 1
        · subst hvL; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
          exact (mh.hmode2 hm2).2.2.1 (by omega)
        · simp only [beq_false_of_ne hvY, beq_false_of_ne hvL, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact intDeg_le_three G mh.hreg A _
    · simp only [beq_false_of_ne hm2, Bool.false_eq_true, ↓reduceIte]
      exact intDeg_le_three G mh.hreg A _
private lemma cycle_contra {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg}
    (hL2 : 2 ≤ cfg.L) (hpL : p.length = cfg.L) (mh : ModeHyp G A p cfg)
    (hm_ne1 : cfg.mode ≠ 1) {q : List V} (hqham : IsHamPathOn G A q) (hqL : q.length = cfg.L)
    (hcyc : G.Adj (q[0]'(by omega)) (q[cfg.L - 1]'(by omega))) : False := by
  by_cases hm0 : cfg.mode = 0
  · have hne : A.Nonempty := ⟨q[0]'(by omega), by rw [← hqham.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
    have hex : 1 ≤ exits G A := by have := exits_ge_three G mh.hreg mh.hconn hne (fun h => by have := mh.hproper; rw [h, Finset.card_univ] at this; omega); omega
    exact noOutEnd_not_cycle mh.hreg hqham (mh.hmode0 hm0).1 hex (by omega) (by simpa [hqL] using hcyc)
  · by_cases hm2 : cfg.mode = 2
    · obtain ⟨_, hreq, _, _, hb3⟩ := mh.hmode2 hm2
      obtain ⟨i, hi, hqi, _, _, _⟩ := hb3 q hqham (by omega)
      by_cases hi0 : i = 0
      · exact (hb3 q hqham (by omega)).elim (fun j hj => by
          have : j = i := by
            rcases hj with ⟨hjL, hqj, _, _, _⟩
            exact (List.Nodup.getElem_inj_iff hqham.2.2.1).mp (hqj.trans hqi.symm)
          rcases hj with ⟨_, _, _, hne0, _⟩
          omega)
      · have hrot := hqham.cycleRotate (by omega) (by simpa [hqL] using hcyc) hi
        have hprops := cycle_rotate_props hqham.2.1 hqham.2.2.1 (by omega) (by simpa [hqL] using hcyc) hi
        have h0_eq : (q.drop i ++ q.take i)[0]'(by rw [hprops.2.2.2.2.1]; omega) = p[cfg.reqY]'(by omega) := by
          rw [hprops.2.2.2.2.2]; exact hqi
        obtain ⟨j, hjL, hqj, _, hj0, _⟩ := hb3 (q.drop i ++ q.take i) hrot (by omega)
        have : j = 0 := (List.Nodup.getElem_inj_iff hrot.2.2.1).mp (hqj.trans h0_eq.symm)
        exact hj0 this
    · rcases mh.hm_valid with h0 | h1 | h2
      · exact absurd h0 hm0
      · exact absurd h1 hm_ne1
      · exact absurd h2 hm2
private lemma dom0210_goal {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg} {numE adjM forbM : Nat}
    (st : ValidState G A p cfg.L cfg.C numE adjM forbM)
    (mh : ModeHyp G A p cfg)
    (hdom : cfg.hasDom = true) (hnoY : cfg.reqY ≥ cfg.L)
    (hmod : cfg.targetEnd % 3 = 1) (hk : cfg.kDom = cfg.targetEnd / 3)
    {q : List Nat} (hqL : q.length = cfg.L) (hqlt : ∀ x ∈ q, x < cfg.L)
    (hqham : IsHamPathOn G A (q.map (fun x => if hx : x < cfg.L then p[x]'(by have := st.hpL; omega) else p[0]'(by have := st.hpL; have := st.hL2; omega))))
    (hqlast : cfg.mode = 1 → getNth q (cfg.L - 1) = cfg.L - 1)
    {i j : Nat} (h0210 : check0210 cfg.targetEnd i j = true)
    (hadj : G.Adj (p[getNth q i]'(by
        have hi : i < q.length := by unfold check0210 at h0210; simp at h0210; have := mh.htarg; omega
        rw [getNth_eq hi]; have := hqlt _ (List.getElem_mem hi); have := st.hpL; omega))
      (p[getNth q j]'(by
        have hj : j < q.length := by unfold check0210 at h0210; simp at h0210; have := mh.htarg; omega
        rw [getNth_eq hj]; have := hqlt _ (List.getElem_mem hj); have := st.hpL; omega))) :
    PTreeGoal G A p cfg := by
  have hpL := st.hpL
  have hL2 := st.hL2
  have htarg := mh.htarg
  unfold check0210 at h0210
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h0210
  rcases h0210 with ⟨⟨hij, hjT⟩, hres⟩
  let f : Nat → V := fun x => if hx : x < cfg.L then p[x]'(by omega) else p[0]'(by omega)
  let qv := (q.map f).take cfg.targetEnd
  have hqv_len : qv.length = cfg.targetEnd := by
    simp [qv, List.length_take, hqL, Nat.min_eq_left htarg]
  have hqv_ch : qv.IsChain G.Adj := isChain_take hqham.2.1 cfg.targetEnd
  have hqv_adj : G.Adj (qv[i]'(by omega)) (qv[j]'(by omega)) := by
    simp only [qv, List.getElem_take, List.getElem_map, f]
    have hiL : i < q.length := by omega
    have hjL : j < q.length := by omega
    have hqi : q[i]'hiL < cfg.L := hqlt _ (List.getElem_mem hiL)
    have hqj : q[j]'hjL < cfg.L := hqlt _ (List.getElem_mem hjL)
    simp only [hqi, hqj, ↓reduceDIte]
    simpa [getNth_eq hiL, getNth_eq hjL] using hadj
  obtain ⟨D, hDsub, hDcard, hDdom⟩ := dom_of_chord_02_10 hqv_ch (by omega)
    (by omega) (by omega) (by omega) hqv_adj hres
  unfold PTreeGoal
  simp only [hdom, ↓reduceIte]
  have hqv_sub_A : qv.toFinset ⊆ A := by
    intro v hv
    rw [← hqham.2.2.2]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hcov : (p.take cfg.targetEnd).toFinset ⊆ qv.toFinset := by
    by_cases hTL : cfg.targetEnd = cfg.L
    · have hqv_eq : qv = q.map f := by simp [qv, hTL, hqL]
      rw [hqv_eq, hqham.2.2.2, ← st.hham.2.2.2, hTL, ← hpL, List.take_length]
    · rcases mh.hm_valid with hm0 | hm1 | hm2
      · exfalso; exact hTL (mh.hmode0 hm0).2
      · have hT1 : cfg.targetEnd = cfg.L - 1 := (mh.hmode1 hm1).1
        intro v hv
        have hv_mem := List.mem_toFinset.mp hv
        obtain ⟨k, hkL, rfl⟩ := List.mem_iff_getElem.mp hv_mem
        have hk_lt : k < cfg.L - 1 := by
          have := List.length_take_le cfg.targetEnd p; omega
        simp only [List.getElem_take]
        have hpkA : p[k]'(by omega) ∈ (q.map f).toFinset := by
          rw [hqham.2.2.2, ← st.hham.2.2.2]
          exact List.mem_toFinset.mpr (List.getElem_mem _)
        obtain ⟨⟨t, ht⟩, hqt⟩ := mem_toFinset_iff_exists_getElem.mp hpkA
        have htL : t < cfg.L := by simp [hqL] at ht; exact ht
        have ht_ne : t ≠ cfg.L - 1 := by
          intro hteq
          have hlast_eq : (q.map f)[t]'ht = p[cfg.L - 1]'(by omega) := by
            have hq_last : q[cfg.L - 1]'(by omega) = cfg.L - 1 := by
              rw [← getNth_eq (by omega : cfg.L - 1 < q.length)]; exact hqlast hm1
            simp only [hteq, List.getElem_map, f, hq_last]
            have : cfg.L - 1 < cfg.L := by omega
            simp [this]
          have heq_p : p[k]'(by omega) = p[cfg.L - 1]'(by omega) := hqt.symm.trans hlast_eq
          have : k = cfg.L - 1 := (List.Nodup.getElem_inj_iff st.hham.2.2.1).mp heq_p
          omega
        have htT : t < cfg.targetEnd := by omega
        rw [List.mem_toFinset]
        have : p[k]'(by omega) = qv[t]'(by omega) := by
          simp only [qv, List.getElem_take]; exact hqt.symm
        rw [this]; exact List.getElem_mem _
      · exfalso
        have hreq := (mh.hmode2 hm2).2.1
        omega
  refine ⟨D, hDsub.trans hqv_sub_A, by omega, fun hy => by omega, ?_⟩
  intro v hv
  exact hDdom v (hcov hv)
private lemma checkDegSumAux_sound {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg} {numE adjM forbM : Nat}
    (st : ValidState G A p cfg.L cfg.C numE adjM forbM)
    (mh : ModeHyp G A p cfg)
    (qs : List (List Nat × Bool)) (seenMask acc tot : Nat)
    (h : checkDegSumAux cfg adjM qs seenMask acc = some tot) :
    tot ≤ acc + ∑ k : Fin cfg.L,
      if (seenMask &&& (1 <<< k.1)) == 0 then (intDeg G A (p[k.1]'(by have := st.hpL; omega)) - degM adjM k.1) else 0 := by
  have hpL := st.hpL
  have hL19 := st.hL19
  induction qs generalizing seenMask acc with
  | nil =>
    simp only [checkDegSumAux, Option.some.injEq] at h
    subst h; omega
  | cons hd rest ih =>
    rcases hd with ⟨rec, side⟩
    unfold checkDegSumAux at h
    cases hrec : applyRec cfg.L cfg.mode adjM rec with
    | none => simp [hrec] at h
    | some q =>
      simp only [hrec] at h
      cases hef : endpointForced cfg q side with
      | none => simp [hef] at h
      | some u =>
        simp only [hef] at h
        by_cases hseen : (seenMask &&& (1 <<< u)) ≠ 0
        · simp [hseen] at h
        · push Not at hseen
          simp only [hseen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨huL, hu3⟩ := endpointForced_sound st mh hrec hef
          have hih := ih (seenMask ||| (1 <<< u)) (acc + (3 - degM adjM u)) h
          have hsum_le : (3 - degM adjM u) +
              (∑ k : Fin cfg.L, if ((seenMask ||| (1 <<< u)) &&& (1 <<< k.1)) == 0
                then (intDeg G A (p[k.1]'(by omega)) - degM adjM k.1) else 0) ≤
              ∑ k : Fin cfg.L, if (seenMask &&& (1 <<< k.1)) == 0
                then (intDeg G A (p[k.1]'(by omega)) - degM adjM k.1) else 0 := by
            let g1 : Fin cfg.L → Nat := fun k =>
              if ((seenMask ||| (1 <<< u)) &&& (1 <<< k.1)) == 0
              then (intDeg G A (p[k.1]'(by omega)) - degM adjM k.1) else 0
            let g2 : Fin cfg.L → Nat := fun k =>
              if (seenMask &&& (1 <<< k.1)) == 0
              then (intDeg G A (p[k.1]'(by omega)) - degM adjM k.1) else 0
            have h1 : ∑ k : Fin cfg.L, g1 k =
                g1 ⟨u, huL⟩ + ∑ k ∈ Finset.univ.erase ⟨u, huL⟩, g1 k :=
              (Finset.add_sum_erase Finset.univ g1 (Finset.mem_univ ⟨u, huL⟩)).symm
            have h2 : ∑ k : Fin cfg.L, g2 k =
                g2 ⟨u, huL⟩ + ∑ k ∈ Finset.univ.erase ⟨u, huL⟩, g2 k :=
              (Finset.add_sum_erase Finset.univ g2 (Finset.mem_univ ⟨u, huL⟩)).symm
            have hgu1 : g1 ⟨u, huL⟩ = 0 := by
              simp only [g1]
              have hne0 : ((seenMask ||| (1 <<< u)) &&& (1 <<< u)) ≠ 0 := by
                intro hz
                have htb := congrArg (fun n => n.testBit u) hz
                simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft] at htb
              simp [beq_false_of_ne hne0]
            have hgu2 : g2 ⟨u, huL⟩ = 3 - degM adjM u := by
              simp only [g2, hseen, beq_self_eq_true, ↓reduceIte, hu3]
            have herase : ∑ k ∈ Finset.univ.erase ⟨u, huL⟩, g1 k ≤
                ∑ k ∈ Finset.univ.erase ⟨u, huL⟩, g2 k := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              simp only [g1, g2]
              by_cases hkz : (seenMask &&& (1 <<< k.1)) = 0
              · simp only [hkz, beq_self_eq_true, ↓reduceIte]
                split <;> omega
              · have hkz2 : ((seenMask ||| (1 <<< u)) &&& (1 <<< k.1)) ≠ 0 := by
                  intro hz
                  apply hkz
                  apply Nat.eq_of_testBit_eq
                  intro i
                  have hti := congrArg (fun n => n.testBit i) hz
                  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hti ⊢
                  cases h1 : seenMask.testBit i <;> cases h2 : (1 <<< k.1).testBit i <;> simp_all
                simp [beq_false_of_ne hkz, beq_false_of_ne hkz2]
            change (3 - degM adjM u) + ∑ k : Fin cfg.L, g1 k ≤ ∑ k : Fin cfg.L, g2 k
            rw [h1, h2, hgu1, hgu2]; omega
          omega
private lemma checkAllV_sound {cfg : PTreeCfg} {adjM forbM u chM : Nat}
    {exts : List (Nat × ExtReason)} {n v : Nat}
    (h : checkAllV cfg adjM forbM u chM exts n = true) (hv : v < n) :
    (v == u || testEdge adjM u v || testEdge forbM u v ||
      degM adjM v ≥ maxDegAt cfg v || hasDiamondM adjM u v || (((chM >>> v) &&& 1) == 1) ||
      match lookupExt exts v with
      | some r => checkExt cfg adjM u v r
      | none => false) = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold checkAllV at h
    simp only [Bool.and_eq_true] at h
    by_cases hvk : v = k
    · subst hvk; exact h.1
    · exact ih h.2 (by omega)
private lemma mem_chKeys_of_chMask : ∀ (cs : PChildren) {acc v : Nat},
    ((chMask cs acc >>> v) &&& 1) = 1 → ((acc >>> v) &&& 1) = 0 → v ∈ chKeys cs
  | .nil, acc, v, hbit, hacc => by unfold chMask at hbit; omega
  | .cons w t rest, acc, v, hbit, hacc => by
    simp only [chMask, chKeys, List.mem_cons] at hbit ⊢
    by_cases hvw : v = w
    · exact Or.inl hvw
    · refine Or.inr (mem_chKeys_of_chMask rest hbit ?_)
      have htb : ((acc ||| (1 <<< w)) >>> v &&& 1) = 0 := by
        have h1 : ((acc ||| (1 <<< w)) >>> v).testBit 0 = false := by
          rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.add_zero]
          have ha0 : acc.testBit v = false := by
            rw [Nat.testBit, Nat.and_comm, hacc]; rfl
          have hw0 : (1 <<< w).testBit v = false := by
            rw [Nat.testBit_shiftLeft]
            cases hle : decide (w ≤ v)
            · simp
            · simp only [Bool.true_and]
              have hpos : v - w ≠ 0 := by have := of_decide_eq_true hle; omega
              cases ht : (1 : Nat).testBit (v - w)
              · rfl
              · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht; omega
          rw [ha0, hw0]; rfl
        rw [Nat.and_one_is_mod]
        rw [Nat.testBit_zero] at h1
        cases hm : ((acc ||| (1 <<< w)) >>> v) % 2 with
        | zero => rfl
        | succ k =>
          have : ((acc ||| (1 <<< w)) >>> v) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : k = 0 := by omega
          subst this; simp [hm] at h1
      exact htb
theorem checkTreeS_sound {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg}
    (mh : ModeHyp G A p cfg) :
    ∀ (t : PTree) (numE adjM forbM : Nat),
      ValidState G A p cfg.L cfg.C numE adjM forbM →
      checkTreeS cfg numE adjM forbM t = true →
      PTreeGoal G A p cfg := by
  refine @PTree.rec
    (motive_1 := fun t => ∀ (numE adjM forbM : Nat),
      ValidState G A p cfg.L cfg.C numE adjM forbM →
      checkTreeS cfg numE adjM forbM t = true → PTreeGoal G A p cfg)
    (motive_2 := fun cs => ∀ (numE u adjM forbM : Nat),
      (st : ValidState G A p cfg.L cfg.C numE adjM forbM) →
      (hu : u < cfg.L) →
      (∃ v ∈ chKeys cs, ∃ hv : v < cfg.L, G.Adj (p[u]'(by have := st.hpL; omega)) (p[v]'(by have := st.hpL; omega))) →
      checkChildrenS cfg numE u adjM forbM cs = true → PTreeGoal G A p cfg)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro numE adjM forbM _ h; simp [checkTreeS] at h
  ·
    intro D numE adjM forbM st h
    unfold checkTreeS at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hdom, hlen⟩, halt⟩, hreqY⟩, hmask⟩
    have hpL := st.hpL
    have hL19 := st.hL19
    have htarg := mh.htarg
    rw [listLen_eq] at hlen
    rw [allLt_iff] at halt
    let f : Nat → V := fun x => if hx : x < cfg.L then p[x]'(by omega) else p[0]'(by have := st.hL2; omega)
    let Dfin : Finset V := (D.map f).toFinset
    unfold PTreeGoal
    simp only [hdom, ↓reduceIte]
    refine ⟨Dfin, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hdL : d < cfg.L := halt d hd
      simp only [f, hdL, ↓reduceDIte]
      rw [← st.hham.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
    · calc Dfin.card ≤ (D.map f).length := List.toFinset_card_le _
        _ = D.length := List.length_map _
        _ ≤ cfg.kDom := hlen
    · intro hy hp_y
      rcases (Bool.or_eq_true _ _).mp hreqY with hge | hmem
      · simp at hge; omega
      · have hyD : cfg.reqY ∈ D := (memNat_iff D cfg.reqY).mp hmem
        rw [List.mem_toFinset]
        have : p[cfg.reqY]'hp_y = f cfg.reqY := by simp [f, hy]
        rw [this]; exact List.mem_map_of_mem hyD
    · intro v hv
      have hv_mem := List.mem_toFinset.mp hv
      obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hv_mem
      have hiT : i < cfg.targetEnd := by
        have := List.length_take_le cfg.targetEnd p; omega
      have hiL : i < cfg.L := by omega
      simp only [List.getElem_take]
      have htb_rhs : ((1 <<< cfg.targetEnd) - 1).testBit i = true := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hiT
      have htb_lhs : (domMask adjM D 0 &&& ((1 <<< cfg.targetEnd) - 1)).testBit i = true := by
        rw [hmask]; exact htb_rhs
      rw [Nat.testBit_and, Bool.and_eq_true] at htb_lhs
      have hdom_i := (domMask_testBit adjM D 0 i (by omega)).mp htb_lhs.1
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hdom_i
      obtain ⟨d, hdD, hcov⟩ := hdom_i
      have hdL : d < cfg.L := halt d hdD
      have hpd_mem : p[d]'(by omega) ∈ Dfin := by
        rw [List.mem_toFinset]
        have : p[d]'(by omega) = f d := by simp [f, hdL]
        rw [this]; exact List.mem_map_of_mem hdD
      rcases hcov with rfl | hte
      · exact Or.inl hpd_mem
      · exact Or.inr ⟨p[d]'(by omega), hpd_mem, (st.hadj d i hdL hiL hte).symm⟩
  ·
    intro rec i j numE adjM forbM st h
    unfold checkTreeS at h
    cases hrec : applyRec cfg.L cfg.mode adjM rec with
    | none => simp [hrec] at h
    | some q =>
      simp only [hrec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hdom, hnoY⟩, hmod⟩, hk⟩, ⟨h0210, hte⟩⟩
      obtain ⟨hqL, hqlt, _, hqham, hqlast⟩ := applyRec_sound st hrec
      have hi : i < q.length := by unfold check0210 at h0210; simp at h0210; have := mh.htarg; omega
      have hj : j < q.length := by unfold check0210 at h0210; simp at h0210; have := mh.htarg; omega
      have hqiL : getNth q i < cfg.L := by rw [getNth_eq hi]; exact hqlt _ (List.getElem_mem hi)
      have hqjL : getNth q j < cfg.L := by rw [getNth_eq hj]; exact hqlt _ (List.getElem_mem hj)
      exact dom0210_goal st mh hdom hnoY hmod hk hqL hqlt hqham hqlast h0210
        (st.hadj _ _ hqiL hqjL hte)
  ·
    intro rec numE adjM forbM st h
    unfold checkTreeS at h
    cases hrec : applyRec cfg.L cfg.mode adjM rec with
    | none => simp [hrec] at h
    | some q =>
      simp only [hrec, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with ⟨hm_ne1, hte⟩
      obtain ⟨hqL, hqlt, _, hqham, _⟩ := applyRec_sound st hrec
      have hpL := st.hpL; have hL2 := st.hL2
      let f : Nat → V := fun x => if hx : x < cfg.L then p[x]'(by omega) else p[0]'(by omega)
      have hq0_eq : getNth q 0 = q[0]'(by omega) := getNth_eq (by omega)
      have hq1_eq : getNth q (cfg.L - 1) = q[cfg.L - 1]'(by omega) := getNth_eq (by omega)
      have hq0_lt : getNth q 0 < cfg.L := hq0_eq ▸ hqlt _ (List.getElem_mem _)
      have hq1_lt : getNth q (cfg.L - 1) < cfg.L := hq1_eq ▸ hqlt _ (List.getElem_mem _)
      have hadj : G.Adj ((q.map f)[0]'(by simp [hqL]; omega)) ((q.map f)[cfg.L - 1]'(by simp [hqL]; omega)) := by
        simp only [List.getElem_map, f, ← hq0_eq, ← hq1_eq, hq0_lt, hq1_lt, ↓reduceDIte]
        exact st.hadj _ _ hq0_lt hq1_lt hte
      exact False.elim (cycle_contra hL2 hpL mh hm_ne1 hqham (by simp [hqL]) hadj)
  ·
    intro rec numE adjM forbM st h
    unfold checkTreeS at h
    cases hrec : applyRec cfg.L cfg.mode adjM rec with
    | none => simp [hrec] at h
    | some q =>
      simp only [hrec] at h
      cases hpos : findPos q cfg.reqY 0 with
      | none => simp [hpos] at h
      | some idx =>
        simp only [hpos, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
        rcases h with ⟨hm2, hbad⟩
        obtain ⟨hqL, hqlt, _, hqham, _⟩ := applyRec_sound st hrec
        obtain ⟨_, hidxL, hqidx⟩ := findPos_sound q cfg.reqY 0 idx hpos
        simp only [Nat.sub_zero] at hidxL hqidx
        have hpL := st.hpL; have hL2 := st.hL2
        obtain ⟨_, hreq, _, _, hb3⟩ := mh.hmode2 hm2
        let f : Nat → V := fun x => if hx : x < cfg.L then p[x]'(by omega) else p[0]'(by omega)
        obtain ⟨j, hjL, hqj, hjmod, hj0, hjlast⟩ := hb3 (q.map f) hqham (by omega)
        have hqidx_eq : (q.map f)[idx]'(by simp; exact hidxL) = p[cfg.reqY]'(by omega) := by
          simp only [List.getElem_map, f, hqidx, hreq, ↓reduceDIte]
        have heq_ji : j = idx := (List.Nodup.getElem_inj_iff hqham.2.2.1).mp (hqj.trans hqidx_eq.symm)
        subst heq_ji
        simp only [List.length_map, hqL] at hjlast
        exact False.elim (by
          rcases hbad with (hmod | h0) | hlast
          · exact hmod hjmod
          · exact hj0 h0
          · exact hjlast hlast)
  ·
    intro rec numE adjM forbM st h
    unfold checkTreeS at h
    cases hrec : applyRec cfg.L cfg.mode adjM rec with
    | none => simp [hrec] at h
    | some q =>
      simp only [hrec, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ⟨hm2, h0in, h1in⟩
      obtain ⟨hqL, hqlt, _, hqham, _⟩ := applyRec_sound st hrec
      have hpL := st.hpL; have hL2 := st.hL2
      obtain ⟨hmo, hreq, hdL, hdY, _⟩ := mh.hmode2 hm2
      let f : Nat → V := fun x => if hx : x < cfg.L then p[x]'(by omega) else p[0]'(by omega)
      have hq0_eq : getNth q 0 = q[0]'(by omega) := getNth_eq (by omega)
      have hq1_eq : getNth q (cfg.L - 1) = q[cfg.L - 1]'(by omega) := getNth_eq (by omega)
      have hq0_lt : getNth q 0 < cfg.L := hq0_eq ▸ hqlt _ (List.getElem_mem _)
      have hq1_lt : getNth q (cfg.L - 1) < cfg.L := hq1_eq ▸ hqlt _ (List.getElem_mem _)
      have hd0 : intDeg G A ((q.map f)[0]'(by simp [hqL]; omega)) ≤ 2 := by
        simp only [List.getElem_map, f, ← hq0_eq, hq0_lt, ↓reduceDIte]
        rcases h0in with h | h
        · simpa [h] using hdY (by omega)
        · simpa [h] using hdL (by omega)
      have hd1 : intDeg G A ((q.map f)[(q.map f).length - 1]'(by simp [hqL]; omega)) ≤ 2 := by
        simp only [List.length_map, hqL, List.getElem_map, f, ← hq1_eq, hq1_lt, ↓reduceDIte]
        rcases h1in with h | h
        · simpa [h] using hdY (by omega)
        · simpa [h] using hdL (by omega)
      rcases hmo (q.map f) hqham with h3 | h3 <;> omega
  ·
    intro qs numE adjM forbM st h
    unfold checkTreeS at h
    cases hds : checkDegSumAux cfg adjM qs 0 0 with
    | none => simp [hds] at h
    | some tot =>
      simp only [hds, decide_eq_true_eq] at h
      have hle := checkDegSumAux_sound st mh qs 0 0 tot hds
      simp only [Nat.zero_and, beq_self_eq_true, ↓reduceIte, Nat.zero_add] at hle
      have hpL := st.hpL; have hL2 := st.hL2
      have hsub_add : ∑ k : Fin cfg.L, (intDeg G A (p[k.1]'(by omega)) - degM adjM k.1) +
          ∑ k : Fin cfg.L, degM adjM k.1 = ∑ k : Fin cfg.L, intDeg G A (p[k.1]'(by omega)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have := degM_le_intDeg st k.2
        omega
      have hint_eq : ∑ k : Fin cfg.L, intDeg G A (p[k.1]'(by omega)) =
          (∑ k : Fin cfg.L, pathDeg cfg.L k.1) + ∑ k : Fin cfg.L, chordDeg G p k.1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold chordDeg
        have hlt : k.1 < p.length := by omega
        have hpd := pathDeg_le_intDeg st.hham.2.1 st.hham.2.2.1 (by omega : 2 ≤ p.length) hlt
        have hpd_eq : pathDeg p.length k.1 = pathDeg cfg.L k.1 := by rw [hpL]
        simp only [hlt, ↓reduceDIte, st.hham.2.2.2] at hpd ⊢
        omega
      have hpd_sum : ∑ k : Fin cfg.L, pathDeg cfg.L k.1 = 2 * (cfg.L - 1) := sum_pathDeg cfg.L hL2
      have hC := st.hC
      have hsum := st.hsum
      omega
  ·
    intro rec side exts children ih_ch numE adjM forbM st h
    unfold checkTreeS at h
    cases hrec : applyRec cfg.L cfg.mode adjM rec with
    | none => simp [hrec] at h
    | some q =>
      simp only [hrec] at h
      cases hef : endpointForced cfg q side with
      | none => simp [hef] at h
      | some u =>
        simp only [hef] at h
        by_cases hge3 : degM adjM u ≥ 3
        · simp [hge3] at h
        · simp only [hge3, ↓reduceIte, Bool.and_eq_true] at h
          rcases h with ⟨hallV, hch⟩
          obtain ⟨huL, hu3⟩ := endpointForced_sound st mh hrec hef
          have hpL := st.hpL; have hL2 := st.hL2
          obtain ⟨v, hvL, hvu, hnew, hadj_uv⟩ := exists_new_neighbor st huL (by omega)
          have hcov := checkAllV_sound hallV hvL
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcov
          rcases hcov with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
          · exact absurd h1 hvu
          · rw [hnew] at h2; exact absurd h2 Bool.false_ne_true
          · exact absurd hadj_uv (st.hforb u v huL hvL h3)
          · have hlt_v := degM_lt_intDeg_of_new_edge st hvL huL
              (by rw [st.hsym v u (by have := st.hL19; omega) (by have := st.hL19; omega)]; exact hnew) hadj_uv.symm
            have hle_v := maxDegAt_bound hpL mh hvL
            omega
          · exact absurd hadj_uv (hasDiamondM_sound st mh.hdf huL hvL h5)
          · have hv_mem : v ∈ chKeys children := mem_chKeys_of_chMask children h6 (by simp)
            exact ih_ch numE u adjM forbM st huL ⟨v, hv_mem, hvL, hadj_uv⟩ hch
          · cases hlu : lookupExt exts v with
            | none => simp [hlu] at h7
            | some r =>
              simp only [hlu] at h7
              cases r with
              | cyc rec' =>
                unfold checkExt at h7
                by_cases hm1 : cfg.mode = 1
                · simp [hm1] at h7
                · simp only [beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte] at h7
                  cases hrec' : applyRec cfg.L cfg.mode adjM rec' with
                  | none => simp [hrec'] at h7
                  | some q' =>
                    simp only [hrec', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h7
                    obtain ⟨hq'L, hq'lt, _, hq'ham, _⟩ := applyRec_sound st hrec'
                    let f : Nat → V := fun x => if hx : x < cfg.L then p[x]'(by omega) else p[0]'(by omega)
                    have ha_eq : getNth q' 0 = q'[0]'(by omega) := getNth_eq (by omega)
                    have hb_eq : getNth q' (cfg.L - 1) = q'[cfg.L - 1]'(by omega) := getNth_eq (by omega)
                    have ha_lt : getNth q' 0 < cfg.L := ha_eq ▸ hq'lt _ (List.getElem_mem _)
                    have hb_lt : getNth q' (cfg.L - 1) < cfg.L := hb_eq ▸ hq'lt _ (List.getElem_mem _)
                    have hcyc_adj : G.Adj ((q'.map f)[0]'(by simp [hq'L]; omega))
                        ((q'.map f)[cfg.L - 1]'(by simp [hq'L]; omega)) := by
                      simp only [List.getElem_map, f, ← ha_eq, ← hb_eq, ha_lt, hb_lt, ↓reduceDIte]
                      rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hadj_uv
                      · exact hadj_uv.symm
                    exact False.elim (cycle_contra hL2 hpL mh hm1 hq'ham (by simp [hq'L]) hcyc_adj)
              | d0210 rec' i j =>
                unfold checkExt at h7
                by_cases hcond : (cfg.hasDom && cfg.reqY ≥ cfg.L && cfg.targetEnd % 3 == 1 && cfg.kDom == cfg.targetEnd / 3) = true
                · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨hdom, hnoY⟩, hmod⟩, hk⟩
                  cases hrec' : applyRec cfg.L cfg.mode adjM rec' with
                  | none => simp [hrec'] at h7
                  | some q' =>
                    simp only [hrec', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h7
                    rcases h7 with ⟨h0210, hpair⟩
                    obtain ⟨hq'L, hq'lt, _, hq'ham, hq'last⟩ := applyRec_sound st hrec'
                    have hi : i < q'.length := by unfold check0210 at h0210; simp at h0210; have := mh.htarg; omega
                    have hj : j < q'.length := by unfold check0210 at h0210; simp at h0210; have := mh.htarg; omega
                    have hadj_ij : G.Adj (p[getNth q' i]'(by rw [getNth_eq hi]; have := hq'lt _ (List.getElem_mem hi); omega))
                        (p[getNth q' j]'(by rw [getNth_eq hj]; have := hq'lt _ (List.getElem_mem hj); omega)) := by
                      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · simpa [h1, h2] using hadj_uv
                      · simpa [h1, h2] using hadj_uv.symm
                    exact dom0210_goal st mh hdom hnoY hmod hk hq'L hq'lt hq'ham hq'last h0210 hadj_ij
                · simp [hcond] at h7
  ·
    intro numE u adjM forbM _ _ hex _
    rcases hex with ⟨v, hv, _⟩; simp [chKeys] at hv
  ·
    intro w t rest ih_t ih_rest numE u adjM forbM st hu hex hch
    unfold checkChildrenS at hch
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hch
    rcases hch with ⟨⟨⟨⟨hwL, hwu⟩, hnew⟩, ht_ok⟩, hrest_ok⟩
    have hpL := st.hpL
    by_cases hadj_uw : G.Adj (p[u]'(by omega)) (p[w]'(by omega))
    · exact ih_t (numE + 1) (addEdge adjM u w) forbM
        (validState_addEdge st hu hwL (Ne.symm hwu) hnew hadj_uw) ht_ok
    · obtain ⟨v, hv_mem, hvL, hadj_uv⟩ := hex
      simp only [chKeys, List.mem_cons] at hv_mem
      rcases hv_mem with rfl | hv_rest
      · exact absurd hadj_uv hadj_uw
      · exact ih_rest numE u adjM (addEdge forbM u w)
          (validState_addForb st hu hwL hadj_uw) hu ⟨v, hv_rest, hvL, hadj_uv⟩ hrest_ok
private lemma testEdge_pathAdjM (k a b : Nat) (hk : k < 19) (ha : a < 20) (hb : b < 20) :
    testEdge (pathAdjM k 0) a b = true ↔
      (a < k ∧ b = a + 1) ∨ (b < k ∧ a = b + 1) := by
  suffices hgen : ∀ (n acc : Nat), n < 19 →
      (testEdge (pathAdjM n acc) a b = true ↔
        testEdge acc a b = true ∨ (a < n ∧ b = a + 1) ∨ (b < n ∧ a = b + 1)) by
    have h0 : testEdge 0 a b = false := by unfold testEdge; simp
    simpa [h0] using hgen k 0 hk
  intro n
  induction n with
  | zero => intro acc _; simp [pathAdjM]
  | succ m ih =>
    intro acc hm
    unfold pathAdjM
    rw [ih (addEdge acc m (m + 1)) (by omega), testEdge_addEdge acc m (m + 1) a b (by omega) (by omega) ha hb]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (((h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · by_cases ham : a = m
        · subst ham; exact Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · by_cases hbm : b = m
        · subst hbm; exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
lemma initPathM_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {L C forbM : Nat}
    (hL2 : 2 ≤ L) (hL19 : L ≤ 19) (hpL : p.length = L)
    (hham : IsHamPathOn G A p)
    (hC : ∑ k : Fin L, chordDeg G p k.1 ≤ 2 * C)
    (hforb : ∀ u v, (hu : u < L) → (hv : v < L) → testEdge forbM u v = true →
      ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega))) :
    ValidState G A p L C 0 (initPathM L) forbM := by
  have hte : ∀ a b, a < 20 → b < 20 →
      (testEdge (initPathM L) a b = true ↔ (a + 1 < L ∧ b = a + 1) ∨ (b + 1 < L ∧ a = b + 1)) := by
    intro a b ha hb
    unfold initPathM
    rw [testEdge_pathAdjM (L - 1) a b (by omega) ha hb]
    omega
  refine ⟨hL2, hL19, hpL, hham, hC, ?_, ?_, ?_, ?_, hforb, ?_⟩
  · intro u v hu hv
    cases h1 : testEdge (initPathM L) u v <;> cases h2 : testEdge (initPathM L) v u
    · rfl
    · exfalso
      have := (hte v u hv hu).mp h2
      have := (hte u v hu hv).mpr (by tauto)
      rw [h1] at this; exact Bool.false_ne_true this
    · exfalso
      have := (hte u v hu hv).mp h1
      have := (hte v u hv hu).mpr (by tauto)
      rw [h2] at this; exact Bool.false_ne_true this
    · rfl
  · intro u hu
    cases h1 : testEdge (initPathM L) u u
    · rfl
    · exfalso; have := (hte u u hu hu).mp h1; omega
  · intro u v hu hv h1
    have := (hte u v hu hv).mp h1; omega
  · intro u v hu hv h1
    rcases (hte u v (by omega) (by omega)).mp h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact isChain_adj_succ hham.2.1 (by omega)
    · exact (isChain_adj_succ hham.2.1 (by omega)).symm
  · have hdeg_eq : ∀ k : Fin L, degM (initPathM L) k.1 = pathDeg L k.1 := by
      intro k
      unfold degM pathDeg
      rw [pop20_eq_card]
      by_cases hk0 : k.1 = 0
      · have hkL : k.1 ≠ L - 1 := by omega
        have hset : (Finset.range 20).filter (fun i => (rowMask (initPathM L) k.1).testBit i) = {1} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          by_cases hi : i < 20
          · rw [testBit_rowMask _ k.1 i hi, hte k.1 i (by omega) hi]; omega
          · constructor <;> intro h <;> omega
        rw [hset, Finset.card_singleton]; simp [hk0, hkL]
      · by_cases hkL : k.1 = L - 1
        · have hset : (Finset.range 20).filter (fun i => (rowMask (initPathM L) k.1).testBit i) = {L - 2} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            by_cases hi : i < 20
            · rw [testBit_rowMask _ k.1 i hi, hte k.1 i (by omega) hi]; omega
            · constructor <;> intro h <;> omega
          rw [hset, Finset.card_singleton]; simp [hk0, hkL]
        · have hset : (Finset.range 20).filter (fun i => (rowMask (initPathM L) k.1).testBit i) = {k.1 - 1, k.1 + 1} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
            by_cases hi : i < 20
            · rw [testBit_rowMask _ k.1 i hi, hte k.1 i (by omega) hi]; omega
            · constructor <;> intro h <;> omega
          rw [hset, Finset.card_pair (by omega)]; simp [hk0, hkL]
    have hsum_eq : ∑ k : Fin L, degM (initPathM L) k.1 = ∑ k : Fin L, pathDeg L k.1 :=
      Finset.sum_congr rfl (fun k _ => hdeg_eq k)
    rw [hsum_eq, sum_pathDeg L hL2]; omega
lemma testEdge_initForb0210 {L targetEnd : Nat} {addCyc : Bool}
    (hL19 : L ≤ 19) (hTL : targetEnd ≤ L) {a b : Nat} (ha : a < L) (hb : b < L)
    (h : testEdge (initForb0210 L targetEnd addCyc) a b = true) :
    (addCyc = true ∧ ((a = 0 ∧ b = L - 1) ∨ (a = L - 1 ∧ b = 0))) ∨
    (a + 2 ≤ b ∧ b < targetEnd ∧ ((a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 1 ∧ b % 3 = 0))) ∨
    (b + 2 ≤ a ∧ a < targetEnd ∧ ((b % 3 = 0 ∧ a % 3 = 2) ∨ (b % 3 = 1 ∧ a % 3 = 0))) := by
  have hrow : ∀ u m acc, u < 20 → m ≤ 20 →
      (testEdge (initForbRow targetEnd u m acc) a b = true →
        testEdge acc a b = true ∨
        (a + 2 ≤ b ∧ b < targetEnd ∧ ((a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 1 ∧ b % 3 = 0))) ∨
        (b + 2 ≤ a ∧ a < targetEnd ∧ ((b % 3 = 0 ∧ a % 3 = 2) ∨ (b % 3 = 1 ∧ a % 3 = 0)))) := by
    intro u m
    induction m with
    | zero => intro acc _ _ h1; exact Or.inl h1
    | succ k ih =>
      intro acc hu hk h1
      unfold initForbRow at h1
      rcases ih _ hu (by omega) h1 with h2 | h2 | h2
      · split at h2
        · rename_i hcond
          rw [testEdge_addEdge acc u k a b hu (by omega) (by omega) (by omega)] at h2
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2 hcond
          rcases h2 with (h3 | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · exact Or.inl h3
          · exact Or.inr (Or.inl ⟨hcond.1.1, hcond.1.2, hcond.2⟩)
          · exact Or.inr (Or.inr ⟨hcond.1.1, hcond.1.2, hcond.2⟩)
        · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  have hall : ∀ m acc, m ≤ 20 →
      (testEdge (initForbAll targetEnd m acc) a b = true →
        testEdge acc a b = true ∨
        (a + 2 ≤ b ∧ b < targetEnd ∧ ((a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 1 ∧ b % 3 = 0))) ∨
        (b + 2 ≤ a ∧ a < targetEnd ∧ ((b % 3 = 0 ∧ a % 3 = 2) ∨ (b % 3 = 1 ∧ a % 3 = 0)))) := by
    intro m
    induction m with
    | zero => intro acc _ h1; exact Or.inl h1
    | succ k ih =>
      intro acc hk h1
      unfold initForbAll at h1
      rcases ih _ (by omega) h1 with h2 | h2 | h2
      · exact hrow k targetEnd acc (by omega) (by omega) h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  unfold initForb0210 at h
  cases addCyc
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases hall targetEnd 0 (by omega) h with h0 | h1 | h2
    · unfold testEdge at h0; simp at h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · simp only [↓reduceIte] at h
    rw [testEdge_addEdge _ 0 (L - 1) a b (by omega) (by omega) (by omega) (by omega)] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (hm | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · rcases hall targetEnd 0 (by omega) hm with h0 | h1 | h2
      · unfold testEdge at h0; simp at h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
private lemma testEdge_addSymForb {L m acc a b : Nat} (hL19 : L ≤ 19) (hm : m ≤ L)
    (ha : a < L) (hb : b < L) (h : testEdge (addSymForb L m acc) a b = true) :
    testEdge acc a b = true ∨
    (a = L - 1 ∧ 2 ≤ L - 1 - b ∧ L - 1 - b < m) ∨
    (b = L - 1 ∧ 2 ≤ L - 1 - a ∧ L - 1 - a < m) := by
  induction m generalizing acc with
  | zero => exact Or.inl h
  | succ k ih =>
    unfold addSymForb at h
    rcases ih (by omega) h with h1 | h1 | h1
    · split at h1
      · rename_i hk2
        rw [testEdge_addEdge acc (L - 1 - k) (L - 1) a b (by omega) (by omega) (by omega) (by omega)] at h1
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 hk2
        rcases h1 with (h0 | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1.1, h1.2.1, by omega⟩)
    · exact Or.inr (Or.inr ⟨h1.1, h1.2.1, by omega⟩)
theorem checkSymList_sound {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg} {initF : Nat}
    (hL2 : 2 ≤ cfg.L) (hL19 : cfg.L ≤ 19) (hpL : p.length = cfg.L)
    (hham : IsHamPathOn G A p)
    (hC : ∑ k : Fin cfg.L, chordDeg G p k.1 ≤ 2 * cfg.C)
    (hm0 : cfg.mode = 0) (hnoY : cfg.reqY ≥ cfg.L)
    (mh : ModeHyp G A p cfg)
    (hforb_p : ∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) → testEdge initF u v = true →
      ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega)))
    (hforb_rev : ∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) → testEdge initF u v = true →
      ¬ G.Adj (p.reverse[u]'(by rw [List.length_reverse]; omega))
              (p.reverse[v]'(by rw [List.length_reverse]; omega)))
    (hbranches : ∀ a, 2 ≤ a → a + 1 < cfg.L → testEdge initF 0 a = false →
      ∃ t : PTree,
        let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF
        checkTreeS cfg 1 (addEdge (initPathM cfg.L) 0 a) (addSymForb cfg.L a prevF) t = true) :
    PTreeGoal G A p cfg := by
  have hno := (mh.hmode0 hm0).1
  have hT := (mh.hmode0 hm0).2
  suffices hmain : ∀ (q : List V) (_ : q.length = cfg.L) (_ : IsHamPathOn G A q)
      (_ : ∑ k : Fin cfg.L, chordDeg G q k.1 ≤ 2 * cfg.C)
      (_ : ∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) → testEdge initF u v = true →
        ¬ G.Adj (q[u]'(by omega)) (q[v]'(by omega)))
      (a0 : Nat) (_ : 2 ≤ a0) (_ : a0 + 1 < cfg.L)
      (_ : G.Adj (q[0]'(by omega)) (q[a0]'(by omega)))
      (_ : ∀ (j : Nat) (_ : 2 ≤ j) (_ : j < a0), ¬ G.Adj (q[0]'(by omega)) (q[j]'(by omega)))
      (_ : ∀ j, 2 ≤ j → j < a0 → ¬ G.Adj (q[cfg.L - 1]'(by omega)) (q[cfg.L - 1 - j]'(by omega))),
      PTreeGoal G A p cfg by
    have hdeg0 : intDeg G A (p[0]'(by omega)) = 3 := by have := hno p hham; simpa using this
    have hdegL : intDeg G A (p[cfg.L - 1]'(by omega)) = 3 := by have := hno.right_eq_three hham; simpa [hpL] using this
    have hncyc : ¬ G.Adj (p[0]'(by omega)) (p[cfg.L - 1]'(by omega)) := by
      intro hc
      have hne : A.Nonempty := ⟨p[0]'(by omega), by rw [← hham.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hex : 1 ≤ exits G A := by have := exits_ge_three G mh.hreg mh.hconn hne (fun h => by have := mh.hproper; rw [h, Finset.card_univ] at this; omega); omega
      exact noOutEnd_not_cycle mh.hreg hham hno hex (by omega) (by simpa [hpL] using hc)
    obtain ⟨a, b, ha2, hab, hbL, hadj_a, _⟩ :=
      exists_two_left_chords hham.2.1 hham.2.2.1 (by omega) (by rw [hham.2.2.2]; exact hdeg0) (by simpa [hpL] using hncyc)
    have hex0 : ∃ (a : Nat) (_ : 2 ≤ a) (_ : a + 1 < cfg.L), G.Adj (p[0]'(by omega)) (p[a]'(by omega)) :=
      ⟨a, ha2, by omega, hadj_a⟩
    obtain ⟨b1, b2, hb1, hb12, hb2L, _, hadj_b2⟩ :=
      exists_two_right_chords hham.2.1 hham.2.2.1 (by omega) (by rw [hham.2.2.2]; simpa [hpL] using hdegL) (by simpa [hpL] using hncyc)
    have hex1 : ∃ (j : Nat) (_ : 2 ≤ j) (_ : j + 1 < cfg.L), G.Adj (p[cfg.L - 1]'(by omega)) (p[cfg.L - 1 - j]'(by omega)) := by
      refine ⟨cfg.L - 1 - b2, by omega, by omega, ?_⟩
      have hsub : cfg.L - 1 - (cfg.L - 1 - b2) = b2 := by omega
      simpa [hsub, hpL] using hadj_b2.symm
    let a0 := Nat.find hex0
    obtain ⟨ha0_2, ha0_L, ha0_adj⟩ := Nat.find_spec hex0
    have ha0_min : ∀ (j : Nat) (_ : 2 ≤ j) (_ : j < a0), ¬ G.Adj (p[0]'(by omega)) (p[j]'(by omega)) :=
      fun j hj2 hja hadj => Nat.find_min hex0 hja ⟨hj2, by omega, hadj⟩
    let a1 := Nat.find hex1
    obtain ⟨ha1_2, ha1_L, ha1_adj⟩ := Nat.find_spec hex1
    have ha1_min : ∀ (j : Nat) (_ : 2 ≤ j) (_ : j < a1), ¬ G.Adj (p[cfg.L - 1]'(by omega)) (p[cfg.L - 1 - j]'(by omega)) :=
      fun j hj2 hja hadj => Nat.find_min hex1 hja ⟨hj2, by omega, hadj⟩
    by_cases hle : a0 ≤ a1
    · exact hmain p hpL hham hC hforb_p a0 ha0_2 ha0_L ha0_adj ha0_min
        (fun j hj2 hja => ha1_min j hj2 (by omega))
    · have hrevL : p.reverse.length = cfg.L := by rw [List.length_reverse, hpL]
      have hrev_ham : IsHamPathOn G A p.reverse := hham.reverse
      have hrev_C : ∑ k : Fin cfg.L, chordDeg G p.reverse k.1 ≤ 2 * cfg.C := by
        have h1 : ∀ q : List V, (hqL : q.length = cfg.L) → (hq : IsHamPathOn G A q) →
            (∑ k : Fin cfg.L, chordDeg G q k.1) + 2 * (cfg.L - 1) = ∑ v ∈ A, intDeg G A v := by
          intro q hqL hq
          have hpd := sum_pathDeg cfg.L hL2
          have hint : ∑ k : Fin cfg.L, (pathDeg cfg.L k.1 + chordDeg G q k.1) =
              ∑ k : Fin cfg.L, intDeg G A (q[k.1]'(by omega)) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            unfold chordDeg
            have hlt : k.1 < q.length := by omega
            have hle_pd := pathDeg_le_intDeg hq.2.1 hq.2.2.1 (by omega : 2 ≤ q.length) hlt
            have hpd_eq : pathDeg q.length k.1 = pathDeg cfg.L k.1 := by rw [hqL]
            simp only [hlt, ↓reduceDIte, hq.2.2.2] at hle_pd ⊢
            omega
          rw [Finset.sum_add_distrib, hpd] at hint
          have hbij : ∑ k : Fin cfg.L, intDeg G A (q[k.1]'(by omega)) = ∑ v ∈ A, intDeg G A v := by
            let e : Fin cfg.L ↪ V := ⟨fun k => q[k.1]'(by omega),
              fun x y hxy => Fin.ext ((List.Nodup.getElem_inj_iff hq.2.2.1).mp hxy)⟩
            have hmap : Finset.univ.map e = A := by
              ext v; rw [← hq.2.2.2, mem_toFinset_iff_exists_getElem]
              simp only [Finset.mem_map, Finset.mem_univ, true_and, e]
              constructor
              · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
              · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
            rw [← hmap, Finset.sum_map]; rfl
          omega
        have hp1 := h1 p hpL hham; have hr1 := h1 p.reverse hrevL hrev_ham; omega
      have hget_rev : ∀ j (hj : j < cfg.L), p.reverse[j]'(by omega) = p[cfg.L - 1 - j]'(by omega) := by
        intro j hj; rw [List.getElem_reverse]; congr 1; omega
      exact hmain p.reverse hrevL hrev_ham hrev_C hforb_rev a1 ha1_2 ha1_L
        (by rw [hget_rev 0 (by omega), hget_rev a1 (by omega)]; simpa using ha1_adj)
        (fun j hj2 hja => by rw [hget_rev 0 (by omega), hget_rev j (by omega)]; simpa using ha1_min j hj2 hja)
        (fun j hj2 hja => by
          rw [hget_rev (cfg.L - 1) (by omega), hget_rev (cfg.L - 1 - j) (by omega)]
          have hs1 : cfg.L - 1 - (cfg.L - 1) = 0 := by omega
          have hs2 : cfg.L - 1 - (cfg.L - 1 - j) = j := by omega
          simpa [hs1, hs2] using ha0_min j hj2 (by omega))
  intro q hqL hqham hqC hforb_q a0 ha0_2 ha0_L hadj_a0 hmin0 hminL
  have hgoal_iff : PTreeGoal G A q cfg → PTreeGoal G A p cfg := by
    intro hg; unfold PTreeGoal at hg ⊢
    by_cases hdom : cfg.hasDom = true
    · simp only [hdom, ↓reduceIte] at hg ⊢
      rcases hg with ⟨D, hDsub, hDcard, _, hDdom⟩
      have htake_q : (q.take cfg.targetEnd).toFinset = A := by rw [hT, ← hqL, List.take_length, hqham.2.2.2]
      have htake_p : (p.take cfg.targetEnd).toFinset = A := by rw [hT, ← hpL, List.take_length, hham.2.2.2]
      rw [htake_q] at hDdom; rw [htake_p]
      exact ⟨D, hDsub, hDcard, fun hy => by omega, hDdom⟩
    · simp only [hdom, Bool.false_eq_true, ↓reduceIte] at hg ⊢
  apply hgoal_iff
  have hnot_init : testEdge initF 0 a0 = false := by
    cases hte : testEdge initF 0 a0
    · rfl
    · exact absurd hadj_a0 (hforb_q 0 a0 (by omega) (by omega) hte)
  obtain ⟨t, ht_ok⟩ := hbranches a0 ha0_2 ha0_L hnot_init
  have hprev_forb : ∀ n acc, n ≤ a0 →
      (∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) → testEdge acc u v = true →
        ¬ G.Adj (q[u]'(by omega)) (q[v]'(by omega))) →
      ∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) →
        testEdge ((List.range n).foldl (fun a j => if 2 ≤ j then addEdge a 0 j else a) acc) u v = true →
        ¬ G.Adj (q[u]'(by omega)) (q[v]'(by omega)) := by
    intro n
    induction n with
    | zero => intro acc _ hf u v hu hv hte; exact hf u v hu hv hte
    | succ k ih =>
      intro acc hk hf u v hu hv hte
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hte
      split at hte
      · rename_i hk2
        rw [testEdge_addEdge _ 0 k u v (by omega) (by omega) (by omega) (by omega)] at hte
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
        rcases hte with (h1 | ⟨hu0, hvk⟩) | ⟨huk, hv0⟩
        · exact ih acc (by omega) hf u v hu hv h1
        · subst hu0; subst hvk; exact hmin0 v hk2 (by omega)
        · subst huk; subst hv0; exact fun h => hmin0 u hk2 (by omega) h.symm
      · exact ih acc (by omega) hf u v hu hv hte
  have mhq : ModeHyp G A q cfg :=
    ⟨mh.hreg, mh.hconn, mh.hdf, mh.hproper, mh.htarg, mh.hm_valid, mh.hmode0,
     fun hm1 => by omega, fun hm2 => by omega⟩
  have hst0 := initPathM_valid hL2 hL19 hqL hqham hqC (forbM := addSymForb cfg.L a0 _) (by
    intro u v hu hv hte
    rcases testEdge_addSymForb hL19 (by omega) hu hv hte with h1 | h1 | h1
    · exact hprev_forb a0 initF le_rfl hforb_q u v hu hv h1
    · rcases h1 with ⟨rfl, h2, h3⟩
      have hsub : cfg.L - 1 - (cfg.L - 1 - v) = v := by omega
      simpa [hsub] using hminL (cfg.L - 1 - v) h2 h3
    · rcases h1 with ⟨rfl, h2, h3⟩
      have hsub : cfg.L - 1 - (cfg.L - 1 - u) = u := by omega
      intro hadj; exact hminL (cfg.L - 1 - u) h2 h3 (by simpa [hsub] using hadj.symm))
  have hnew0 : testEdge (initPathM cfg.L) 0 a0 = false := by
    unfold initPathM
    cases h1 : testEdge (pathAdjM (cfg.L - 1) 0) 0 a0
    · rfl
    · exfalso; have := (testEdge_pathAdjM (cfg.L - 1) 0 a0 (by omega) (by omega) (by omega)).mp h1; omega
  have hst1 := validState_addEdge hst0 (by omega : 0 < cfg.L) (by omega : a0 < cfg.L) (by omega) hnew0 hadj_a0
  exact checkTreeS_sound mhq t 1 _ _ hst1 ht_ok
theorem checkTipSplit_sound {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {p : List V} {cfg : PTreeCfg} {initF : Nat}
    (hL2 : 2 ≤ cfg.L) (hL19 : cfg.L ≤ 19) (hpL : p.length = cfg.L)
    (hham : IsHamPathOn G A p)
    (hC : ∑ k : Fin cfg.L, chordDeg G p k.1 ≤ 2 * cfg.C)
    (hm1 : cfg.mode = 1)
    (mh : ModeHyp G A p cfg)
    (hforb_p : ∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) → testEdge initF u v = true →
      ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega)))
    (hbranches : ∀ a, 2 ≤ a → a < cfg.L → testEdge initF 0 a = false →
      ∃ t : PTree,
        let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF
        checkTreeS cfg 1 (addEdge (initPathM cfg.L) 0 a) prevF t = true) :
    PTreeGoal G A p cfg := by
  have hdeg0 : intDeg G A (p[0]'(by omega)) = 3 :=
    (mh.hmode1 hm1).2.2 p hham (by omega) (by omega) (by simp [hpL])
  have hex0 : ∃ (a : Nat) (_ : 2 ≤ a) (_ : a < cfg.L), G.Adj (p[0]'(by omega)) (p[a]'(by omega)) := by
    by_cases hcyc : G.Adj (p[0]'(by omega)) (p[cfg.L - 1]'(by omega))
    · by_cases hL3 : 3 ≤ cfg.L
      · exact ⟨cfg.L - 1, by omega, by omega, hcyc⟩
      · have hle2 : intDeg G A (p[0]'(by omega)) ≤ A.card := Finset.card_le_card Finset.inter_subset_right
        have hcard : A.card = 2 := by rw [← hham.2.2.2, List.toFinset_card_of_nodup hham.2.2.1, hpL]; omega
        omega
    · obtain ⟨a, _, ha2, _, haL, hadj_a, _⟩ :=
        exists_two_left_chords hham.2.1 hham.2.2.1 (by omega) (by rw [hham.2.2.2]; exact hdeg0) (by simpa [hpL] using hcyc)
      exact ⟨a, ha2, by omega, hadj_a⟩
  let a0 := Nat.find hex0
  obtain ⟨ha0_2, ha0_L, ha0_adj⟩ := Nat.find_spec hex0
  have ha0_min : ∀ (j : Nat) (_ : 2 ≤ j) (_ : j < a0), ¬ G.Adj (p[0]'(by omega)) (p[j]'(by omega)) :=
    fun j hj2 hja hadj => Nat.find_min hex0 hja ⟨hj2, by omega, hadj⟩
  have hnot_init : testEdge initF 0 a0 = false := by
    cases hte : testEdge initF 0 a0
    · rfl
    · exact absurd ha0_adj (hforb_p 0 a0 (by omega) ha0_L hte)
  obtain ⟨t, ht_ok⟩ := hbranches a0 ha0_2 ha0_L hnot_init
  have hprev_forb : ∀ n acc, n ≤ a0 →
      (∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) → testEdge acc u v = true →
        ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega))) →
      ∀ u v, (hu : u < cfg.L) → (hv : v < cfg.L) →
        testEdge ((List.range n).foldl (fun a j => if 2 ≤ j then addEdge a 0 j else a) acc) u v = true →
        ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega)) := by
    intro n
    induction n with
    | zero => intro acc _ hf u v hu hv hte; exact hf u v hu hv hte
    | succ k ih =>
      intro acc hk hf u v hu hv hte
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hte
      split at hte
      · rename_i hk2
        rw [testEdge_addEdge _ 0 k u v (by omega) (by omega) (by omega) (by omega)] at hte
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
        rcases hte with (h1 | ⟨hu0, hvk⟩) | ⟨huk, hv0⟩
        · exact ih acc (by omega) hf u v hu hv h1
        · subst hu0; subst hvk; exact ha0_min v hk2 (by omega)
        · subst huk; subst hv0; exact fun h => ha0_min u hk2 (by omega) h.symm
      · exact ih acc (by omega) hf u v hu hv hte
  have hst0 := initPathM_valid hL2 hL19 hpL hham hC (forbM := _) (hprev_forb a0 initF le_rfl hforb_p)
  have hnew0 : testEdge (initPathM cfg.L) 0 a0 = false := by
    unfold initPathM
    cases h1 : testEdge (pathAdjM (cfg.L - 1) 0) 0 a0
    · rfl
    · exfalso; have := (testEdge_pathAdjM (cfg.L - 1) 0 a0 (by omega) (by omega) (by omega)).mp h1; omega
  have hst1 := validState_addEdge hst0 (by omega : 0 < cfg.L) ha0_L (by omega) hnew0 ha0_adj
  exact checkTreeS_sound mh t 1 _ _ hst1 ht_ok
end Soundness
end H1PTree

open H1Base H1Vdp H1DomPath H1Short H1Len8_11 H1PTree
namespace H1CertsData
private abbrev Cks := List (Nat × Nat)
private abbrev SymOk (cfg : PTreeCfg) (F a : Nat) (c : List (Nat × Nat)) : Prop :=
  checkTreeS cfg 1 (addEdge (initPathM cfg.L) 0 a) (addSymForb cfg.L a ((List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) F)) (parseTreeS c) = true
private abbrev TipOk (cfg : PTreeCfg) (F a : Nat) (c : List (Nat × Nat)) : Prop :=
  checkTreeS cfg 1 (addEdge (initPathM cfg.L) 0 a) ((List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) F) (parseTreeS c) = true
def cfg_no11 : PTreeCfg := { L := 11, C := 5, targetEnd := 11, kDom := 0, hasDom := false, mode := 0, reqY := 11 }
def initF_no11 : Nat := addEdge 0 0 10
private def c61 : Cks := [(150, 0xc41410040810010810061401010030810010810062001010030810010810061c16810040400810c52016c10040400810c51c21010030810010810061816410040400810c52016410040400810c51c16810040400810c5183101003081001081006144101003081001081006106000006), (150, 0x1451002170815c10060400810401450c41810050810010810061801410040810010810062001410040810010810061c16810050400810c52016c10050400810c51c21410040810010810061817010050400810c52016c10050400810c51c16810050400810c5183141004081001081006), (150, 0x400810401450c42010070810010810062001c10060810010810062002590815470801c10020410051450561c20580401c10020410051440075c20570401c1002041005143107040182040042040187006040142040042040188006040142040042040187009602055182006040081040), (150, 0x6090816010090400810401451015c10090400810c51c15c10090400810c51815c10090400810c51432410081570801020400430401831490402020400420401890096820552020080400810401451815880816410080400810401451415c80816010080400810401451001970815c1008), (47, 0x810010410061c15890816810090400810401451815c9081641009040081040145141)]
set_option maxRecDepth 50000 in
private theorem o56 : SymOk cfg_no11 initF_no11 2 c61 := by rfl
private def c60 : Cks := [(150, 0x1410030431450da0401c95430c01020001860590402410030431490590402010030431480551c20070400c10c51c36410062550c30040800061416010080400c10c52016010070400c10c51c01950801810030431460c62550c40096010050800061040c10020410060450c1002041006), (150, 0x4314809a0401d80401420001860590402010030431480086020070400c10c51c26580802590401820001850c30400810401840552420090400c10c52416c10060400c10c51816c10050400c10c51436c10082550c30040800061c16810090400c10c524154808020100304314805a040), (150, 0x61816410090400c10c52416c10590400c10c51026c10086410060800061c158808020100304314800310205a0400c10c510269908025a0401c200018608304008104018505804024100304314905b04018100304314609b040218040142000187058040241003043149058040201003), (57, 0xc10020410061c16c10050400c10c51400c40816c100304314409b6820096c10080800061c10c1002041)]
set_option maxRecDepth 50000 in
private theorem o54 : SymOk cfg_no11 initF_no11 3 c60 := by rfl
private def c54 : Cks := [(150, 0x40400051460052560c15440816410040400051450840400c104018200854205a0415410040400051460052150c16410550401010001451401150802010040431480055420070401010c51c01950801810040431460d6542009256103005080006083101003041006044101003041006), (59, 0x10100304100618021908020100404314805a642009681007080006181101003041006140256081544081681)]
set_option maxRecDepth 50000 in
private theorem o59 : SymOk cfg_no11 initF_no11 4 c54 := by rfl
private def c34 : Cks := [(124, 0x50401010401830575820085820561420050400051430450401010401820550401410000c52415410050400031480895c20041d50800895c50c0003007542183056542007542056040141000145082141004041006043141004041006)]
set_option maxRecDepth 50000 in
private theorem o58 : SymOk cfg_no11 initF_no11 5 c34 := by rfl
private def c43 : Cks := [(150, 0x815460802010060410051440561820570402010060410051430571820560402010060410051420045420550402010060410051411000401880086020061c20551820060410051440061c20561820570401810401450c01960815c60815810060410051420c61c20010410061c3000006), (82, 0x96020551820090401810401451015860815c10090401810401450c15c60815810090401810401450801950815410090401810401450440010062401d8)]
set_option maxRecDepth 50000 in
private theorem o55 : SymOk cfg_no11 initF_no11 6 c43 := by rfl
private def c41 : Cks := [(119, 0x15c70815c10090401c10401450c16070815810090401c10401450815410090401c10c50c10d50800810401810c00401890072020571c20570401c10401450c0156081607081581007041005142087202001041006202000006)]
set_option maxRecDepth 50000 in
private theorem o37 : SymOk cfg_no11 initF_no11 7 c41 := by rfl
private def c44 : Cks := [(27, 0x209080041040182048242001041006241000006)]
set_option maxRecDepth 50000 in
private theorem o34 : SymOk cfg_no11 initF_no11 8 c44 := by rfl
private def c51 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o45 : SymOk cfg_no11 initF_no11 9 c51 := by rfl
set_option maxRecDepth 50000 in
lemma all_no11 (a : Nat) (ha2 : 2 ≤ a) (haL : a + 1 < 11) (hf : testEdge initF_no11 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_no11
    checkTreeS cfg_no11 1 (addEdge (initPathM 11) 0 a) (addSymForb 11 a prevF) t = true := by
  have haU : a < 10 := by omega
  interval_cases a
  · exact ⟨parseTreeS c61, o56⟩
  · exact ⟨parseTreeS c60, o54⟩
  · exact ⟨parseTreeS c54, o59⟩
  · exact ⟨parseTreeS c34, o58⟩
  · exact ⟨parseTreeS c43, o55⟩
  · exact ⟨parseTreeS c41, o37⟩
  · exact ⟨parseTreeS c44, o34⟩
  · exact ⟨parseTreeS c51, o45⟩
def cfg_no14 : PTreeCfg := { L := 14, C := 6, targetEnd := 14, kDom := 0, hasDom := false, mode := 0, reqY := 14 }
def initF_no14 : Nat := addEdge 0 0 13
private def c42 : Cks := [(150, 0x404314b05b04164100404314a05b04164100404314911b0820086420801820020461c02c208168100404314b00a08205a0401010c528024208168100404314905a64205a0401010c520469908300c6820801c2002046186101003081001081006147101003081001081006109000006), (150, 0x18a05d04164100404314c05d04164100404314b05d04164100404314805d04164100404314711d08200a6420801820020462417010590401010c53017010590401010c52c17010590401010c52817010590401010c51c470208025908200608008118805b04164100404314c05b041641), (150, 0x80800811871440400c204004204018605f04164100404314a05f04164100404314905f04164100404314805f04164100404314711f08200c6420801820020462c17810590401010c53017810590401010c52417810590401010c52017810590401010c51c47820802d9082006080081), (150, 0x404314511d08200a6820801c200204624170105a0401010c530170105a0401010c52c170105a0401010c528170105a0401010c514470208025a08200708008118800b08205b0401010c52c02820816c100404314a05b68205b0401010c52416da0816c100404314511b6820c031b082), (150, 0x14905f04168100404314805f04168100404314511f08200c6820801c20020462c178105a0401010c530178105a0401010c524178105a0401010c520178105a0401010c51447820802da08200708008118a05d04168100404314c05d04168100404314b05d04168100404314805d041681), (150, 0xc52c174105b0401010c518174105b0401010c514474208029b08200808008118900b08205c0401010c52c171b08170100404314a00608205c0401010c518171b08170100404314511c6c20c031c0820090800811881040400c204004204018705f04168100404314a05f041681004043), (150, 0x7c105b0401010c52817c105b0401010c52417c105b0401010c51817c105b0401010c51447c208031b08200808008118b05e0416c100404314c05e0416c100404314905e0416c100404314605e0416c100404314511e08200b6c208020200204628174105b0401010c530174105b040101), (150, 0x5e04170100404314c05e04170100404314705e04170100404314605e04170100404314511e08200b70208024200204628175c08174100404314b00708205d0401010c51c018208174100404314605d70205d0401010c514475c08300c742080282002046243101003081001081006201), (150, 0x2c020208178100404314800708205e0401010c51c018208178100404314605e74205e0401010c514479d08300c7820802c20020462821010030810010810062417c105c0401010c52817c105c0401010c51c17c105c0401010c51817c105c0401010c51447c208031c08200908008118b), (150, 0x1410c52047c729514500c6820801d70820040c00811861850401020400420401831c50401020400420401850040400c204004204018b0040400c204004204018a05f04174100404314805f04174100404314705f04174100404314605f04174100404314511f08200c742080282002046), (150, 0x14711c0820097ca5451001970820040c008118800c08205b0401410c53002c20816c100504314b00a08205b0401410c52803170816c100504314911b0820087ca5451001970820040c008118700b08205a0401410c52c028208168100504314a00908205a0401410c524025708305a040), (150, 0x11e08200b7ca5451001970820040c008118a00c08205d0401410c530031708174100504314b00808205d0401410c52001c208174100504314711d08200a7ca5451001970820040c008118900c08205c0401410c53002c208170100504314b00c5c205c0401410c52801c2081701005043), (150, 0x808008118714504010204004204018600a08205f0401410c52802420817c100504314900808205f0401410c52001c20817c100504314711f08200c7ca5451001970820040c008118b00c5c205e0401410c530024208178100504314900808205e0401410c52001c2081781005043147), (150, 0x4314411d08200a6820801c200204624170105a0401410c530170105a0401410c52c170105a0401410c528010208170105a04314411c0820096820801c20020462002c20816c100504314b00a08205b0401410c52816da0816c100504314905b68200408205b04314411b6820c031b082), (150, 0x5a0401410c52001020817c105a04314411f08200c6820801c20020462c178105a0401410c530178105a0401410c524178105a0401410c520010208178105a04314411e08200b6820801c200204628174105a0401410c530174105a0401410c52c174105a0401410c520010208174105a), (150, 0x6c100504314600408205d0416c10c510474208029b08200808008118900b08205c0401410c52c171b08170100504314a05c6c205c0401410c518171b0801020817010c510471b08300c7020802420020462041410040810010810061c17c105a0401410c52817c105a0401410c52417c1), (150, 0x14a05f0416c100504314905f0416c100504314600408205f0416c10c51047c208031b08200808008118b05e0416c100504314c05e0416c100504314905e0416c100504314600408205e0416c10c51047820802db08200808008118a05d0416c100504314c05d0416c100504314b05d041), (150, 0x30178105c0401410c51c178105c0401410c518010208178105c04314411e08200b70208024200204628175c08174100504314b00708205d0401410c51c175c08174100504314605d70200408205d04314411d7020c031d08200a0800811890c504010204004204018805f0416c1005043), (150, 0x2001c208178100504314705e74205e0401410c518179d0801020817810c510479d08300c7820802c20020462821410040810010810062417c105c0401410c52817c105c0401410c51c17c105c0401410c51801020817c105c04314411f08200c7020802420020462c178105c0401410c5), (150, 0x20508100d7ca5861001df5860c01570820041000811831c604014204004204018600504010204004204018b00504010204004204018a05f04174100504314805f04174100504314705f04174100504314600408205f0417410c51047c208031d08200a08008118b00808205e0401410c5), (150, 0xc60205518205c0401810020451480063180c15460816c10060400811451c51810050810010810061002d70803020815c100604100514c00b5c200b0820570401810401452c02d70802820815c100604100514a00b5c2009082057040181040145240257083008082057040181040145), (150, 0x20462402c208170100604314b05c6c205c0401810c528171b0801420817010c514010208170100604314411c6c20c031c08200908008118810604014204004204018700c60205518205f04018100204514b00c60205518205e04018100204514a00c60205518205d040181002045149), (150, 0x604314411f08200c6c20802020020462c178105b0401810c530178105b0401810c524014208178105b04314505e0416c100604314411e08200b6c208020200204628174105b0401810c530174105b0401810c52c014208174105b04314505d0416c100604314411d08200a6c2080202), (150, 0x1810c51047820802dc08200908008118a05d70205d0401810c52c175c08174100604314705d70200508205d04314500408205d0401810c510475c08300c7420802820020462431810050810010810062017c105b0401810c52817c105b0401810c52401420817c105b04314505f0416c1), (150, 0x78100604314411e7420c031e08200b08008118a08604014204004204018905f04170100604314a05f04170100604314700508205f0417010c51417c105c0401810c51047c208031c08200908008118b05e04170100604314c05e04170100604314700508205e0417010c514178105c040), (150, 0x60810010810061c01810050810010810062c01810050810010810062817c105d0401810c52017c105d0401810c51c01420817c105d04314505f04174100604314411f08200c7420802820020462c020208178100604314805e74205e0401810c51c179d0801420817810c5140102081), (150, 0x802c20815c100704100514b00a5c200a0820570401c10401452802170830090820570401c10401452417c10570401c10c52c17810570401c10c52817410570401c10c52417010570401c10c52041c100614208010204018514204035f2971c40087d71c30065c20801040020460c71c1), (150, 0x1452041c10060810010810061415870817c10580401c100204514b0561c205e0416010070400811452815870817410580401c10020451490561c205c0416010070400811452016580802d80815870801c100204514514704018204004204018400a5c200c0820570401c1040145300297), (150, 0x5d70200608205d04314600508205d0401c10c514010208174100704314411d7020c031d08200a0800811890c704018204004204018800c6420551c205f0401c100204514b00c6420551c205e0401c100204514a00c6420551c205d0401c10020451490053190c1547081701007040081), (150, 0x810062417c105c0401c10c52801820817c105c04314605f04170100704314505f04170100704314411f08200c7020802420020462c178105c0401c10c530018208178105c04314605e04170100704314505e04170100704314411e08200b70208024200204628175c08174100704314b), (150, 0x4018a05f04174100704314800608205f0417410c51817c105d0401c10c51417c105d0401c10c51047c208031d08200a08008118b05e74205e0401c10c520179d0801820817810c518014208178100704314500408205e0401c10c510479d08300c7820802c20020462821c1006081001), (150, 0x401453002570802c20815c100804100514b0075c20c02820815c100804100514a0095c20060820570402010401451803170830095c205704020104014514508100d7ca60810025f6080c01d70820041000811831c80401c204004204018800704018204004204018b007040182040042), (150, 0x2020080400811451842010070810010810061415c80817c105804020100204514b05720205e0416010080400811452815c808174105804020100204514900a60205720205804020100204514600a6020572020590402010020451451480401c20400420401840095c200c082057040201), (150, 0x4004204018900c68205520205f04020100204514b00c68205520205e04020100204514a00431a0c15480817410080400811452432010070810010810061815880817c105904020100204514b05620205e04164100804008114528158808174105904020100204514905a64200b642056), (150, 0x10810062801c20817c105d04314705f04174100804314605f04174100804314505f04174100804314411f08200c7420802820020462c179d0801c20817810c51c018208178100804314600508205e0402010c514010208178100804314411e7420c031e08200b08008118a0880401c2), (150, 0x904100514c0065c20c02c20815c100904100514b0085c20070820570402410401451c02170801820815c100904100514600c5c20c02170815c100904100514514204035f29924400a7d92430085c20801040020460c72410080810010810062402010070810010810062c0201007081), (150, 0x24205a04024100204514610904020204004204018505824205f0416010090400811452c160908178105804024100204514a05824205524205804024100204514705824205a0416010090400811451802580816090816410090400811451452410080810010810061002170803020815c1), (150, 0x2410080810010810061c15890817c105a04024100204514b05624205e0416810090400811452816da0802da0815890802410020451470c904020204004204018605724205f0416410090400811452c15c908178105904024100204514a00a64205724205904024100204514700a642057), (150, 0x5c20060820570402810401451803170830075c205704028104014514508100d7ca68a1002df68a0c02570820041000811831ca04024204004204018a00904020204004204018b00904020204004204018a00c6c205524205f04024100204514b00331b0c1549081781009040081145282), (150, 0x204514600860205928205904028100204514514a04024204004204018400c0820570402810c52016c10570402810c51c16810570402810c51816410570402810c51443020802ca0402455c20c010304018c0075c20080820570402810401452001d70801c20815c100a041005147007), (150, 0x204514b05828205528205904028100204514805828205b04164100a0400811451c025908160a08168100a04008114518428100908100108100614164a0817c105804028100204514b05928205528205804028100204514805628205b04160100a0400811451c164a081681058040281), (150, 0x24204004204018805628205f0416c100a0400811452c171b0802db08158a08028100204514808a04024204004204018705728205f04168100a0400811452c029a0815ca08168100a04008114520029a0815ca0816c100a0400811451c328100908100108100618160a0817c1059040281), (150, 0xc5c20c01970815c100b04100514514204035f29b2c400c7db2c300a5c20801040020460c72c100a0810010810062c02810090810010810062c01c20817c100a04314700608205f0402810c51801420817c100a04314500408205f0402810c51047c208031c08200908008118b04a040), (150, 0x1480572c205b04160100b0400811451c168b0816810580402c100204514600760205a2c20590402c100204514514b0402820400420401840065c20090820570402c10401452401970802020815c100b0410051480065c20070820570402c10401451c01970801820815c100b041005146), (150, 0x400811451c32c100a08100108100618164b08154b08164100b04008114524158b0817010590402c10020451480592c205b04164100b0400811451c021908164b08168100b0400811451842c100a08100108100614168b08154b08160100b04008114524158b0817010580402c1002045), (150, 0x2c200408200b04314411d7020c031d08200a08008118904b04028204004204018800a6c20572c205b0402c100204514900a6c20572c205c0402c100204514808b0402820400420401870582c20552c205a0402c10020451490582c205c04168100b04008114520025a08160b0816c100b), (150, 0x590415c100c0431490590415c100c0431480590415c100c04314711f70c0c02d90820065c208010300204614630100b15708010204004304018320c0402c204004204018c00b04028204004204018900b70200708200b0431470562c200608200b0431460562c200508200b043145056), (150, 0x820570403010c51c01820815c100c0431460553020570403010c51447820802c21c354c1402570820040c008118a05630205d0415c100c0400811452415cc08170105704030100204514805830205b0415c100c0400811451c164c0816810570403010020451460590415c100c04314a), (150, 0x1c430100b1d908018204004304018505b30205530205804030100204514a05630205d04160100c0400811452415cc08170105804030100204514805830205b04160100c0400811451c16cc08168105804030100204514614c0402c66020050810010c10061002020815c100c043148007), (150, 0x8154c08168100c04008114528158c08174105a04030100204514905930205c04168100c04008114520330100b21a0801c204004304018605a30205530205904030100204514a05630205d04164100c0400811452415cc08170105904030100204514805a30205b04164100c040081145), (150, 0x2401c208170100c04314700608205c0403010c518014208170100c04314500408205c0403010c51047820802dc08200908008118a04c0402ca7020090810010c100620160c08154c0816c100c04008114528160c08174105b04030100204514908c0402c96c20080810010c10061c164c), (28, 0x204004104018a00c0402cb74200a0810010c1006)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o60 : SymOk cfg_no14 initF_no14 2 c42 := by rfl
private def c55 : Cks := [(150, 0x816010080400c114520024c5430085420580401c100304514700954200b0c200604314b00954200a0c200604314a0095420090c20060431490075430c02030801810c520424c54300c2550801d80c20050c00c11861893150c400c6010050800061070c10020410060480c1002041006), (150, 0x20c02150861c66410063150c300408000614024308160100b0431490080c20580402c10c52001c308160100b0431470045420580402c10c51841150803185430c02980c20050c00c118b0093150c015508160100a0400c114528024c5430065420580402410030451490093150c01d5), (150, 0x64308018c5420040c00c118c0045420592c20590402c100304514b00554205828205904028100304514a0065420572420590402410030451490075420562020590402010030451480551c20070400c10c53015470801c100304314b0551c20070400c10c52833190801885470c0108542), (150, 0x2c308168100504314b00a0c205a0401410c52802430816810050431490075430c16810050431481072950c031a0c20073150801030030461466810073150c300408000618028308164100c04314a0090c20590403010c524020308164100c04314805a3020590403010c51c45d50c300b), (150, 0x816c100504314911b0c200829508018c5420040c00c118519b04020c5430c010200018700c54205930205a04030100304514c0045420582c205a0402c100304514b00554205728205a04028100304514a00654205624205a04024100304514900c5420075420552020080400c1145200), (150, 0x10200018800c54205830205b04030100304514c0045420572c205b0402c100304514b00554205628205b04028100304514a00c5420065420552420090400c114524018954300c54205b04018100304514600c0c205b0401410c53002c30816c100504314b00a0c205b0401410c5280295), (150, 0x4514b00c54200554205528200a0400c114528014854300c54205c0401c100304514700c54200954205c04018100304514600c0c205c0401410c53002c308170100504314b00a54205c0401410c52801c308170100504314711c0c200929508018c5420040c00c118519c04024c5430c0), (150, 0x4514700c54200954205d04018100304514600c0c205d0401410c530029508174100504314b0080c205d0401410c52001c308174100504314711d0c200a29508018c5420040c00c118519d04028c5430c010200018900c54205730205c04030100304514c0045420562c205c0402c1003), (150, 0x7810050431490080c205e0401410c52001c308178100504314711e0c200b29508018c5420040c00c118519e0402cc5430c010200018a00c54205630205d04030100304514c00c5420045420552c200b0400c11452c010754300c54205d04020100304514800c54200854205d0401c1003), (150, 0x3020060c200c0431460553020050c200c04314511e0c200b1c50d53050093150801030030463000c654300c54205e04024100304514900c54200754205e04020100304514800c54200854205e0401c100304514700c54200954205e04018100304514600a54205e0401410c5300243081), (150, 0x8164100b0400c11452c165808021808164100a0400c11452816580802580816410090400c11452416580802980816410080400c11452017961c305960200b6020070400c11451c56580803190401820001851830400810401840553020080c200c0431480553020070c200c043147055), (150, 0x79518305b04018100304514615b04021804014200018705e6cc0c168105804030100304514c00760205a04160100b0400c11452c021808168105804028100304514a00960205a0416010090400c114524179720300a60205804020100304514815a0401d804014200018605e68b0c01d8), (150, 0x5804028100304514a05e5870c17010580401c100304514705e5460c03180817010060400c114518570100960100508000620160c0816c105804030100304514c0572c205b04160100b0400c11452c158a0816c105804028100304514a0096020552420580402410030451490063180c1), (150, 0x4030100304514c0076020552c20580402c100304514b05e5c80c174105804020100304514800b60205d0416010070400c11451c179518300c60205d04018100304514615d04029804014200018905730205c04160100c0400c114530158b0817010580402c100304514b008602055282), (150, 0x18415a64200c6810070800061850c100204100614179b30305530205804030100304514c05e6090c178105804024100304514900a60205e0416010080400c11452002d80817810580401c100304514705e5460c03180817810060400c114518578100b60100508000628158c081741058), (150, 0x8164b08168100b0400c11452c025908160a08168100a0400c11452802990815c90816810090400c11452416990802d908158808020100304514800310200b0c205a04314b00310200a0c205a04314a0031020090c205a04314905a64200310205a04314811a6430c031a0c20070800c1), (150, 0x304514c0592c205b04164100b0400c11452c160a0816c105904028100304514a00a64205724205904024100304514900c0c205b0416410c53002c30816c105904314b00a0c205b0416410c52800c40816c105904314911b0c20086430801820030461056c10086410060800061c0219), (150, 0x4164100b0400c11452c160a08154a08164100a0400c114528014c6430551c205c0401c100304514700c0c205c0416410c53002c308170105904314b00310205c0416410c52800c408170105904314711c0c200964308018200304610570100964100608000620168c0816c1059040301), (150, 0x1452c158808174105904020100304514800c6420551c205d0401c100304514700c0c205d0416410c53000c408174105904314b0080c205d0416410c52000c408174105904314711d0c200a64308018200304610574100a6410060800062415cc08170105904030100304514c0562c205c), (150, 0x6410080400c11452003190815470817810070400c11451c00c408178105904314c0090c205e0416410c524020308178105904314800310205e0416410c51c47830802d90c20060800c118415e0402d904018200018a05630205d04164100c0400c114530164b08154b08164100b0400c1), (150, 0xc118500310200b0c205b04314b00310200a0c205b04314a05b68200310205b04314905b68200310205b04314511b6830c031b0c20080800c118415b68200c6c10080800061c40c100204100618168c08154c08164100c0400c11453015c908178105904024100304514905620205e041), (150, 0x1c200304610570100968100708000620025a08160b0816c100b0400c11452c029a0815ca0816c100a0400c11452816da0802da08158908024100304514900b0c205b0401410c52c02830816c100504314a05b68205b0401410c52400c40c305b68205b04314411b6830c031b0c2008080), (150, 0x2c029a0815ca08168100a0400c114528170105a0401410c530170105a0401410c52c170105a0401410c52800c40c305c0416810c510470308025a0c20070800c118500c0c205c0416810c53002c308170105a04314b00310205c0416810c52800c408170105a04314511c0c2009683080), (150, 0xc40c305d0416810c510474308029a0c20070800c118500c0c205d0416810c53000c408174105a04314b00310205d0416810c52000c408174105a04314511d0c200a6830801c200304610574100a68100708000624164c08170105a04030100304514c0582c205c04168100b0400c1145), (150, 0x5e0416810c52000c408178105a04314511e0c200b6830801c200304610578100b68100708000628158c08174105a04030100304514c0582c20552c205a0402c100304514b00431a0c15480817410080400c114520174105a0401410c530174105a0401410c52c174105a0401410c5200), (150, 0x30205a04030100304514c05624205e0416810090400c114524031a0815480817810080400c114520178105a0401410c530178105a0401410c524178105a0401410c52000c40c305e0416810c51047830802da0c20070800c118500310205e0416810c530024308178105a043149003102), (150, 0x71b0817010050431460031030c171b0817010c510471b0c300c7030802420030461400c40802c30817010c52c171b0800c40817010c52800c40801830817010c518171b0800c40817010c514471b0c300c70308024200304610571b08031c0402420001880c3040081040187059302055), (150, 0xa6c100808000624029b0815cb08170100b0400c11452c171b0802db08158a08028100304514a00b0c205c0401810c52c171b08170100604314a05c6c20050c205c04314505c6c205c0401810c510471b0c300c7030802420030461802c308170100504314b05c6c205c0401410c5281), (150, 0x6c308020200304618174105b0401410c530174105b0401410c52c174105b0401410c51800c40c305d0416c10c510474308029b0c20080800c118500c0c205d0416c10c53000c408174105b04314b0060c205d0416c10c51800c408174105b04314511d0c200a6c3080202003046105741), (150, 0x18308178105b04314600310205e0416c10c51447830802db0c20080800c118415e0402db04020200018a05830205d0416c100c0400c114530029b0815cb0816c100b0400c11452c174105b0401810c530174105b0401810c52c014308174105b04314505d0416c100604314411d0c200a), (150, 0x14c05e0416c10060431490050c205e0416c10c514178105b0401810c51047830802db0c20080800c118605e0416c100504314c05e0416c100504314905e0416c10050431460031030c178105b04314411e0c200b6c30802020030461400c408178105b04314c00310205e0416c10c5240), (150, 0x5d70200310205d04314b0031020070c205d0431470031020060c205d04314605d70200310205d04314511d7030c031d0c200a0800c118415d70200c74100a0800062420c100204100620160c08154c0816c100c0400c11453000cc6c305524205e04024100304514905e0416c1006043), (150, 0x2820030461c175c08174100604314b05d70205d0401810c51c175c0801430817410c514175c08174100604314411d7030c031d0c200a0800c118605d70205d0401410c52c01c308174100504314705d70205d0401410c51800c40c305d70205d04314411d7030c031d0c200a0800c1185), (150, 0x402dc04024200018a00b7020070c200b0431470562c20060c200b0431460562c20050c200b04314500b7020562c200b04314411d7030c031d0c200a0800c118b05d70205d0401c10c52c175c0801830817410c518014308174100704314505d70205d0401c10c510475c0c300c743080), (150, 0x2dc0c20090800c118605e04170100504314c05e04170100504314705e0417010050431460031030c178105c04314411e0c200b7030802420030461400c408178105c04314c0070c205e0417010c51c018308178105c04314600310205e0417010c51447830802dc0c20090800c118415e), (150, 0x5730205c0403010c51047830802dc0c20090800c118c05e04170100704314c0060c205e0417010c518178105c0401c10c514178105c0401c10c51047830802dc0c20090800c118705e04170100604314c05e0417010060431470050c205e0417010c514178105c0401810c5104783080), (150, 0x31e0c200b0800c11850031020080c205e0431480031020070c205e0431470031020060c205e04314605e74200310205e04314511e7430c031e0c200b0800c118415e74200c78100b0800062810c10020410062401c308170100c0431470060c205c0403010c518014308170100c043145), (150, 0x10479d0c300c7830802c20030461c020308178100604314805e74205e0401810c51c179d0801430817810c514179d08178100604314411e7430c031e0c200b0800c11860080c205e0401410c52001c308178100504314705e74205e0401410c51800c40c305e74205e04314411e7430c0), (133, 0xc100204100628179d0801c30817810c51c01830817810080431460050c205e0402010c514179d08178100804314411e7430c031e0c200b0800c118805e74205e0401c10c520179d0801830817810c518014308178100704314505e74205e0401c10c5)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o40 : SymOk cfg_no14 initF_no14 3 c55 := by rfl
private def c33 : Cks := [(150, 0x801d508020100404514805654200b5420085420070401011451c02550802c40801810c52c02550802840801810c52802550802440801810c52415950802040801810c520459510300c2960801cc5820050c010118619654200c316103005080006086101003041006047101003041006), (150, 0x1011451c520c58410031904018200018500454200910200b04314900454200810200b04314800454200710200b04314700454200610200b04314610558200c65610300a3160801430040462c15950802d508015508028100404514a05654200b5420065420090401011452415950802d5), (150, 0x14528158908168105504024100404514900754205520205504020100404514815a0401cc5840c014200018600454205904154100b0401011452c015508164105504028100404514a0065420590415410090401011452401d50816410550402010040451480082d50c0215081541007040), (150, 0x14c0572c205b04154100b0401011452c158a0816c105504028100404514a0065420552420550402410040451490062550c16c105504018100404514615b04020c5840c014200018705930205a04154100c04010114530160b0816810550402c100404514b05728205a04154100a040101), (150, 0x10114518574100a3161030050800062415cc08170105504030100404514c0562c205c04154100b0401011452c015508154a08154100a0401011452802d50817010550401c100404514700954205c04154100604010114518570100931610300508000620160c0816c1055040301004045), (150, 0x51480083160c02151030551020590400051471483160c031910200654408004300404614510100304100608158c08174105504030100404514c0045420552c20550402c100404514b00b54205d0415410080401011452002150817410550401c100404514700954205d041541006040), (150, 0x6810001452803160815440802440816810001452401d510300c58205510205a04000514815a1020073160801551020010c01011860045440c15440802c40816410001452c015510305510200a10205904000514a0065440c15440802440816410001452401d5103055102008102059040), (150, 0xb10205b04000514b00c58205510200a10205b04000514a0552440c03160815440816c10001452401895441015440801840816c10001451856c408020c5820055440800430040461c03160815440803040816810001453003160815440802c40816810001452c0316081544080284081), (150, 0x58205510200c10205c04000514c00c58205510200b10205c04000514b0552840c03160815440817010001452803160815440801c40817010001451c025510305510200610205c04000514615c1020093160801551020010c010118800c58205510200c10205b04000514c00c582055102), (150, 0x69908031a0401c20001861040400c104018500c58205510200c10205d04000514c0552c40c03160815440817410001452c03160815440802040817410001452003160815440801c40817410001451c025510305510200610205d04000514615d10200a3160801551020010c010118900c), (150, 0x590402c100404514b00964205b04164100a04010114528175724300a64205904024100404514911b04021904018200018705d64b0c021908168100b0401011452c169908025908168100a04010114528169908029908168100904010114524175620305a64200b642008040101145204), (150, 0x3190817410070401011451c474100a6410060800062415cc08170105904030100404514c0562c205c04164100b0401011452c025908154a08164100a04010114528014c64305d5470c17010070401011451c470100964100608000620175a30305b04164100c0401011453002190816c1), (150, 0x414200a10205b04314a05b68200414205b04314905b68200210205b04314111b6840c031b10200808010118511b68200c6c10080800061c310100304100618158c08174105904030100404514c0086420552c20590402c100404514b05d5880c174105904020100404514805d5470c0), (150, 0x6810c53002c408170105a04314b00414205c0416810c528008408170105a04314111c1020096840801c200404614470100968100708000620025a08160b0816c100b0401011452c029a0815ca0816c100a0401011452816da0802da08158908024100404514900414200b10205b04314b), (150, 0x20030408174105a04314c00414205d0416810c52c010508174105a04314800210205d0416810c504474408029a10200708010118511d04029a0401c200018905930205c04168100c04010114530160b08170105a0402c100404514b00a68205728205a04028100404514a00c10205c041), (150, 0x5c04314b05c6c200414205c04314a05c6c200414205c04314605c6c200210205c04314111c6c40c031c10200908010118511c6c200c7010090800062021010030410061c158c08174105a04030100404514c0582c20552c205a0402c100404514b00431a0c1548081741008040101145), (150, 0x10200a6c408020200404614474100a6c100808000624029b0815cb08170100b0401011452c171b0802db08158a08028100404514a00b10205c0401810c52c171b08170100604314a0041440c171b0817010c514008408170100604314111c6c40c031c10200908010118600414200b102), (150, 0xc04010114530029b0815cb0816c100b0401011452c174105b0401810c530174105b0401810c52c010510305d0416c10c514174105b0401810c504474408029b10200808010118600c10205d0416c10c530010508174105b04314b00414205d0416c10c518008408174105b04314111d), (150, 0x5d70205d04314500210205d0401810c504475c10300c74408028200404618175c0801050817410c52c01050801c40817410c51c175c0801050817410c518175c0800840817410c504475c10300c74408028200404614475c08031d0402820001890440400c104018805830205d0416c1), (150, 0x14600b7020562c200b0431450562c200210200b04314111d7040c031d10200a08010118b05d70205d0401c10c52c175c0801840817410c518175c08174100704314500210205d0401c10c504475c10300c7440802820040461c175c08174100604314b05d70205d0401810c51c0105103), (36, 0x40400c104018900b70200710200b0431470562c200610200b043)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o57 : SymOk cfg_no14 initF_no14 4 c33 := by rfl
private def c40 : Cks := [(150, 0x8c5c50c000300a54218300a5420045420560402c100504514b00a54200554205604028100504514a00a54200654205604024100504514900a5420075420560402010050451480565420085420560401c100504514715654200c317143006080006085141004041006046141004041006), (150, 0xc00843171440000c010a54318a0550401410000c530154100504000314b0550401410000c52830cc5c30040ca5430020cc5c51000030032950c624154100504000314c0550401410000c52c154100504000314a0c23170c01022950c00823171440000c008a54318814c5c2004295080), (150, 0x1410000c52015410050400031470c63170c01062950c00863171440000c018a54318c0550401410000c53015410050400031480550401410000c51c314c5c300414a54300214c5c51000030052950c62c154100504000314c0550401410000c52c15410050400031470c43170c0104295), (150, 0x4514a00654205524205504024100504514911b04020c5c50c018200018700454205a04154100b0401411452c015508168105504028100504514a00654205a0415410090401411452401ca54300754205504020100504514810731714400c681007080006181541005040003149055040), (150, 0x60815cc08170105504030100504514c0562c205c04154100b0401411452c015508154a08154100a04014114528014854305c0415410070401411451c470100931714300608000620160c0816c105504030100504514c0572c205b04154100b0401411452c158a0816c1055040281005), (150, 0x4514815a0401c100018605758200b58205614200b1420001452c15d60802d608158508028508000514a05758200b5820561420091420001452415d60802d60815850802050800051480085450c15d60815850801c50800051471565450c030c5c20065850800430050460c4141004041), (150, 0x4014114528154908158508158100904014114524018a58305614205b04158100504514615b04020100018705614205a04158100c0401411453015850816810560402c100504514b05614205a04158100a040141145281585081681056040241005045149008582056142056040201005), (150, 0x5604030100504514c05614205c04158100b0401411452c154a08158508158100a0401411452815850817010560401c100504514700a58205614205c04158100504514615c04024100018805614205b04158100c0401411453015850816c10560402c100504514b05614205b04158100a), (150, 0x816c100504514615b04020100018705c64c0c154508168100c04014114530019708154508168100b0401411452c01d708154508168100a0401411452802170815450816810090401411452417152030095c20551420080401411452056810070400061831410040410060c1585081701), (150, 0x14114528014a5c305514205c0401c100504514700b5c200518205514205c04014114518570100904000620160c0815450816c100c0401411453015cb0815450816c100b0401411452c158a0815450816c100a0401411452802170815490815450802410050451490062d70c0146081545), (150, 0x1c200018805c60b0c025a0816c100b0401411452c16da08029a0816c100a04014114528171624305b68200b6820090401411452436da08031b04020200018708504010104018605730205514205c04030100504514c0562c205514205c0402c100504514b0075c205528205514200a040), (150, 0x801460817010c52801460800850817010c508171b0800c50817010c504471b14300c70508024200504618371b08031c04024200018804504010104018705c64c0c170105a04030100504514c00968205c04168100b0401411452c171728300a68205a04028100504514a0dc04025a040), (68, 0x504010104018800a6c20572c205c0402c100504514b05c6c200b6c205628200a0401411452801460802c50817010c52c171b)]
set_option maxRecDepth 50000 in
private theorem o46 : SymOk cfg_no14 initF_no14 5 c40 := by rfl
private def c39 : Cks := [(150, 0x1452401d50815c105504020100604514814c6060c01c10001830095420045420560402c100604514b00954200554205604028100604514a00954200654205604024100604514905654200754205604020100604514811654200c318183007080006084181005041006045181005041006), (150, 0x1810001452c00c95430551820550401810001452800895430551820550401810001452443180801495460c00c95420023181830001002550861002550815c105504030100604514c00454205704154100b0401811452c01550815c105504028100604514a006542057041541009040181), (150, 0x5d60802560815c60815c100604514715758200c0400060c31810050410060801150816c10550402c100604514b00554205b04154100a0401811452801895430065420550402410060451490c631818400c6c10080800061c0149543055182055040181000145300109543055182055040), (150, 0x4000514a00a5820571820091820560400051490075460c15c60802060815810001452053180801d51820035c60800430060461001560815c60815c100b0401811452c01960815c60815c100a0401811452801d60815c60815c10090401811452402160815c60815c1008040181145201), (150, 0x1810050410060c15c60816c105604030100604514c05718205b04158100b0401811452c15c60816c105604028100604514a00758205718205604024100604514911b04020100018700a58205718200c18205604000514c00a58205718200b18205604000514b00a58205718200a182056), (150, 0x14a0085c205618205704024100604514911b04020100018700b5c20065c205618200b0401811452c02d70801d708158608028100604514a00b5c20085c20561820090401811452416170802570815860802010060451480585c200a5c20061c20561820060451471585c200c040006102), (150, 0x816c100c0401811453001d80815460816c100b0401811452c02180815460816c100a0401811452816d52430096020551820090401811452446c10080400061c11810050410061015860816c105704030100604514c05618205b0415c100b0401811452c15860816c1057040281006045), (18, 0x604014104018705b60c0c1546)]
set_option maxRecDepth 50000 in
private theorem o36 : SymOk cfg_no14 initF_no14 6 c39 := by rfl
private def c45 : Cks := [(150, 0x72020571c20570401c11451402570801c80815c70816010070451440870401872020010810060c02160816070815470815810070451450085820581c20580415810070451440575820085820581c20570401c11450c31c10061c8080042040182107040187202001081006205000006), (150, 0x551c20550402410070451450561c20580415410090401c11451001950815c10550402410070451430565420065420560402410070451421070401810401811470401810401890070401872020010810061416580802980801c80815870801c11451411c10061c80800420401840095c2), (150, 0x96020561c20090401c11451411c10060410061002170815c70815c10090401c11451402170815c70816010090401c11451021c10060410060c16070815470815810090401c11451416070816010560402410070451440075820581c20570402410070451430c7040181040182006542), (150, 0x402810070410071430095820065820581c20560402810070410071420055420551c20550402810070451450561c205804154100a0401c11451001550815c105504028100704514300854200554205604028100704514210704018104018114704018104018a007040181040185059602), (150, 0x1420045420551c20550402c10070451450561c205804154100b0401c11451001150815c10550402c10070451430085420045420560402c100704514210704018104018114704018104018b00704018104018500b6020086020561c205804028100704100714400a5c20075c20571c2057), (150, 0x14158708160105504030100704514400854205704154100c0401c11450c31c10060d508008204018114704018104018c00704018104018500b6020076020561c20580402c100704100714400a5c20065c20571c20570402c10070410071430095820055820581c20560402c1007041007), (133, 0x1c10060410061401c100619808014204018400a5c20571c20570403010070451450470401855c20040810060c160708154708158100c0401c114514160708160105604030100704514408704018458200308100608021508154708154100c0401c1145)]
set_option maxRecDepth 50000 in
private theorem o48 : SymOk cfg_no14 initF_no14 7 c45 := by rfl
private def c48 : Cks := [(150, 0x2090800410401840082420582020590415c10080451450085c20082420582020580402011451022090800410401830592020562020590415810080451450075820592020580415810080451440575820075820592020570402011450c3209080041040182108242001041006244000006), (150, 0x1440065820592020570402810080451430c004018205620205904154100a0402011451415c808160105504028100804514400554205704154100a0402011450c159508015508158100a040201145084001006045001006280209080041040185009602008242057202059040201145141), (150, 0x2011450c01d508011508158100b0402011450840010060450010062c00010061402180815c808164100a0402011451410010061016080816410570402810080451450075c205820205804028100804514408004018305620205904158100a040201145141648081601056040281008045), (150, 0x6420562020590402c100804100714500a6020076020572020580402c10080410071440095c20065c20582020570402c10080410071430085820055820592020560402c100804100714205620205904154100b0402011451415c80816010550402c100804514400454205704154100b040), (150, 0x403010080451450455c20040410060c158808164105604030100804514505920205804158100c0402011451021160800c104018205620205904154100c0402011451415c808160105504030100804514400754205704154100c0402011450c30d508008104018114004018c00b642008), (26, 0x40185006602005041006101608081641057)]
set_option maxRecDepth 50000 in
private theorem o47 : SymOk cfg_no14 initF_no14 8 c48 := by rfl
private def c46 : Cks := [(150, 0x24200b04314311b6890c031e6c90c02820090460830010060440010062c024a0800410401840075c200928205924205804024114510124a08004104018300658205a24205804158100904514405758200658205a2420570402411450c224a0800410401820c9282001041006283000006), (150, 0x592420580402c100904514404004018305a24205804158100b0402411451001560816890815c100b0402411450c20010060816090816010550402c100904514400454205704154100b0402411450c008908158100b0431460032420560402c10c514010908158100b043144004542005), (112, 0x401840055c20040410060c168908160105604030100904514404458200304100608160908160105504030100904514400654205704154100c0402411450c20d508008104018110004018c0000401840065c2)]
set_option maxRecDepth 50000 in
private theorem o51 : SymOk cfg_no14 initF_no14 9 c46 := by rfl
private def c26 : Cks := [(150, 0x14411e70a0c02da28200208028118304354200204100604300100630028b08004104018305b28200228205704314705b28200328205704314605b28200428205704314500558205b2820052820c51046da28300c6ca08004200a0460c128b08004104018208a2c20010410062c2000006), (64, 0x401830045820030410060815c10550403010c51c15c10550403010c51815c10550403010c514014a08154100c043)]
set_option maxRecDepth 50000 in
private theorem o27 : SymOk cfg_no14 initF_no14 10 c26 := by rfl
private def c28 : Cks := [(27, 0x2cc08004104018204b302001041006301000006)]
set_option maxRecDepth 50000 in
private theorem o30 : SymOk cfg_no14 initF_no14 11 c28 := by rfl
private def c24 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o25 : SymOk cfg_no14 initF_no14 12 c24 := by rfl
set_option maxRecDepth 50000 in
lemma all_no14 (a : Nat) (ha2 : 2 ≤ a) (haL : a + 1 < 14) (hf : testEdge initF_no14 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_no14
    checkTreeS cfg_no14 1 (addEdge (initPathM 14) 0 a) (addSymForb 14 a prevF) t = true := by
  have haU : a < 13 := by omega
  interval_cases a
  · exact ⟨parseTreeS c42, o60⟩
  · exact ⟨parseTreeS c55, o40⟩
  · exact ⟨parseTreeS c33, o57⟩
  · exact ⟨parseTreeS c40, o46⟩
  · exact ⟨parseTreeS c39, o36⟩
  · exact ⟨parseTreeS c45, o48⟩
  · exact ⟨parseTreeS c48, o47⟩
  · exact ⟨parseTreeS c46, o51⟩
  · exact ⟨parseTreeS c26, o27⟩
  · exact ⟨parseTreeS c28, o30⟩
  · exact ⟨parseTreeS c24, o25⟩
def cfg_lem3_13 : PTreeCfg := { L := 13, C := 6, targetEnd := 13, kDom := 4, hasDom := true, mode := 0, reqY := 13 }
def initF_lem3_13 : Nat := initForb0210 13 13 true
private def c15 : Cks := [(150, 0x29c04025a0401c300018808304008104018600304030b0030412c80190c204a2000c10481812410476430801861090411070030462400c100c2c00c104b20064308128904404124800304120b0190c204764308018700304610220064104a2c06410476410060c00061440c1002041006), (150, 0x4110175c0861413077410472c670104630474104474308008c05d04105d04000605d0462410c10020410062002c00c104b74308028800304121a0c20071400c10451400c118405d04029a0401c200018900b0030412cb01c0c204a70308025a0c20071400c10451400c118404b01c041), (36, 0x304008104018900c1dd70204730475c08111d7030c008c05d702)]
set_option maxRecDepth 50000 in
private theorem o12 : SymOk cfg_lem3_13 initF_lem3_13 3 c15 := by rfl
private def c16 : Cks := [(117, 0x1010033011010420810062002c070104a7010096810070c000620110100330110104208100618010100c20364104a2c364104764408018400404624120064104a2c06410476410060c0006143101003301101042081006)]
set_option maxRecDepth 50000 in
private theorem o21 : SymOk cfg_lem3_13 initF_lem3_13 4 c16 := by rfl
private def c21 : Cks := [(63, 0x1810050410060c02560801960815c60815810090401810401c524114058104a200581047080006082181005041006)]
set_option maxRecDepth 50000 in
private theorem o9 : SymOk cfg_lem3_13 initF_lem3_13 6 c21 := by rfl
private def c13 : Cks := [(35, 0x3011c10453041c10420810060c13011c10453041c1042081006)]
set_option maxRecDepth 50000 in
private theorem o22 : SymOk cfg_lem3_13 initF_lem3_13 7 c13 := by rfl
private def c17 : Cks := [(29, 0x3072810420410060c1307281042041006281000006)]
set_option maxRecDepth 50000 in
private theorem o14 : SymOk cfg_lem3_13 initF_lem3_13 9 c17 := by rfl
private def c5 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o5 : SymOk cfg_lem3_13 initF_lem3_13 10 c5 := by rfl
set_option maxRecDepth 50000 in
lemma all_lem3_13 (a : Nat) (ha2 : 2 ≤ a) (haL : a + 1 < 13) (hf : testEdge initF_lem3_13 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_lem3_13
    checkTreeS cfg_lem3_13 1 (addEdge (initPathM 13) 0 a) (addSymForb 13 a prevF) t = true := by
  have haU : a < 12 := by omega
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c15, o12⟩
  · exact ⟨parseTreeS c16, o21⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c21, o9⟩
  · exact ⟨parseTreeS c13, o22⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c17, o14⟩
  · exact ⟨parseTreeS c5, o5⟩
  · exact absurd hf (by decide)
def cfg_lem3_16 : PTreeCfg := { L := 16, C := 7, targetEnd := 16, kDom := 5, hasDom := true, mode := 0, reqY := 16 }
def initF_lem3_16 : Nat := initForb0210 16 16 true
private def c11 : Cks := [(150, 0xc204d2c00c104b2c06430812880030412060490411d90c20061842410442400c11890030403ce0030413880190c204d30110104c2c00c104b2c064308128904404124800304120e0190c204764308018a00304610320064104d2c064104a3806410476410061000061460c1002041006), (150, 0x96810071000062040c10020410061803190c300964205a3020090c20590403010401c52410c100f3800c104e20064308134b0030412c904c04128800304120910c0411d90c20062473010442400c118c0096430c03190815c908030308164100904100714c0430403ce003041388019), (150, 0x1400c10452000c11840dd04029a0401c200018900e00304138b01c0c204d2c00c104b24130104a70308025a0c20071400c10452473010442000c118c00e00304138b01c0c204d30110104c2c00c104b38070308129c0c20096830801c50030411480030461022c070104d38070104a701), (150, 0x68408128904404124800304121a0c20071400c10452000c11840ce01f04135f04031a0401c300018b00968205a34205734205d04168100d0400c11c534029a08164c08158c08174105a04030100304714c00e00304138905a10204d30110104c2c00c104b74308028800304121a0c2007), (150, 0x3ca80104a3896810483c780104724468104480308008905a0410600400080600463007ca08024c04a04120c10a04115f0c20021017c118a00e00904138e25a04135f24200c38c68104a58908014e0162420442000c10422c05890810480090462403800c104e3807c308135f0c200c301), (150, 0x62003800c104e2c00c104b7600c300a2000c10486830801c500304114600304610176008029a0401c20001890578090c035a0816810090400c114524069c6600c500e2c00c104b30168408128904404124800304121a0c20071800c118408b01980204a6810070800061422c968104b), (150, 0x11d70204475c0c30023c175c08104405d70218d01d7030c038b01c0c204d30110104c2c00c104b38065d0c304765d0c30061800c118404b01c04134801974204c38065d0811d97420061000061433c77410473867010463c474104474308008f05d04105d04000605d0462430c1002041), (150, 0x75c08104405f75c0c614138c74104b3077410472c67010463047410447dd0c30023017410417dd08000705f74218e05981d0c00c10000c514e31a81d0c118281d0c300281d08000206074218b06074200310200304314406074200c38065d70304765d7030060c00061423c775c0811cf), (150, 0x2450030411430460411070030461802c670104d7c70c300c38670104a7070c30091001c30861c13800c104e2c070308135f0c200c38070308129c0c20091811010461400c10451c00c11840cb01c04135f04030e01c04129c04024400018b00c1dd70204730475c08111f75c0c4002301), (150, 0x4a7010090c00063001841c305d7c20060c20c53013897c104d7060c300508170118204b19c04135f1c200c38670104a7070802440070461c534a20314004138018104e2c070608135f18200c38070608129c18200914018118704e00304138b01c0c204d7c308030e01c0c204a703080), (150, 0x2ce01c18204a7060802450060461c13800c104e80308034b0030412ce01c0c204a7030802450030411430460411070030461808070c300d38670104a7070c30090c01c30861c13800c104e80308034b0030412ce01c0c204a70308024604404118500304114700304610380100d380701), (150, 0x4e3807c308135f0c200c7430802880030412060440411850030411470030461033807c104d7c100c74100a0c00062c20c10020410062401841c305d8020060c20c53417060c30050417011820601c200d38670104a7070802430070461c534a20314004138018104e80608034b006041), (150, 0x7c118204e19f04135f1c200c7470802830070461c534b20314004138018104e3807c608135f18200c7460802880060412050060461c13800c104e3807c308135f0c200c7430802880030412050030411430460411070030461803867c104d7c70c300c7470c300a0c01c30861c13800c1), (150, 0x30413a00c200d2c00c104b7430802880030412050030411430460411070030461808070c300d7470c300a0801c30861c13800c104e80308034b0030412dd0c200a2000c10481811010461400c10451c00c11840e004035d04028200018c0061070c01830817410c52017c60c3005041), (150, 0x80104480308008f0600410600400080600463010c10020410062c01841c30060c205d04314804e31d0412cf2a00412a01830c014c11d0411201841c40011418011820601c200d7470802820070461c538b20314004138018104e80608034b0060412dd18200a20018104814018118704e), (137, 0xc100204100630b2050801401413ca81f08128f1e07c20473c481f0811207c30c008f0607c204114181f08620b2050801402013ca81f08128f1e07c20473c481f0811207c30c008f0607c204114181f0861423ca80104a3897c10493c78010473867c10463c4)]
set_option maxRecDepth 50000 in
private theorem o13 : SymOk cfg_lem3_16 initF_lem3_16 3 c11 := by rfl
private def c22 : Cks := [(150, 0x64100c0410071490440403c80d904134b0d904128e0d90411d910200614010118c05f5c90c025910300c64200c1020590402410401c530110100f20364104d2c364104a38364104764408018500404624220064104d2c064104a3806410476410061000061451010033c1101042081006), (150, 0x5734205d04168100d0401011c534029a08164c08158c08174105a04030100404714c09d04029a0401c200018900b0dc04134e0dc04129c1020096840801c40040463012c070104d38070104a7010096810071000062031010033c11010420810061817da30300c6440c0259080244081), (150, 0x10200a0801011860cb01c04135d0402820001890840400cf04404108204018801f2820093012810483042810457c40800cc04404108505f0462802462841015890817c105a0402411452813837c104d7c408031a1020070c010118908e01f04135f04031a0401c300018b00968205a342), (150, 0x1453080cd28114014175c1831c500e30174104d2c31840812dd1831c400a1001831c318608b0dc04135d10200a0801011870573040c175c08030408174100604514c20234a00500505d7060c710600e30174408134c04404130b0c60412dd1831c41402850060c710418708b0dc04135d), (150, 0x4135c1820057060c71050020c170118704b0dc04135f10200c38370104a7040802440040461822c070104d7c100c38070104a7010091000062c03c135d08138d74200d3c77410473867010461813010457440800c904c04108f05d04104805d04630031c10305d70200c10205d0401c1), (150, 0x18704e0df04135f10200c7440802830040461823807c104d7c100c74100a0c00062c11010033c11010420810062401831c305d7c20061020c53013897c104d7061030052411010420c170118604b0dc04135f10200c38370104a7040802440040461c176070305d7c200604314c04e25f), (106, 0x40400cf04404108204018b0060c70c01840817410c52017c61030053011010420817c118604e0df04135f10200c7440802830040461c01831c410174100604314805f1820057c60c71050020817c1)]
set_option maxRecDepth 50000 in
private theorem o18 : SymOk cfg_lem3_16 initF_lem3_16 4 c22 := by rfl
private def c14 : Cks := [(150, 0x60462021810050410060c03c735718304e35d30300d74c0802cf05d30204a3c13571830483571830075c608014f0571820442015c60863015d60803160802560815c60815c10090401811c50c124100818100508100624214058104d20058104a2c05810470c0006084181005041006), (150, 0x28200018904604014104018800f1cd5c204e30474104d3c43570812cf11d04128f04d5c20483570801c304604108f05704104805704624019618300d5c205618200c18205c0415c10001c530138018104e3865c104d2c018104b3895c104a70608024e3170411d6182002380586081048), (150, 0x4114b0163020442c318104220058c08104700c04630610c0c60c13012c370104d74318300a0800c608608075c10610038b0dc18204d3041c104c2c318104b74418300a0c118104418010608604275c18300e2c070608134c04704130b0060412dd18200a14018118708b01c04135d040), (31, 0x1810050410062405d630300e38c74104d5cc0801cb006)]
set_option maxRecDepth 50000 in
private theorem o11 : SymOk cfg_lem3_16 initF_lem3_16 6 c14 := by rfl
private def c18 : Cks := [(115, 0x1c10063c11c10453c41c10420c10062017173030075c20571c205c0415c100c0401c11c53012c070104d38070104a7010090c00062011c10063c11c10453c41c10420c10060c21c10063c11c10453c41c10420c1006)]
set_option maxRecDepth 50000 in
private theorem o19 : SymOk cfg_lem3_16 initF_lem3_16 7 c18 := by rfl
private def c10 : Cks := [(150, 0x35a24304e35d30300d74c0802cd6890c029a2420083c16890811cf11a2420441c16890860840010063003c42810453c728104208100618038024a08138605704134b00928204b38064908120c0570411ce0d92420455892830041c024a0860c23c42810453c7281042081006283000006), (150, 0x810060c23c73410453ca3410420810063400010061816990803190802590815c908168100c0402411c518100100614038030104e2065c104d2c02410483012970811cb0c904114f04a5c204470c08008e01c3020412003011830576890c025608019608158100c0402410401c51413c4), (58, 0xf1cd04114f28d0410820401860065c205924205624205a0415c100d0402411c51813c73410453ca341042)]
set_option maxRecDepth 50000 in
private theorem o16 : SymOk cfg_lem3_16 initF_lem3_16 9 c10 := by rfl
private def c3 : Cks := [(35, 0x3c42810453c72810420810060c13c42810453c7281042081006)]
set_option maxRecDepth 50000 in
private theorem o3 : SymOk cfg_lem3_16 initF_lem3_16 10 c3 := by rfl
private def c6 : Cks := [(29, 0x3ca3410420410060c13ca341042041006341000006)]
set_option maxRecDepth 50000 in
private theorem o7 : SymOk cfg_lem3_16 initF_lem3_16 12 c6 := by rfl
private def c7 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o0 : SymOk cfg_lem3_16 initF_lem3_16 13 c7 := by rfl
set_option maxRecDepth 50000 in
lemma all_lem3_16 (a : Nat) (ha2 : 2 ≤ a) (haL : a + 1 < 16) (hf : testEdge initF_lem3_16 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_lem3_16
    checkTreeS cfg_lem3_16 1 (addEdge (initPathM 16) 0 a) (addSymForb 16 a prevF) t = true := by
  have haU : a < 15 := by omega
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c11, o13⟩
  · exact ⟨parseTreeS c22, o18⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c14, o11⟩
  · exact ⟨parseTreeS c18, o19⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c10, o16⟩
  · exact ⟨parseTreeS c3, o3⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c6, o7⟩
  · exact ⟨parseTreeS c7, o0⟩
  · exact absurd hf (by decide)
def cfg_lem3_19 : PTreeCfg := { L := 19, C := 9, targetEnd := 19, kDom := 6, hasDom := true, mode := 0, reqY := 19 }
def initF_lem3_19 : Nat := initForb0210 19 19 true
private def c19 : Cks := [(150, 0x24104764308018610904110b0030462400c10124400c105120064308140f0440413ce00304138b0190c204d30110104c2c00c104b3806430812890440412480030412110190c204764308018d0030461042006410502c064104d38064104a4406410476410061400061480c1002041006), (150, 0x3031011d210d5c90c110f10d5c90c104800f3030c63c90443030c11c230308049100c0c20512c65c908140e00c0c204e2c95c908134b00904121a3030c010f04d5c90c104800c0c218c0830404910030414480190c20503800c104e2c064308134b0030412ce0190c204a2000c1048181), (150, 0x412c904c04128800304120910c0411d90c20062473010442c00c118c4878d72430410521cd5c90c144d74f0c401074f0c300e48174f0c304d48135724304b35724300a5c90802120572420472015c90863c03cc0c30124403cc0c30512065c908140e01c3cc0c404a38024104844070f), (150, 0x30205038070f30304a38330104844070f30304748135a3030443c135a3030412003cc0863c904430204708c04049100c04144b1972430c140e00c04138b2572430c134b0090c204868c08010f04d5c90c40412003011890830404910030414480190c20503800c104e2c064308134b003), (150, 0x30414480190c20503800c104e3013c104d2c00c104b3043c104a2000c10483073c104764308018c28f04110b0030463cc0443c30c128c1073c30c11c23c308049100f0c20512c968c08140e00c0412ce0cc04121d3c30c010f04d68c0c104700f0c218f00f3020124403cc08144b25a), (150, 0x4100618c0443c204a3041cf0811c23c10124403c10512c968c0c30503803030812ce0cc0c204874f08010f04d68c0c40411c03c118c4878d724310104148135d3c305135d3c301074f08039205d3c204d4813572431012cd5c90c400a5c90c300848774f0811c805d3c2189083040491), (150, 0x30412c904c04129c0c20096830801c50030411491cc04110a0030463004400c10512c070308140f0440413ce00304138e01c0c204d30110104c2c00c104b44070308129c0c20096830801c500304114b0030461032c070105038070104d44070104a7010096810071400062060c1002), (150, 0x3014400c10512c070308140e00304138c04f04134b0030412cc10f04129c0c20096830801c500304114c28f04110a0030463c044030105138968105038030104e38c68104d5cc0801d930200544064c08110e01930204120030118f05100304144b01c0c20503800c104e38070308134b), (150, 0x68204f2c065a08131d0402830001851cf30910118044740c24404600e1d03491011802c43077410503c774104d48774104a48468104468308009205a04105a04000705a0462404403c10512c96810503803030812cf04d6830c129a3c200770f08015101c3c204438070f08104800f046), (150, 0x4d7c308030f05a10204a2411010492000c10486830801c500304114b0030461043807c10504407c104d7c100c6810071000062c04400c105124168408140f0440413ce00304138c05a10204d30110104c2c00c104b74308029a65a0c40082400c118444f6900814113d734204d0ce019), (150, 0x24401080f24300e2415cf24304d41a08028304904115211a04111a0c200248168104124168118f05100904145125a04140e00904139131a04135f24200c44f68104a5890801510162420442000c104238058908104a0090462404400c10513807c308140f0440413ce00304139101f0c2), (150, 0x8905a04104b00a68218f0073da0c04520473da0c14121106830c13921073da0c13430490c20454846810443d71ca10004705a0462414400c10513807c308140f1ca0413ce00304139101f0c204d7c308030800304121a0c20071400c104544f5ca08110a00304628048741a08145080f), (150, 0x4121a0c20072400c11840c801980204f38066008129a0401c300018510e31a0412d22a004129131a0412121e00411cc11a0411200c200230168104180100020180118c00b25a0413860573c204d3df0803075cf0c028e25f04125125a04120a68200731c3c30052446810443807c3081), (150, 0x5d00c129100968204825a0801dd3e00c01110030410880065d00c10480096821900121d06820513c780105048441a08139205068204b41a08029211a04111a0c200248168104120168118901100304144905a1020503c110104f69f6600c500e2c00c104b3c1684081289044041248003), (150, 0x4163c200b31d80300a25a42010020e0163c204770f08014b0163c20443800c104220058f08104a00f0463c04400c105124168408140f0440413ce00304138b0030412dd8030c028800304121a0c20071400c10452400c11840dd80200a68100708000624074c7501003865d00c02d1006), (150, 0x4638030c03ce00304138b0030412cf05a10204a2411010492000c10486830801c50030411490030461038e00803da0401c200019000b00968204e19740300b44019740304a64f80300825a0801cc7500c014b0065d00c11110030410880065d00c104900968219001100f04144b25a041), (150, 0x2c30490c20454846810443d71ca10004605a0462414400c10518e00c300f3800c104e2c00c104b2000c10486830801c50030411513d72820442000c118a0110090414638090c03ce00904138b0090412d13da04129624200544058908110800304108e016242041240241189011003041), (150, 0x304138b0030412cf05a10204a2411010492000c10486830801c700304610269d7d98a01803ce0198a00c129a0401c300018508b25a04138e25a0412cf2a004129125a04120f1e00411c911a0411228030c008905a0410628020002418a008644048741a0c305148441a0c304e3da080), (150, 0x1400c10452c00c11841510220414220403da0401c300018e00f0440413ce00304138b0030412dd8a00c400a2000c10486830801c50030411470030461014408a00813dd8a00c029a0401c300018905768c5891415e280910165624301068205a04024100304714901a75f6628031c03ce), (150, 0x68104468308009205a04104805a0463014402410514496810508890803d131a04134b0090412d13da04129624200544058908110800304108e0162420412802411890110030414510220c20508830803cc05a10204d30110104c2c00c104b3c168408128904404124800304121a0c2007), (150, 0x68104d30128104c2c02430812d62430c01510162430c110e0162430c10490090c21890910030414510220c20508830803cc1ca04130b0030412c800304121a0c20071400c104544f5ca08110900304629240c2840460100521d068205141d30910035d3090c02d068200a0c1241045484), (150, 0x41a0c304764c08015101930204438064c08104900c0462424400c10514408830814220c200f2c00c104b24130104a2000c10486830801c50030411491cc04110900304630088d0c300c3c13430812e22820093c12810483c428104514188118d0110090c20514496810508890c300f44c), (150, 0x5d88204120010c68318906234200c3c134104b3c43410483c734104588308008506204634044030a34310144905a04140e01930204b3c168104a38364c08120c28d6840073da34310015100f68d0c404420030a34310634044030105138968105088c0803ce31a04134b0090c2048481), (150, 0x6830801c90030461032c066308134e0198c204a6810070c00061432c968104e48d8c104d38968104b48a8c104a4496810484878c10472446810448c308008905a04106304000a0630463c038331a0812d20443dd88404a44331a08120431a0c01c431a34400530476208111100304108c), (150, 0x68204748435a8cc10111a7198c314008f10d6a33040412415cc64c10630048741a08145211068204e2415e324304d48141a0812d068200a48468104468308009205a04104805a04624069c6630c50113800c104e30168408134c04404130b0030412cf05a10204a2411010492000c1048), (150, 0xc11d930200544064c08110b00304108e01930204124030118c01100304144e00304138c05a10204d30110104c2c00c104b7630c300a2000c10486830801c500304114900304610376308029a0401c200018901205731930404e5cc64c10035a71930400b3c435a0812910cc04121210d), (150, 0x21a0c20071400c10452400c11840e08c200d6810070800063015e334300c28d0c176308031a08168d0803030816811c53014400c10513800c104e2c00c104b7630c300a2000c10486830801c50030411513da3420442000c118d01100c04144e00c04138e31a0413568cc0c02110168cc), (150, 0x413a08c30c034b0030412c800304121a0c20071400c104544f5ca08110800304628044024105138024104e82324300d2c024104b44f68104a5890801510162420442000c10423805890810490090462404400c10513800c104e8230c300d2c00c104b3c1684081289044041248003041), (150, 0x4f3800c104e38070308134c04404130b0030412d101c0c204a70308024604404118500304114c0030461052c070105038070104d44070104a70100910000620048741a0c305148441a0c304e48782308134f68200b0c124308115211a04110f5c72840011c168118905100304144e003), (150, 0x1c30c10124400c10512c070308140e00304138e01c0c204d2c00c104b44070308129c0c20091400c10450c11810442800c11860110031020512c07031030503800c408138e01c0c40c134b00310204b44070310304a1400c408114700310218704304049100304144b01c0c20503c1101), (150, 0x3030802c204018f15034a2031800424401810512c070608140e00604138e01c18204d2c018104b18130308129c1820091843030811c800604630540d2880c600105100604144b01c1820503c11c30813ce00604138e01c18204d3011c308130b0060412d101c18204a706080249006046), (150, 0xc7030c168f0c305d70200c18200f0c205d04714904f0c200e3060802c204018c15034a2031800424401810512c070608140e00604138904f0c204d2c018104b2443c308129c1820092473c30811c80060463c031c18300f7030c15cc0c305d70200f18200c0c205d04714904f18200e), (150, 0xc21860110031030c144b01c0c40c40503800c40c304e38070310310134b0031030c12d101c0c40c404a1400c40c30451c00c40c318408304049100304144b01c0c20503c41c104f3800c104e38070308134c10704130b0030412d101c0c204a70308024500304114b0030461c03dc183), (150, 0x18608304049100304144b01c0c20503800c104e38070308134b0030412c904c04129c0c20092443010471400c10452473010442c00c118c15034a20318004144018308144b01c1830c140f0470413ce0060c204e3807060c304d3011c104c2c01830812d101c1830c129c1830c0249006), (150, 0x15211d04111205d04104905d0462413c308038c0402c204018f00c7060c400f1830c175c0803dc0815cc08174100c04714904f1830c038c0402c204018f15034a2031800424463010512c07060c305038630104e3807060c304d2c01830812c604c04129c1830c024610c0411c80060c2), (150, 0x3c104d2c01830812c910f04129c1830c02491cf0411c80060c218608304049100304144b01c0c20503800c104e3013c104d2c00c104b3043c104a70308024c1cf0411c500304114c28f04110b0030463c048441d08144d7430c041205074204e41d0803521dd0411d119c04118604c041), (150, 0x44e31d04140e00c0c204b48141d0c304a68f0801ce18c0c204538064f08110b0193c20412003c118904f04038c0c200b0810063003dc1831003060c305d70200c70205a3c205d0403c11c52413c100e3060c300b08100630540d2880c600109124f04144b01c1830c140e0060c204e241), (150, 0x40e00310204e3c174104d74310300a2000c40812050031020451c00c40861c14400c10513807c308140f0440413ce00304139101f0c204d7c308031d0c200a2000c10481811010461400c10452800c118410e01f04141101f04135f04031d04028400018b10304008104018901a64f0c0), (150, 0x5d04104905d0463c540d2c80c600105100604144e01f1820503c11c30813ce00604139101f18204d7c608031d18200a20018104820018118709100304144e01f0c20503800c104e4407c308135f0c200c7430802880030412050030411430460411090030461804400c408144c05d041), (150, 0x74104d7431031002880031030c12050031030c11470031030c61024400c10513807c308140f1070413ce00304139101f0c204d7c308031d0c200a2000c10481400c10452400c118701204d7430c144d7430c04173c30c03920573c30c134610f0c204848774104774608015211d041112), (150, 0x8140e00304138c04f04135f0c200c74308028800304120c1cf0411c500304114c28f04110a0030463c540d2c80c60010510060c205130174708140f0470413ce0060c204e3c174708135f1830c031d1830c02880060c20482001830861804400c40c30513017410503800c40c304e3c1), (150, 0x18705100304144c05d1020503c110104f3800c104e80308034b0030412dd0c200a2000c10481811010461400c10452800c118416004035d04028200018c01100f04144e31d0414173c200a64f0802110193c204738018308114e0193c20442c064f08104800f0461814400c10513807c3), (150, 0xc204f38018104e80608034b0060412dd18200a2001810482001811870d100304144e0030413a00c200d2c00c104b7430802880030412050030411430460411080030461804400c408144c05d04140e00310204e80310300d2c00c40812dd0c40c02880031020481400c4081148003102), (150, 0xc400b31d0c300a25a40310020e0065d00c40474401810452c01974031011080065d00c404124031d0c319001204d7430c144d7430c04110163c30c13922a004134610f0c204848774104774608015211d04111205d04104905d0463c544e2c80c600105100604144c05d1c30c140f047), (150, 0x861804400c40c30513017410503800c40c304e80310310034b0031030c12dd0c40c400a2000c40c30481400c40c30452000c40c318409100304144c11d1c20503c41c104f3800c104e80308034b0030412dd0c200a2000c10481400c10452400c118700e00c7430c138f8030c03465d0), (150, 0x10011d0c200248174104124174118505100f04144e31d0414163c200b44058f0812993c200838058f0811cb0163c20443800c104220058f08104900f0463c544e2c80c60010510060c205130174708140f0470413ce0060c204e8060c300d2c01830812dd1830c02880060c2048200183), (150, 0x44f5d00812121dd0411c631d0c019211d04111d0c20024817410411c174118504e00c74204e3e00803465d00c02cc74200a25a4030083801974030472c01974030444400c104220019740304124031d08640048135d08144d74201048a80104d1843c10484877410475c93c300635724f), (150, 0x44c05d04140f05d04134b00310204b74310300a2000c40812050031020451c00c40861c14400c10514408830814220c200f3c174408134c04404130b0030412dd0c200a2000c10481811010461400c10452800c11841510220414220403dd04028300018e40c28710118038148a80104d), (150, 0x38058c0c30442c058c0c304124030308630540e2c80c60010510060414510221820508860803cf05d1c30c134c0470c204c2c018104b7460802880060412080060461c34400c10514408830814220c200f2c00c104b7430802880030412050030411430460411080030461804400c4081), (150, 0xc11470031030c61024400c10514408830814220c200f3c474708134c10704130b0030412dd0c200a2000c10481400c10452400c11870223430c030f04d0c204b3c434308122218200510188118d01100c0c205144c74105088c0c300f44f74104d58c0c300844058c0c30472c0181045), (150, 0x58c0811ce0163020442c00c10422c058c08104900c04630540e2c80c60010510060c20513017470814221830c03cf05d1c204d3011c104c2c01830812dd1830c02880060c20482001830861804400c40c30513017410503c174104d2c00c40c304b7431031002880031030c1205003103), (150, 0x304108905a88204120010f74318606234200c3c134104b3c43410483c734104588308008506204635240c1c404601005211074205141d08034304c0412121dd0411d718c0c01905c630400474308009205d04104805d04614144030105144c74105088c0803d13dd041356302008440), (150, 0x8c30c11d98c30c01890030461022c066308135d0402910198c204766308018400018510e31d04139236304135131d0412d22a304128c1dd0411cc11d0411230c20023017410418c10002418c118f0110cf74204b10f74300a1095cd1002110c95cd0c11c604431a8840452446a2081111), (150, 0x8028800304121a8c30c01c500304114900304610374100a6a30801c200018601100304144e00304138b0198c30c134b0030412dd0c200a2000c10482443010476630c30062473010442400c118c01100304144e00304138f05d10204d30110104c2c00c104b743080288003041211019), (150, 0x304144e00304138b0030412dd0c200a2000c10486a30c30071400c104538c5cd08110800304634044030105138030104e44f74104d58c08021101630204766330300538058c08110b00304108b01630204124030118c01100304144e00304138f05d10204d30110104c2c00c104b743), (150, 0x113800c408138f05d04134b00310204b74310300a1400c408114600310218705d7dc8c314044e00304138f05d10204d30110104c2c00c104b74308028604404118500304114800304610438072308135d04028200018805a8cd0c030a34305a8c200f74205734200c0c205d04714c051), (150, 0x7430c03521dd0411dd1820054847410444817410411c174118c20548d28318004175f72318501138018104e3c17470c304d3011c308130b0060412dd18200a18018118709d7dc8c314044e00304138e01c8c30c134b0030412dd0c200a1400c10450c11810441c00c118601d7dc8c3106), (150, 0x4704130b0060c204b7460c300a18018308618075f7230c40c70113800c40c304e3c174104d2c00c40c304b7431031002850031030c11460031030c610275f7230c50113800c104e3c474708134c10704130b0030412dd0c200a1400c10451c00c11870121107430c14520507430c1390), (150, 0xc300d2c00c104b74308028800304120604404118500304114800304610382308035d04028200018c01211074205148141d08139074200d48774104744672308118604c04115211d04111d0c200248174104124174118c20548d28318004175f72318318044e0060c204e3c174708134c), (150, 0x802820070461c544e2c80c600105100604144e0060413a08c60c034b0060412dd18200a20018104818018118705100304144e0030413a08c30c034b0030412dd0c200a2000c10481400c10450c11810442000c11860208c70c400d7470c300a0801c30861c14400c10513800c104e823), (150, 0x80204a4406600811d980200614000614448a80104a4497c10494878010474467c10464848010448030800920600410600400080600463030c10020410062c544e2c80c60010510060c20513801830813a08c60c400d2c01830812dd1830c02880060c20481801830860818231c300d747), (150, 0x306381f0c638f2c81420060050922a07c204a48781f0811d21207c204481f0c300248181f0810450607c21880207c30c044e01f0c20503c110104f3800c104e3806600c304a2411010492000c10484406600c30476600c30062400c11844437c90812423807c10502006600813ce019), (150, 0x4124800304121101981f0c40476607c31001870030461110c90412428e00803ce01981f0c129101981f0c11d981f0c01840001850d22a07c204a48781f0811d21207c204481f0c300248181f0810450607c219044f76381f1012512c814200600508b19c8020468e07c31000a381f0c0), (150, 0x10018500304610b2578e024404908e0198e00c12910198e00c11d98e00c018300018544f76380304938c6a38030461238030c00a38020000818e00863913dd8e00c124d2c814200600508b19c81f0c11a38030c00a38020000c18e00862008e00c300f3800c104e3806607c3101289044), (150, 0x4128e25f04124f1e00411ce19f04118f1200411228030c008f0600410628020002418a008644044672380304a65c8e00c500265c8e01000030597238041852c969c8e010118272380310009c8e00c000205c8e00c62003806638031012890440412480030412110198e00c4047663803), (150, 0x1418a07c318800f0440413ce0198a00c404a72281f0c50094406628031011d98a00c40061400c118405102280204f38066280304a72281f1002510198a00c11d98a00c018500018804f2a07c204a3c781f0811cf1207c20448a07c310008f0607c20411418a07c31850913e004138f2a0), (150, 0x1f0414220403d101f04135f04030400018e00f0440413d101c8a00c404a7228031002510198a07c31411d98a07c31401850030461014408a00813d101c8a00c129c8a00c02510198a07c404766281f10018500018504f2a07c204a3c781f0811cf1207c20448a07c310008f0607c2041), (150, 0x1030504407c310304d2000c40812050031020451400c40862913cc28710600a0510031020513807c31030504407c310304d2000c40812050031020451400c40861c24400c10513807c30814220c200f4407c308135f0c200c2411010492000c10481811010461400c10452400c118414e), (150, 0x4d7ca18300c10028608628540d2c80c600109100604144e01f1820508860803d101f18204d7c60803090470c20492001810481c01811870d100304144e01f0c20508830803d101f0c204d7c30803080030412050030411430460411080030461913cc2871060070510031020513807c3), (150, 0x4142088a0c400d0802830863c144c8810507ca0c300930128308121f1820051017c118a3d12871011803413ca8220812a08df24314020f1e08820478237c610014f1208820443c18220810460608df0c63c144c8810507c90c30087c608014305f0462403897c105088a18300f4497c1), (150, 0x7c310310141101f0c40c404d2000c40c30481400c40c30451400c40c31840d100304144e01f0c20508830803d101f0c204d7c30803091070412480030412050030411480030461cf2911c404600d0608df24614020f1e08820473c48220811208df24710a0c80011018237c318504e25f), (150, 0x2413867c10508870803d119f04135f1c200c1001c118a00e25f0414222860c400f4497c104d7ca18310030400a1830c628540d2c80c60010910060c20513807c60c30508860c300f4407c60c304d7c60c300c2411c10492001830812070060c218644f30a1c41802814400c40c3051380), (150, 0x21f1830c014305f0461824400c10513807c30814220c200f4407c308135f0c200c2000c10481812410471400c10451842410442400c11893ca4471011803418237c91c50083c18221c30454462470811208df2470ca0c80011018237c318f05132204141f2470c020c04704114305f046), (150, 0x4402410513807c908142224200f4407c90813567c90c01510167c90c110e0167c90c104700904618244c8810507c908020c10a0c20450c17c118a3d12871011803413ca8220812a08df2440083c78220811e08df18314014f1208820443c18220810460608df0c63c144c8810507c9080), (150, 0x14f1208820448237c310008f0608820411818237c318f0222820093c12810483c428104588308008406204618244c8810507ca08024c04a04120c10a04115f0c20021417c118a3ca4471011803418237c910020f1e08820474432410453c48220811208df2472831c00450608df0c63c0), (150, 0x6630c30476630c30062400c11843837c90812424407c104d7c100c3806630812910198c20476630801850001851123630413522a304128e25f0412521e30411ce19f0411921230411230c20024818c10418c10002418c118f3d12871011803413c18222830483c78220811cf12088a0c1), (150, 0x8c204a7231c31002440070c218705100304144e00304139101f0c204d7c308031101c8c30c129c8c30c02460440411850030411480030461034407c104d7c100c44072308129c8c20091000062004400c10513800c104e4407c308135f0c200c3806630c304a2411010492000c1048440), (150, 0x1c200c44672308129c8c70c02440070461c81523490c600105100604144e00604139101f18204d7c608031101c8c60c129c8c60c02460060461c14400c10513800c104e4407c308135f0c200c4407230c304a7230c30091400c10450c11810442000c118601119f04135f1c30c031119c), (150, 0x1d98230c01830001853cd28710118044348a82308129125f0412521e08c20474467c10464848230811208c30c00920608c20418230800080608c218c20548d28318004175f8dc8c60c701138018308139101f1830c135d7c60c400a1001830862417c60c30050417c118205119f04135f), (150, 0x8230c000205c8230c638f2c81420060050922a089f0c12921e089f0c11d212089f0c112089f0c40024818227c30411418227c318802089f0c40113800c104e3806608c31012890440412480030412110198230c40476608c31001870030461110df24204908e0198230c12910198230c1), (150, 0x5088100f80100d0c00063820c100204100630e2c814200600838b20508018014248d8e28c304d48a8e28c304a4878e28c30474848e28c30448e28c31000920638a30c10460638a30c63804467208c304a65c8230c500265c8231000030597208c418540d2c60c01801827208c310009c), (150, 0x2c00c40812c80031020481400c408114600310218a44f34a1c41802814400c408144f0600414200c40c034b00310204b2000c40812050031020451800c40861c24400c10514408830814220c200f80308034b0030412c9044041248003041206044041185003041149003046105440881), (150, 0xd0c028608628540e2c80c60010910060414510221820508860803e018200d2c018104b2411c30812480060412070060461c34400c10514408830814220c200f80308034b0030412c80030412050030411430460411080030461913cd2871060070510031020513c180105080310300d), (150, 0x8237e21061418237e22831804202830c034200a0c218b0622830c024f04a0c204888608014306204629240a1c404600d04f2a00412a08df8890c60083c78010478237e21850053c48010443c18010411818237e21062c18890c300888608014206204624044988105088a18300f80a183), (150, 0xc40c30513c180105080310310034b0031030c12c80031030c12050031030c11460031030c61034400c10514408830814220c200f80308034b0030412c91070412480030412050030411480030461d22901c404600d0608df8891860083c78010473c48010448237e224710a0c9001101), (150, 0x88418b0622470c020f0470411420620462414468810508870803e01c200d0c01c118a0112620414222860c400f80a18310034300a1830c628540e2c80c60010910060c20513c18070814221830c03e01830c034b0060c204b2411c10492001830812070060c218644f34a1c4180281440), (150, 0x53c48010443c18010411818237e21062c18890802221830c01420620461824400c10514408830814220c200f80308034b0030412c80030412060490411c50030411461090411090030462522901c404600d0608df8891c60083c180708114f1200411208df8891c32832400440608df), (150, 0x4744688104644388908114f1200411208df8891ca0c80011818237e21062c044024105144088908142024200d2c024104b5a22430054405a22430443805a22430411c02411860a22420083c428308114206204629240a1c404600d04f2a00412a08df88914020f1e00411e08df8860c6), (150, 0xc034b0090c204b5a22431001510168890c40443805a22431010470090c21890510030414510220c205080308034b0030412c800304121a8830c01c50030411513d788a0c110800304618288a08024f04a04120f10a0411620c200210188118a48a4071011803418237e22450083c7801), (150, 0xc104e80308034b0030412c90440412480030412060440411850030411490030461058c101080100d0800063d240a1c404600d0608df88a14024f0602820483c78010474468810463c480a08114f1200411208df88314008f0600410480608df88418b0110090c20513c180a081420243), (150, 0x442000c118649034a1c41801c14400c40814630c40c040e00310204e80310300d2c00c40812c80031020481400c408114700310218a49034a1c41802814400c40814630c40c040e00310204e80310300d2c00c40812c80031020481400c40811470031021870910030414630c2010380), (150, 0x1e00411e31820053c48010443c18010412018c11890232860c04202860c034200a18218a15138b2031800424401810518c608040e0060413a018200d2c018104b2411c30812480060412070060461c34400c10518c308040e0030413a00c200d2c00c104b2000c10481400c10450c1181), (150, 0x1200411120600410460600462c144f80104e48d8c104d8ca0c30093c180a0c30483c78010478c608014f12004110f06004104806304628f34a1c40460110522a00412a02430c02121e00411e018200548480104448180104118180118b0513e004139236304134f2a00412a32430c020f), (150, 0x31030c14630c40c40103800c40c304e80310310034b0031030c12c80031030c12050031030c11470031030c61034400c10518c308040e0030413a00c200d2c00c104b2441c10492000c10481400c10452000c11873cd28710118044180a0c300948180a0c3048487801047806080152), (150, 0x4d8c91c30083c180708114f1200411232470ca0c60011818c11890631c20108070803420070462808ca1831004202860c400d0802860c318a15138b2031800424401830814631830c040e0060c204e8060c300d2c01830812c90470412480060c20481c018308619240d28710600a051), (150, 0x2a32420083c78010478c60c30053c48010443c18010412018c11860910030414630c20103800c104e80308034b0030412c80030412060490411c500304114610904110900304624f28d1c40460110602470c02120601c20454848010448091c32831800440600462c144f80104e48d8c1), (150, 0x2d68c90c01510168c90c110e0168c90c104700904618244f80104e48d8c104d8c908020f1e00411cf1202830c114f12004112324728314004706304628f34a1c40460110522a00412a02420084878010478060c300548480104448180104118180118b0513e004139236304134f2a0041), (150, 0x2830442000c11860913e00413923630413632820093c180a08120f1e00411cf1202820453c48010448c308008f06004104906304628f28d1c40460110602420084878010474467e30811921202830c11521200411202472831400460600462c044024105138024104e80908034b009041), (150, 0x2121e00411d119f8c204648480a0811521200411200c200248180104120180118b0110090c20513802430813a02430c034b0090c204b5a32431001510168c90c40443805a32431010470090c218905100304144e0030413a00c200d2c00c104b2000c10486a30c30071400c104544f5e3), (150, 0x14200600809236388204d48a8e20812921e38820474848e20811238830c00920638820411818e208614348d8c104d44c88104c48a8c104a4498810494878c10474468810464848c10448c308009206304106304000a0630463c10c100204100638f34a1c404601106028200948180a081), (150, 0x4018f38b20508018020e2c814200600509236388204d48a8e20812921e38820474848e20811238830c00920638820411818e20862ce2c814200600b38b20508018014248d8e20813522a388204a4878e20811d21238820448e20c30024818e208104606388218838b2050801802ce2c8), (6, 0x3040081)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o20 : SymOk cfg_lem3_19 initF_lem3_19 3 c19 := by rfl
private def c12 : Cks := [(150, 0x44989a30410140e24c10204e44c89a30410134f04d5c90c12e235724400a8972430082443040811c80625c90c63021010122036410502c364104d38364104a4436410476440801860040462432006410502c064104d38064104a440641047641006140006147101003481101042081006), (150, 0xc02cf05a30204a44089724410120604910204720189a3031890840404880d904140b0d904134e0d90412910d90411d910200618010118c01130f10205144c89d3c410140f10d5c90c138c04f10204d3c135724304b88d5c91002a25c90c020c1cf10204720189724318f01124c102051), (150, 0x6274f0c62421010122036410502c364104d38364104a4436410476440801860040463c044c3c408145132274f1040503c135a30304e88d68c10036268c0c02cc10f10204a44689d3c410120c1cf10204720189a30318f01118910205144689724410140e18910204e88d68c10036268c), (150, 0x714000620510100348110104208100618044930408146235d3c401089d3c300e3c174f08135102268c10404b2413040812910e268c1040482443040811c806274f0c630044624408146235d3c401089d3c300e3c174f08134b18910204b3c474f0812910225c91040481812440811c8), (150, 0x2c370105038370104d44370104a70408025a10200714010118f01100c04144e25a04140e00c04138e31a04135730200764c08014e0dc3c40c108e01930204120030118f04b0dc04140e0dc0413510dc04129c1020096840801c50040463022c070105038070104d44070104a701009681), (150, 0x4805a04634048435a08144c1dd04141204d68204e35a08035101630204b48774104a1843010456840800c910c04109205a04104a05a04630474100a6810070800062404403c10512c96810503803040812cf04d6840c129a3c200770f08014c04a5cc10404238930408104800f046301), (150, 0x10200348168408109205a04104705a04640048129a08144a68201044064f08138f1dd0413510d93c204b48774104a2473c10456840800cc1cf04109205a04104a05a0463c740d24404600b0510c95cd0c144c1dd04140c68200e48774104a44f5cd08115a10200348168408109205a041), (150, 0x44e0df18a10405048441a0813910df18a10404d0c12410451812410423cc41a10004705a0462823837c10504437c104d7c408031a1020071001011890ce01f04141101f04135f04031a0401c400018b1d030910118038740d24404600b0896820113c774104d48774104a44f69008115a), (150, 0xc044e0df18a0c140e0c628204e4437c628304d0c124408114f5862840024816810411c168118908e0df0414110df04135f10200c6840801c400404628044024105144968105038024104e44c68104d7c90803113da04129624200538670f1030423805890810490090463c01cf684100), (150, 0x6840800c604904109205a04104a05a04624480100d6810070800063002c968104e1815cf08134f7c200c1d73c300a3897c104944968104829a0801cc70f0c014e0df0410c905a1020422416810412c029a0863c03897c10504497c104d7ca08031728200524110104214028118f0073da), (150, 0x105ca0c024628306380200f68205728200910205a0471490638040c03da10200708010119008e31a0412e028200944c68104848780104748480a08116010200330168408108c05a04104806004628048741a08144f1e004141211068204e48780104d48141a0812d068200a0c1241045), (150, 0xcc10f04108f05a04104905d80218904c04a68205142008040304f0412d22a004128604f0412121e00411c904f0411601020033013c104230168104128180118f00b25a04138e25a0412e280a0c025125a04120f1e00411cf1202820458a010300324168408108905a041049062802191), (150, 0x24200538058908104800904624444088105088100f6810070c000638e2c818200600204b00968204e3e00803465d00c02d10065d00c129100968204825a0801cc7500c01480065d00c104800968219000f04a6820513ca80105031d80300e1843c10484877600811c910f04115d8040c0), (150, 0x5f88218b0a22820093c12810483c42810458840800cf04404108506204628040958910010c68410041a08158908030908188105a04714d0510e204142210200f18130908129a10200710010118c40d2860801800824402410514496810508890803d131a04134b0090412d13da041296), (150, 0x4c0412962440c014e0162440c108e0d93020412402440862434438810508840803da1020070c010118c0105ca0c024628306088200f68205728200910205a0471490510e20414208840c035a1020070c010118c01132204141f88a0c024c04a04120c10a04115f8840c00cc044041086), (150, 0xc176208164c08168100c04714906230200b3c434408120f1cd10204588c24d10500210188118d01100c04144e25a04142230200f38c68104d4403da1030483da10300764c08014e00c5ca10404238064c08104900c04628044330105144968105088910300f44c68104d2c02440812c3), (150, 0x40461842c070105038070104d44070104a70100910000620038331a0812d20443dd88404a44331a08120431a0c01c431a34400530176210304230176208104700431a0c624188d08030f04d0412cf10d04120f1cd0411621020033c110104218188118d01068d10400c24d10405688c), (150, 0x48174408109205d04104805d0462423040802d204404108204018c09034a2001801411831c41004910c604144b0dc1820503c110104f38318104e38370608134c04404130b0c60412d10dc18204a7060c71050092801831c41061c31010122c370105038370104d44370104a704080245), (150, 0x3c40c039205a3c40c135211a3c40c12891cf1020453073c408104705a3c40c63c158f70410176070300f7040c15cc10305d88200c10200604714f05126204140f7040c035c18200524110104210170118e0121107440c14460573040c14120507440c13907440c03521dd0411dd182005), (150, 0x1011870578963c41415da3c410031c10300f10206004170100604714c04f10200e44f5da3c410125204404108304018b3c11060810414401810512c070608140e00604138904f10204d3c780a68f10504c2c018104b2443c408129c18200920018118209204a68f10405129a3c410041a), (150, 0x3c708038c10200b4811010420c10063c12c670105038670104d44670104a70708024604404108500704630340d2880460050510c61020512c370610305038318408138e0dc1840c134b0c610204b44370610304a1801831c31860c404048b0dc04140e0dc0413510dc04129c102009140), (150, 0x4624230100b1010034811010420c10063017d73071003dc1c300c7040c175c0803070803c40817411c52413c408038c1c200b4811010420c10063012c670105038670104d44670104a7070802460440410850070463c17da3c710031c1c300f7040c175c0803c70803040817411c5241), (150, 0x88200f70205730200610200c04714f05126204140f70200d70610300524110104210170118608b0dc04142210200f38370104d44370104a70408024500404638048441d08144605730205048141d08139074200d4877410474467010461813010457440800c904c04109205d04104a05d), (150, 0x30468f08104a0573c218b01a64f0c038f04d74204d4433c104b48135d0812921dd7020474493c104544c3c104248175c08104805d7021890cf0403840400d204404108304018f00b19c0414221c40c03ce19c04135119c04129c1c40c024604404108600710218705d81c0c158f70305d), (150, 0x3c20073c17627041010880163c20411c03c118905205080205142008040304f0412d22a00412921e00411ce19c04118904f0411601020033013c104248180104128180118c0120475cf0c14475cf0c04173c200e4815cf08135211a3c20474467010462443c10454437010433043c1042), (150, 0x1831c41402880c60412080060c710418708e0df0414110df04135f10200c7440802840040461833807c10504407c104d7c100c74100a1000062c310100348110104208100624176270305d80200c70205a3c20563c20093c200404714505076270401144f80105058f0802cc7600c029a), (150, 0x1c318608e0df0414110df04135f10200c7440802840040461c048135d10305135d1030105cf10300e4815cf10304d1843c40812121dd0411dd18200548174408109205d04104905d0463c240d2c80060050510c604144c05d1020503c110104f38318104e3c174408135f1831c414031d), (150, 0x8144d7420105cf0803920573c204d1843c10484877410472443c10457440800cc10f04109205d04104a05d0463c03867c10504467c104d7c708031d1c200a1811010421401c118f0d034b20118014144318408144c05d04140e0c610204e3c174104d7460c71002880c6102048180183), (150, 0x48174104124174118f09138b20018014144318105130174408140f0440413ce0c60413a01831c414034b0c60412dd1831c41402880c60412080060c71041870e010200d74408028200404618480100d74100a0800063003837c10504437c104d7c408031a7440c01c400404618148135d), (150, 0x1c400a2031840812070060c70c618380408035d10200a08010118740c28714118038131d10301148a80104d44f5d010304848774104774608015205d1020424817410411c174119001204d7440c144d7440c04110163c40c13922a004134610f10204848774104774608015205d102042), (150, 0xf1c20600417411c53c180708035d1c200a1811010420c01c119001204d7440c144d7440c04110163c40c13922a004134610f10204874708018910f10204548174408109205d04104905d0463c344e2c80460050510c61020513017410503831840813a01831c400d2c31840812dd183), (150, 0x19000f04d74205142008040304f0412c604f04120f1dd0411c904f0411601020033013c10423c174104124180118605204d74205135d0804110163c204e48a80104d1843c10484877410472443c10457440800cc10f04109205d04104a05d0463c035740410031d10305a4040c15d0103), (150, 0x1861110220414220403dd04028300018e00e0065d00c145204d69d0c138f1dd04135210d69d0c12ce31740204569d1030033895d008109205a74204120169d08619030a1c404600e08c74201148a80104d44f5d00812121dd0411d13174020457440800d205d102042481741041201741), (150, 0x460100521107440c14507440c034304c10204848774104774608015205d1020424817410411c174118c09038b2001801414431810513017440814221831c41403cf05d10204d30110104c2c318104b7460c710500a2031810482001831c41061c34438810508840803dd10200a0c0101), (150, 0x8810508870803dd1c200a1811010421001c118c0d038b20118014144318408144c05d04140f05d04134b0c610204b7460c71002880c61020481801831c31860d10e204142210200f7440802830040461c088d10300c3c13440812cf10d10204888608014f04404108506204635240c1c5), (150, 0x8118500404615034918200600209100c04145131d04142230200f44f74104d58c0802110163020472c058c08104700c04630088d10300c3c13440812cf10d10204888708018f04704114f04404108606204634040958c1050043dd1c40093470c158c10300c1020620417411c5341446), (150, 0x4404108204018b0110cf74204b10f74300a1095cd1002110c95cd0c11c604431a8840452416a21030422416a20810470043dd0c618188d08030f04d0412cf10d04120f1cd0411621020033c110104218188118d0d03491411801c14438810508840803ce25718c0c135d10200a20018c), (150, 0x8129c8040c02440040461823807c10502c07200813d101c80204a7200802440001884437c90812413807c10502006600813ce01980204a4406600811d980200614000614448a80104a4497c10494878010474467c10468040800d206010204248180104180100020180118c0840400d2), (150, 0x1520607c40c10a07c60c71400440607c218604e0df04140b0dc80204f44372008129c8040c02440040461d13dd8e07c404f04e25f04141c8060c015c8060c71060020c172008638148a81f0812a07c60c01607c60c710600248181f0810440607c218704e0df04140b0dc80204f443720), (150, 0x8e00803d101c81f0c129c81f0c024300018844324104906380200f3806607c304a4406607c30476607c300610000614348a81f0812921e07c204748181f10304248181f0810440607c219044f76381f1013c13897c105072018410014904404108305c80218e0522a07c204a81f184100), (150, 0xc01638040c00cf04404108306380218612380200f0400063913dd8e00c12418e018410014f0440410820638021860638040c03d10dc81f0c129c81f1040090c010118744f7638030490638060c01638060c71060020818e00861c18e010300f4437207c304a7207c4100243004046182), (150, 0x2578e02440450a38090c02238040c00cf04404108306380218901c8e01c40062411c10457238041000c904404108405c8e00c62113dd8e00c12428e01c30063c11c10458e01030033c11010421018e00861c072380610015c8e01040032411010420c172380318844f7638030490a3806), (150, 0x2280204f38066280304a44066280304766280300610000614244f80104e3ca80104a3897c10493c78010473867c10468a01030033c180408108f0600410628020002418a008644e31a8e00c11818e02830093c12810483c42810458e01030033c11010421418e008628e31a8e00c118b), (150, 0x1c41061c33837c10508840803d10df04135f10200c10010118610e01f0414220403d101f04135f04030400018e01102280204f44072280304a72280300944066281f1011d98a07c40061400061413ca81f08128f1e07c20473c181f1030423c181f08104406281f0c620e0df242049051), (150, 0x411818237c318f05132204141f2440c021f1820053011010421017c118900e25f0414222860c710600f4497c104d7ca1831c41803090471020451402860c710518a09034b2001801424431810513837c60814221831c41403d10df18204d7c60c710500c2411010492031810481c0183), (150, 0x8237c91850113807c91830508222461003480c604108400918218504e25f04142088a10400d2411010420c02840863c144c8810507ca10300930128408121f1820053011010421417c118a3d12871011803413ca8220812a08df24414020f1e08820478237c61001510c6041091189102), (150, 0x3060440410850070462403897c105088a1831c500f4497c104d7ca1831c500c2411c10452411010421802860c710628340d2c80460050910c61020513837c61030504437c610304d2031840812040060c70c61833837c10508840803d10df04135f10200c1001011872c640d203180041), (150, 0x2413867c10508870803d119f04135f1c200c1811010421401c118a0608df0c01c91030608820c52018237c628718044e01f18a1c405082218a1c500d20018a1c304510018a1c318f05132204141f2440c020c04704115f18a1c40021017c118a04e19f0414221c200f4467c104d7c7080), (150, 0x8237c318f05132204141f2420087c61030053011010421017c11860ce0df04142210200f4437c104d7c408030400404624f29120504600d0608df24714020f0608870c11608df2460ca1080024432470810440608df0c63c144c8810507c91c30083011c10457c918328418008405f046), (150, 0x84432410454462410428237c62871070011018237c318a04e19f04142088710400d1811010420c01c40863c144c8810507c908021f1c40c018c0471020453011010421417c11873d12871011803413ca8220812a08df2440083c78220811e08df1841401511890410910c6102041181), (150, 0x4108605f04628f2911c504600d0608df2440083c78220811d10c90411608df2462841c008f0608820411418237c318f0073da7c41404177ca10500918a1040567c90c169f08188100904714609132204141f24200830428408115f24628414008405f04628f2911c504600d0608df244), (150, 0xf80100d0c000638110100348110104208100630f44a1c404600d04f06088a0c120f1e08820473c48222830453c18221030423c18220810450608df0c63c088a08024f04a04120f10a0411621020033c110104214188118609132204141f2820093012810483042810457c40800cc044), (150, 0x1010420c18811890112620414222860c710600f80a1831c41803490471020451002860c710518a09038b2001801424431810513c18040814221831c41403e01831c414034b0c60412c90440412480c60412070060c71041870d10e204142210200f804080343004046184440881050881), (150, 0xd2031810421002460861418237e22841804202840c034904404108300a10218b0622840c024f04a10204888608014f04404108406204629240a1c404600d04f2a00412a08df8891060083c78010478237e21850053c180408108f0600410460608df88418b0622440c02221820053c1), (150, 0x24044988105088a1831c500f80a1831c500d2411c10452411010421402860c710628340e2c80460050910c61020513c18010508060c710034b0c610204b2031840812050060c70c61834438810508840803e010200d0c010118730640d2031800414402460814608df889186010809183), (150, 0x20c18811890511a20414221c200f8070803460440410840070462818237e21001c91030600431480510062870c14608df8862871c042018a1c400d20018a1c304510018a1c318b0622440c020f04704116218a1c40020c188118a0511a20414221c200f807080346044041084007046), (150, 0x8df8861060053c180408108f0600410460608df88418b0622420088861030053c11010420c18811860d10e204142210200f80408034300404625229020504600d0608df8891c60083c18070811608df88918328424008f0600410440608df88418b0622470c020f0470411622460ca106), (150, 0x8840072420600431480510062871040518237e218a1c420042018a1c414034800628710404510018a1c41062818237e21c41804201c40c034604404108300710218b0622420088871030063c11c408114f0440410840620461d240a1c404600d04f2a00412a08df88914020f1e00411e0), (150, 0x458840800cf0440410850620462922901c504600d0608df88914020f1e00411d11a20411910e22420458237e224628420008f0600410460608df88418b0105e22841403da8841002462841015a224305a8820600402411c518288908020f10a10204588918a1050020c188118a0608df), (150, 0x39240a1c404600d0608df88a14024f0602820483c78010474468810463c480a0811608df8841400cf0601020423c18010412018237e21062c041788a1003da88305788a0c024628305a8820091020600471490510e204142010200d6a21030070c01011860a22820093c12810483c4281), (15, 0x101003481101042081006)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o10 : SymOk cfg_lem3_19 initF_lem3_19 4 c12 := by rfl
private def c23 : Cks := [(150, 0x5c61010c404019040d2c81831802c148475718304c24100818100538c6905c61010c404018d0922905c60c14521d05c60c13921105c60c12d06890c029a2420084171830075c60801520571820442015c608624314058105020058104d2c058104a380581047100006086181005041006), (150, 0x5c608110a05718218f40d28818318020130100b30469718304918100544f7505c61010c40401900522905c60c14521d05c60c139074c0c035d30200b48174c0812920505c60c12105c60c01d71820054815c608110905718218c40d2c81831802c13c469718304c24100818100544f750), (150, 0x1000062c22460802010401890c604049100604145119704140e00604139125704134b0060412d13170412880060412113d70411d618200244058608104b0060460c048a4171830514203c301080f0803920603c204d48441718304b48480f0812920505c60c12105c60c01d7182005481), (150, 0x463004811d70814475c201048741708138c0573c204d41a24610029a2460c02105c20070c11810424815c10412415c118f0073170c04520473170c14121d05c204e4841cc5c304d6891830084170801c30460410962442840012015c118a08e01f04141101f04135f040303049182047), (150, 0x3060802cc11a5c204908100640148a4170814521d05c204e41d30610035d3060c02d205d3060c12920505c20484170801c304604109205704104905704630048a41708144f1200414121d05c204e48480104d4844170812d068918400a6891830084170801c304604109205704104a057), (150, 0x38e01c18204d3011c104c2c018104b44070608129c1820092801811870cb01c04140e01c04135101c04129c0402440001880122905c20514203c61004203c60c03920603c60c13521105c204b48480f18304a4814170812105c20070c11810424815c10412815c118f49034a181180201), (150, 0x18708144b01c1870c140e0061c204e3807061c304d2c01870812d101c1870c12860061c21820110c604144b0dc1820503c41c104f38318104e38370608134c10704130b0c60412d10dc18204a7041830090c11810442801060860421810124401810512c070608140f0470413ce006041), (150, 0x24175c0862431810050410063c048441d08144605730205048141d08139074200d48774104774608015211d0411110dc0410c904c04109205d04104a05d04624130100b1810050810063091cf0c60c13c610c0c60c13022c370105038370104d44370104a7031830091000c6086101440), (150, 0x18104220058f08104900f0463004811d73c30511d73c30105cf0803920573c204d48468f0811c910f04114f11a3c20444437010433043c104230468f08104a0573c218b01a64f0c038f04d74204d4433c104b48135d0812921dd70204775c18300548475c0811110c604109205d702041), (150, 0x20304604110900418218109100604144e01f1820503c11c104f38018104e4407c608135f18200c7460802880060412080060461c23807c10504407c104d7c100c74100a1000062c21810050410062404403c105144f80105058f0802d10163c204a68f0801ce00604114b0163c2044383), (150, 0xf04144e31d0414173c200a64f0802110193c204738018104538064f08110e0c604108b0193c20412403c118f2473c318304f04e0df0414110df04135f0c60c031d0c60c02840031821820110c604144e0df1820503c41c104f38318104e4437c608135f1060c031d1060c02880c6041), (150, 0xc02880061c20481c018708608044318105130474708140f1070413ce0c60413a01060c034b0c60412dd1060c02880c604120304604110900418218109100604144c05d1c20503c11c104f38018104e80608034b0060412dd18200a2001810482001811870e004035d04028200018c011), (150, 0x28031d0864004403c105138c74105058f0802d10163c204a64f08020e0163c20473801810452c058f08110e0c60410880163c20412803c118f38c5d00c61014091cf0c60c13c280318300d74318300a0800c608610144018708144c05d04140e0061c204e8061c300d2c01870812dd187), (150, 0x72008129c80200910000620348a80104a4497c10494878010478060801521200411110df0410d10df18204248180104180100024180118c04604014104018b00e00c74204e3e00803465d00c02cc74200a25a4030083801974030474401810452c0197403044443181042200197403041), (150, 0x90c000620248a81f0812921e07c204781f18300548481f0811110c60410920607c204118181f0864113dd8e07c404906381f1840052c37200810cf10704108306381f0c638148a81f0812a07c60c01510c61c204444318104281f1871000450607c218704e01f04140b01c80204f440), (150, 0x1003c10031821820041870c02841830638020c52818e01061003c91070412480c60412030460411040041821810e38060c03c90470412480060412030060461c38e00803c100018e44f7638030490638060c014b0dc81f0c10cf10704108306380218706380200f4407207c304a7207c3), (150, 0x2818a008644b2578e00c10c18e02830093c12810488e01830053c72810421018e008628b2578e00c10cb2578e01840420a38090c02238060c014206380218902380a1840093c128608120f1ca1820433c41c10421018e00862802831830638020061c20c52830490c60c12428e00c6), (119, 0x1810050410063003ca81f08128f1e07c20478a07c610014f1207c20443831810423c181f08104606281f0c620144f80104e3ca80104a3897c10493c78010478a01830053c48010443837c10433837c608108f060041062802)]
set_option maxRecDepth 50000 in
private theorem o23 : SymOk cfg_lem3_19 initF_lem3_19 6 c23 := by rfl
private def c9 : Cks := [(150, 0x863c028f5c710045119f5cc0c140f1070413ce24c04138f70c0c035c30200b24130104a2441c10495c70801920571c20452473010442c15c70863022c070105038070104d44070104a7010091000062031c10064811c10454841c10420c10060c41c10064811c10454841c10420c1006), (150, 0x5cd08634048429708144c11d04141204a5c204e29708034e01630204b48474104a3d70802091cc04109205704104905704630474100a04000624028f5c710044f7cf0c041f3c200e3013c104d3041c104c4437da3c304b3043c104a2441c10495c70801920571c204530a3c10442c15c7), (150, 0x4538c69008110b0571c21900120475c20511d708040e0193c204e3c474104d38364f0812d211d04128f5c200830a3c10424815c10412415c118f00e0c95c20513865c10503c434104f25734300e5cd08031205734204b38c5c104a4403d708114f5c20043d71c30024403d71c30412c1), (150, 0x7c908140f1070413ce18904139119f24204d3041c104c3d924300a6490802171c20064815c708114610904110b0571c21890ce01f04141101f04135f04030300018b00f8100c046040200f30169008138f11d1c204d3041c104c3046900812d211d1c204a3d71c30085c70801920571c2), (150, 0x4144f7cf0c041f3c200e3013c104d3041c104c3043c104a2441c10493d71c30085c70801920571c204530a3c10442c15c70863c038631708144e19704140f04a0413ce0cc5c204e3895c104d30128104c4403d708114f5c20043d71c30024403d71c30412803d7086280446241051386), (150, 0x18908704019204704115210704108304018f0121107420511815cc08141205074204e41d08035d1c200618130104548474104444370104324130104248174104128174118904c0402c704019204704115210704108404018c08b01c04140e01c04135101c04129c04024400018801130f), (150, 0x401920470411521070410830401890120475cf0c14475cf0c04173c200e4815cf08135119c04118910f04114f11a3c20444437010433043c104230468f08104a0573c218b01a64f0c038f04d74204d4433c104b48135d08129124f04115211d70204444c3c104248175c08104805d702), (125, 0x1c10064811c10454841c10420c10062c038c74104e1815cf08134f7c200c35d08028964f0c020e19f04118c05d1c20453047410443837c104330474708108c05d04104b00d74218f04e01f04141101f04135f04031d04028400018b047)]
set_option maxRecDepth 50000 in
private theorem o15 : SymOk cfg_lem3_19 initF_lem3_19 7 c9 := by rfl
private def c20 : Cks := [(150, 0x8138f05d30204d0c130104841a0801cf11a04110c58200320031608618124100844f5da24304308100614248741a24305148441a24304e41d30300d74c0802d06890c029a2420084816890811d211a24204420168908630214058105020058104d2c058104a0c0006084241008041006), (150, 0x1d06890c145080f0c04203c200e48180f0813520506890c12d06890c029a2420084816890811d211a2420442416890863c169068910175a24300c58200958205724205904158100c04024124514124100844c6906891011913da41a2440430c10064003c435a08144c05d3020503c135a), (150, 0x2430023015c10412803570863022006410502c064104d38064104a0c00061422410080410060c025624300c58200658200c24205a04158100f04714c05789624401144968105038024104e1813c104d2c024104b1843c104a5da2430041c02411860490402113d76890c10c2040185052), (150, 0x58908121211a0411c610904109205704104a0570461804811d70814475c201074f08039205d3c204d4813570812cd5c200a5c90802120572420471842410424815c10412815c118f00c10a5c205124168c08140c04a5c204e30168c08134304c04120c0572420473d908018d5c20043d9), (132, 0x90402010401860121d06820511815c908141211068204e2415c908135205068204b41a08029211a0411110d90410c604904109205a04104a05a04618124100804100614048735708144911a04141210d5c204e30468104d4813570812cd5c200a440)]
set_option maxRecDepth 50000 in
private theorem o17 : SymOk cfg_lem3_19 initF_lem3_19 9 c20 := by rfl
private def c0 : Cks := [(139, 0x4812810484842810454872810420c100619034a18404600805118c5ca0c144911a0414110cc5ca0c138c11a04134c5c200b48468104744f5ca0810920570410480570461814812810484842810454872810420c10060c24812810484842810454872810420c1006)]
set_option maxRecDepth 50000 in
private theorem o2 : SymOk cfg_lem3_19 initF_lem3_19 10 c0 := by rfl
private def c4 : Cks := [(150, 0xc035d30200b48174c08129211d30204748774c08110805d30218210004018f0121cd04115228d04108204018601100c3420511815c105038030d08139101c30204b3015c104a44370c08120f0570411d119c30204558c34300424030d0860c248734104548a341042081006343000006), (150, 0xc181074c1015dd30300958200658205a30205904158100f04030124514144c5dd30304638c5dd30304308100620076270f10044b25a04140e00c0412cf04d68204a38330104848135a0811dd80f0c010700f04618144f69d30304304100614248441d3030514203c301080f08039074c), (150, 0x8204019000004018601d70f0c044b25a04140e00c0412cf04d68204a38330104848135a0811dd3c200438930104238070f08104900f0461810010061404403c10512065c105038030104b30129708128e0cc04120f04a5c204738630104548129708111f3c20024407cf08104a00f046), (110, 0x122900411523500410820401860065c201148129708138a5c200d44064c0812cf11a0412910d93020484846810472473010424815c10412415c1186052290041152350041082040183092290041152350041)]
set_option maxRecDepth 50000 in
private theorem o8 : SymOk cfg_lem3_19 initF_lem3_19 12 c4 := by rfl
private def c1 : Cks := [(35, 0x48734104548a3410420810060c148734104548a341042081006)]
set_option maxRecDepth 50000 in
private theorem o4 : SymOk cfg_lem3_19 initF_lem3_19 13 c1 := by rfl
private def c2 : Cks := [(29, 0x48d4010420410060c148d401042041006401000006)]
set_option maxRecDepth 50000 in
private theorem o6 : SymOk cfg_lem3_19 initF_lem3_19 15 c2 := by rfl
private def c8 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o1 : SymOk cfg_lem3_19 initF_lem3_19 16 c8 := by rfl
set_option maxRecDepth 50000 in
lemma all_lem3_19 (a : Nat) (ha2 : 2 ≤ a) (haL : a + 1 < 19) (hf : testEdge initF_lem3_19 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_lem3_19
    checkTreeS cfg_lem3_19 1 (addEdge (initPathM 19) 0 a) (addSymForb 19 a prevF) t = true := by
  have haU : a < 18 := by omega
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c19, o20⟩
  · exact ⟨parseTreeS c12, o10⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c23, o23⟩
  · exact ⟨parseTreeS c9, o15⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c20, o17⟩
  · exact ⟨parseTreeS c0, o2⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c4, o8⟩
  · exact ⟨parseTreeS c1, o4⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c2, o6⟩
  · exact ⟨parseTreeS c8, o1⟩
  · exact absurd hf (by decide)
def cfg_tip1 : PTreeCfg := { L := 5, C := 2, targetEnd := 4, kDom := 1, hasDom := true, mode := 1, reqY := 5 }
def initF_tip1 : Nat := initForb0210 5 4 false
private def c53 : Cks := [(11, 0xc1045101000006)]
set_option maxRecDepth 50000 in
private theorem o32 : TipOk cfg_tip1 initF_tip1 3 c53 := by rfl
private def c52 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o61 : TipOk cfg_tip1 initF_tip1 4 c52 := by rfl
set_option maxRecDepth 50000 in
lemma all_tip1 (a : Nat) (ha2 : 2 ≤ a) (haL : a < 5) (hf : testEdge initF_tip1 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_tip1
    checkTreeS cfg_tip1 1 (addEdge (initPathM 5) 0 a) prevF t = true := by
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c53, o32⟩
  · exact ⟨parseTreeS c52, o61⟩
def cfg_tip2 : PTreeCfg := { L := 8, C := 3, targetEnd := 7, kDom := 2, hasDom := true, mode := 1, reqY := 8 }
def initF_tip2 : Nat := initForb0210 8 7 false
private def c58 : Cks := [(70, 0x60c20450810001c11870060411470450030411430460411020030461801c3081147046044041185003041142003046103000006)]
set_option maxRecDepth 50000 in
private theorem o33 : TipOk cfg_tip2 initF_tip2 3 c58 := by rfl
private def c62 : Cks := [(32, 0x6102045181000101187006041147040004046182000006)]
set_option maxRecDepth 50000 in
private theorem o42 : TipOk cfg_tip2 initF_tip2 4 c62 := by rfl
private def c50 : Cks := [(26, 0x31820450801060811410800060461c1000006)]
set_option maxRecDepth 50000 in
private theorem o44 : TipOk cfg_tip2 initF_tip2 6 c50 := by rfl
private def c56 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o41 : TipOk cfg_tip2 initF_tip2 7 c56 := by rfl
set_option maxRecDepth 50000 in
lemma all_tip2 (a : Nat) (ha2 : 2 ≤ a) (haL : a < 8) (hf : testEdge initF_tip2 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_tip2
    checkTreeS cfg_tip2 1 (addEdge (initPathM 8) 0 a) prevF t = true := by
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c58, o33⟩
  · exact ⟨parseTreeS c62, o42⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c50, o44⟩
  · exact ⟨parseTreeS c56, o41⟩
def cfg_tip3 : PTreeCfg := { L := 11, C := 5, targetEnd := 10, kDom := 3, hasDom := true, mode := 1, reqY := 11 }
def initF_tip3 : Nat := initForb0210 11 10 false
private def c36 : Cks := [(150, 0x2860862852030c00422411c30812480060412020060461c32000c10481400c10450c11810440c00c11862871030070480031020481400c408114200310218a28710300a0480031020481400c4081142003102187089044041248003041206044041185003041144003046105000006), (150, 0x4808018308618a1c40c02812000c40c30481400c40c30450800c40c31840c91070412480030412050030411430030461c62020c010604424710a0c604108000918218504000a0c218a1811090c30442411062861010420002430862852030c00422001810480c12430811c2006046240), (150, 0x24118a18110908110904418a18314104200024118a1480c30010880060c20480c12410470801830861822000c10481812410471400c10451842410441000c11892850030051840430041400c91c30410c00091c21890400070462800002860c318a1480c30010890470412480060c2), (150, 0xc11430031030c61022000c10481400c10450800c11861880030041811091c42850410800091830c608100010a0861400000c90c31850c81430010430490c20470401090c31842050c30010c00090c21820c000a0462800000c90861432050c00410c12410470401090861081430c0043), (51, 0xa1420c01461010c01050032470c40410c00091c30c61c02000c40c30482000ca0811c5003103)]
set_option maxRecDepth 50000 in
private theorem o43 : TipOk cfg_tip3 initF_tip3 3 c36 := by rfl
private def c37 : Cks := [(150, 0x1871880c30010480c604108100918218504904404108100a10218a00604114204304910204518124408104200928910418a0c60430010880060411480c60410820091021890090471020450402860c710518a0880030050890440412480c60412020060c71041870c0004046184000006), (150, 0x1840811480c61020410802411860c00040462460442470c12022400c01420002460ca1051890460440410810070462801c910304520120018a1c304504018a1c318a0460440410810070462402411c10452411010420802860c71062832010c01422031840812010060c70c6183000101), (150, 0xc00812031840810410091840c61412411010420402811860c00040462821800c02021c00c01421812410471811010460802462841062801c908114804800628710404504018a1c41062811811010420401c40861c01840811410430490411460490410820092890c62821800c0082200), (76, 0xc60430080c70430050860491020470402462831891811091c41012032410c01420002460ca1061812411c408114904404108200a0461c6200)]
set_option maxRecDepth 50000 in
private theorem o50 : TipOk cfg_tip3 initF_tip3 4 c37 := by rfl
private def c57 : Cks := [(150, 0x1060860432001810480c12410470801811890080c60412030460411020072860c60c12441c104204028608628000028318318a0c124318304908000318218200904418204304028418318a0491070412480c60412030460411030041821810c90470412480060412020060461c3000006), (150, 0x2030462820470801811830091060c11410480060412010060461c10001ca08608300028118a1880830041880c30010880c604108100904628604424710a0c61c11062030c004200024118a2411c31830470800031821821880830040400090462812031810481812410470c11810440c0), (68, 0x1880830041880c30010880c604108100918218524110628304828708300708800628204104018a086089044182041088006041)]
set_option maxRecDepth 50000 in
private theorem o39 : TipOk cfg_tip3 initF_tip3 6 c57 := by rfl
private def c59 : Cks := [(150, 0x2800000c90ca1c51820050830080461090411010042432871460450800c02030002432871062850032420450850030022860430010c00090462812000c70812061090410850031c20410c00c70860c60442420481891030010800091832841c618a0400041c21820c0007046242000006), (97, 0x61010c02011842470810810042432841850000032432841841830430080c00090ca0c61801c910710114804800628204104018a0860810001c118308904704114910704108200a046)]
set_option maxRecDepth 50000 in
private theorem o31 : TipOk cfg_tip3 initF_tip3 7 c59 := by rfl
private def c47 : Cks := [(150, 0x1c100024a0860801812410471811090811820071090c60420c12410470401090861000001062431872411c31891010410c12410470400c62431860800062421820030490411c10041c90c61801400c72430470400c72431850860490411c6109041102007242181100009046281000006), (37, 0x50c00c01c10001832431820450032420430400c9086140184243045)]
set_option maxRecDepth 50000 in
private theorem o53 : TipOk cfg_tip3 initF_tip3 9 c47 := by rfl
private def c29 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o28 : TipOk cfg_tip3 initF_tip3 10 c29 := by rfl
set_option maxRecDepth 50000 in
lemma all_tip3 (a : Nat) (ha2 : 2 ≤ a) (haL : a < 11) (hf : testEdge initF_tip3 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_tip3
    checkTreeS cfg_tip3 1 (addEdge (initPathM 11) 0 a) prevF t = true := by
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c36, o43⟩
  · exact ⟨parseTreeS c37, o50⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c57, o39⟩
  · exact ⟨parseTreeS c59, o31⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c47, o53⟩
  · exact ⟨parseTreeS c29, o28⟩
def cfg_tip4 : PTreeCfg := { L := 14, C := 6, targetEnd := 13, kDom := 4, hasDom := true, mode := 1, reqY := 14 }
def initF_tip4 : Nat := initForb0210 14 13 false
private def c31 : Cks := [(150, 0x481400c408114300310218d34a1c410034c28710400708b00310204b2000c40812050031020450c00c408628d28710400d30a1c41002822c00c40812c80031020481400c40811430031021870cc04404130b0030412c9044041248003041206044041185003041146003046107000006), (150, 0x1831890000043460c620200034608634030128608120100d2860c634c1c500400c08000a18218a14b2031000433011c308130b0060412c90470c204920018104810018118714b0030412c800304120500304114304604110400304618d28710400a34a1c41001c22c00c40812c8003102), (150, 0x18d1811090c304414a2031000432c02430812c304c18204a0802430863000003490c318d1811090c304424110628610104330128608130b0090c204b0802430862852c80c400110b0060412c80060412030490c20470c01811890061070c40452012c00cd1830442000cd1830410800cd), (150, 0x20018104824730a0c30470c018118c00000d2460c63462c80840041811091c428318104330128308130b00918204b08024608614300028308628b2440040072c91841000422c624434610110100c2430c620100034608634b2440040073011c93490c50443011091cc1850410c000c182), (150, 0x2c80c40010cb00918204b0c130308128200918218914b2031000432c018104b18130308128800604120610c0c204710018118c00c04a0c204830428308114200d2830c634500330a0c404b3011090cd18504834a1c31001c32c02433461011010090cd18418d14b2031000422c018104b), (150, 0x10c18318718b20210010910730a1cd0c604110000c1821850c000d0c218d0000033030c620904710c0c40443011093461010420c13030812810043030c61c90473030c110c10724d18404110000c0c218d2411cc0c30442c91c31000422c324734918504704030308634c0472460c1105), (150, 0x3481401002072440440072000cc2861011080c630a18404110000c2860c61421400cd0c30472000cd0c30442c00cd0c30410c00cd0c31892c90c01001c62c80840042c91c31000430003091831850400043430c62000000cc18318818b20210010904430a1cd0c604108304c18204a040), (150, 0x470412480060c204810018308618d28710400d30a1c41002822c00c40c304b2000c40c30481400c40c30450c00c40c318410c10704130b0030412c91070412480030412050030411450030461c01400c40cd0c50472c01810452000c40cd0c50442c00c40cd0c50411000c40cd0c5188), (150, 0xc104430128308130b0091c204b0802470862430001c118a0033460c40451012c01841c304b2000cd1831012880061070c12030061070c624000010d1831062020003460c318d00c04a1830c120100d2860c418d3071421003020002860c318a14b2031000433011c104c2c01830812c9), (150, 0xc218a2c90c01001412c624708110b0c91c20410803091c318804c04704114100d0c21890c000704634910c2830c13012411c104504028308634d1c508400b14b2031000422c024d28310120100934a0c418d04904704114100a0c218c34a14010034a2c500400518b101100105003247), (150, 0xc01830861842c00c104b2000c10481812410471400c10451842410441400c11890090470411410033070c620d2450040051891011001080063070c10440003070863001ca30a1c504520024504400524110c28710110910730a1c404110000c2870c624130128708120c04704114200d), (150, 0x3460c318d2c91021001cc04724d2440443011091cc1831810430003060c318d1811090811052880c40010cb0090412c304c1830c12820090463000003490863460442420442411062860c50410cc04a1830c130b0090412c20090462852c80c400110b0c90412c80060c20480c1241047), (150, 0x30428308114100d24218d00000d0c90c634a18500400c08000324218500c04424204604034424318d0cb20510004230428308130b0c90412c30490411c30042421842c814310004430128308130b0090412c200904628b2440840072c91841000422c62443460c5044040309086201000), (150, 0x1c800634324404408018d0c910634c18500400a08000324218524110c0c304724110634424504108000c0c218d0cb2051000422c324104b1813030812830490411c30042421842c81431000442c024104b0c13030812820090463052c80c400104b0c90412c30490411c200a3490c6181), (150, 0x904628b24508400b0830490411480063430c110b0063430c10430063430c61803042430451052c80c400108b0090412c10090462810001cd0c31850c000d0c218d24110c0c30472441cc0c30443011063491010432c32410450403030863482c70c400b34a2031002822c018d0c9101), (150, 0x28118634a1c410034c28710400708b0031030c12c80031030c12050031030c11430031030c610530728104c2c00c104b2000c10481400c10451000c118a2c91421001cb24608400418110c2843431810432c324104504030908620d28500400530110908110c1072420410cb0090412c1), (150, 0x20c10a04114200d28218d1400cc28304b3011090cd18318120d2870c40070cb0090cd1831411010090cd1831463452c80c400108b0060c204b2001830812091cc2820470c01830863000003491831063462c80040041811091c42850410cc04a04130b0091830c12c20091830c6143000), (150, 0xc610b2050c400110c04a04130b0090c204b08024308624d1c500400b14b2031000422c024d28304804024d28318c0400070c218d34a14210034a2c508400518b1011001050032470c404110c04a04130b0091c30c12c20091c30c618910c28204c0c90470c204504028118700c04a041), (150, 0x4000a0461823012810483042810450803430863452c80c400104b0c90c204b0c12430811c200a3490c418604c10a04114100d2430c634000034324310634c20300400c0800032430c61403011090c30460403442431063432c814400108c10a04130b0c90c204b0c12430811c3004243), (150, 0x1830812c604c0412880060c20481843010471001830861832c00c104b24130104a2000c10482443010471400c10452473010441800c118c3481401002091c40440073481401001491840440041400cc28304114000c2821893471401002c120018d0c30442c018d0c304108018d0c3185), (150, 0xc0462400000cc08620904710c0c110c04424d1831410420c130104a04010c0861c90473020443041c93460c504110000c0463490473020442c91c31000422c32473491831811c100c04634c0472460c404414b2031000432c02460c304b0c130104a0802460c318914b2031000432c0), (150, 0x31cc0c62032c81440010c604c04128610c0411c20073021842c814310004500030118d2880c01002810000c90c31850cb20510004118130104a1843010470801090c31842c81431000430c130104a0402430863490443020472441cc08110b2050c400110b0090c20482c3243081142), (150, 0x610c0c614b0c914400104604c0412860443020490801c43031842c81431000430c130104a04010c0861c000010630318a3011c318c10110c10a0c630404108304c04128100318c0c624200018c0861480cb18400104304c0412810041cc0c624b0c91cc28d0c60410450031cc0c1281), (150, 0x1000410c13030812810041cc0c41892c324730a3450410450031cc0c404a0400c73031062032c81440010c604c0c204a1843030811c20073030c610b2050c400114000c0c218214000d04634620300400a0400060cc0c61411400cc0811810033021882880c010028c044184304049080), (150, 0xc11810033030c62001843031011442ca14310028200030a3431852c32451000411813030812860443030c124200710c0c41842c81431000430c13030812810043030c61c000010630310628c0470c630314110800630a34404108304c0c204a0400c630310624200018c0c31852032c6), (150, 0x31031cd1462811400c734304b2000c73430442000c10422c00c73430411000c73431890000033060c418818b20010010904430a1cd1410420c13060c304a04010c1831061c62c80040042441cc28734504110000c1830c60830001cd08614620308400a0400060cc0c4185045003303), (150, 0x2c00c40c304b2c318d0812880031030c120b0063420471400c40c30451400c40c318410b0030412c800304120500304114300304618030424310114414b2031000422c02430812c10090c21820400041cd0c628c0470c20420450031031cd1412c80031031cd14110b0031031cd141043), (150, 0x3420442c018d08104200634218504000a0c218a34a14210014c0442430c110c1072430c10432c02430812c10090c218a2c91401002c20c12430811480063420442c018d0810430063421890090470c20450400cc1c310620d2450840051891011001080063070c404110000c1c30c61c0), (150, 0x471400c40c30450c00c40c31843012830812832c00c104b1400c10450800c11862c90c21001c62c80040042c91c310004300030918310608118110d08128100710d0c614b2450040072c918010010604430a10d1410432c324308114100c2430c608300010d08620d1c508400b048006), (150, 0x2000cd08110b0033420410c00cd08618d28710400704b0031030c12cb00334204a2000c40c30481400c40c30451000c40c318410b0030412c800304120500304114300304624b24308400504b1891c30c110b0c91c30c104200c2470c41873012831031012812c00c40c304b2c0184343), (150, 0x30a18334504520224504400524110c2870c50442441cc2870c504110000c2870c418a0400070c21870050031033440472c01830811480031033440442c00c40cd1010440031033441883481421002072440440072000cc2860c504420318c2860c504110000c2860c4185085003342047), (47, 0xd2050840082471011001cd20508400524610110010500330a0c404114000c2830c6280)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o38 : TipOk cfg_tip4 initF_tip4 3 c31 := by rfl
private def c38 : Cks := [(150, 0x3011c408130b0060412c904710204920018104810018118d00d28418404534210c1c400c08000a1060c604d28700400d08c04710204c2c018104b2411c40812480060412040060462822c80040050cc04404130b0c60412c90440412480c60412040060c7104187140004046186000006), (150, 0x30110104204034928910518d1cd28410034904418204508b18910204b04018928910518208b00928910404b0c12440811460491020410c024a2441062832c604400110b00910204b2001810452031810420c02440862400cd10610114900434418404520200034418318134a1c0100282), (150, 0x2c80c60410830091821850c904404108100a10218a24110c18304704b0c604108b18910204108030608614130110104204034910318d3012860812822880040022411060810430c12440811c100604634b24504400708b00604114b0c604108b1891020410c030910318c0c1306081141), (150, 0x481843040811c400604630030128408120c10a1020453011010420c034a10318d34a1c01001c12c318104b2031810480802833461063422c80040020cc1c11000432c018104b20018104824730a1030470c018118c00c04404108100d2460c63462c80c400108c04a10204c2c0246081), (150, 0xc11482c318a30428d18704108000c10218708b0c60412c90440412480c604120300a3460c634324704400b04904c10204a2443040811c200918d24614634328604400108b00918204b0c13040812880c604108300918218908b20010008c04418204110b0060412c604c10204a200181), (150, 0xcd1040410c50033440c11cb0033440c10820033440c62422c900400704b0c60412c604c2460c128200c24710d1061850490440410810043440c620230800400a08c2401001c22c318104b2411010492031810480c03091cd1051850cc04404108100d10218d00000728d18418a003304), (150, 0x3423011c104c2c01840812c90470412480061020481001840862832c80440050cb0c610204b2031840812020060c70c61850001011873012831033441810411400c40cd1050472c01810452c31810420c00c40cd10518808a2401001c12c318104b2031810480803091c334418614c04a), (150, 0x18808c04404130b0062870c12c80062870c11430062870c62831811010420401c118900334418414114900434418414114808000d10610418234a1c31002823011c104c2c01840812c904704124800610204810018408634034a10610504534404c1c400c08000a10610418234a1c3100), (150, 0x18804c04704114c04404108200d1c218d00910204514a24600400208304c1c204818130708104200c34c1c418d2411cc1c304208b0091020482c324408114b1891020410c030708630030128708120c04704114200d18a1c418d20d2841003480031c910404508b18910204b0401c9103), (150, 0x1000432c024d28410120100934a10418d04904704114904404108200a10218c00c04a1020483011c10450803491832841863460442470c12022c90040050cc04404130b0091832841412c20091832841462431811010420401c118a2c91401000812c324408114b189102041080309103), (150, 0x10204818130408114904c1020410c030d30410634b2420040052c91001000832c024708120b0c91c20410803040862431811010420401c118c00c2840c11480891401002c22c02433471011410090cd1c418c04904704114904404108200a10218d00428c1c40452c23090040020cc201), (150, 0x24130408104300724d1c418b00904704114100624d1c418a14324010014124430424d1c50410403040862032411010492c024d1c304508024d1c318d0c81811002cc04724634a1c604508b00918d28714120100918d2871463412411c104524110104208028708628024708114204304c), (150, 0x8030918d10518c0891401002c230600400808a24010014300030918334418624130128708120c04704114c04404108300d10218a2c90801001412c318434410108b0c91c20410803091c318804c04704114c04404108200d1021890c60440410810070463400c130408120604c102045), (150, 0x24a24418d1cd2841003490441840c114230110104c2c624104b0801892891060422c024a24304b0c12410451812410420c024a24318a08b1801000842c024104b2001840811480c61020410c02411861400040462490473070c12c228600400808c2401001432c318d10304a241101049), (150, 0x18a0c604404108100710218724110c1841011c12c62410422c318408104200c1840c614130110104204034908634c04a1840c12890441840c10832880440010c30490411c100610218d2c91421001c22c32410452c62410422c318408104300c24218c0c130610304504c04404108100d), (150, 0xc120604c1c40c108200c34c1c414634904730710404108b00904120b0c904114b18904108300c1c40c63003012871030483011c408114c04404108300d18a1c414634834a10400d2000c724304508c04404130b1890412c200724218808b00628710404b20018a1c4101142006287104), (150, 0x18d24628418618130128408120c10a10204508034918a10518d08b1801002022c70040050cc04404130b1890412c60490411c604404118400918a10418a2c91431000412c32410452c62410420803090862013011c408114c04404108200d1c40c634024104514c20404400108304c1c4), (150, 0x810073440c614330110104204034408634c10a0c90c12811811010420400c90861422c60040023011c90810430c130408128100904634b2450840070c91811000432c02410482c32410452c62410420c03040863002c324104b20018d2462841812030490411cb00634918a106041100), (150, 0x28118614000404628b2450840072c91831000422c32410452c624104208030908620904418d10404724110c0c91010422c624104204030324318508a18010008c1072420410cb0090412c30463440c12820090461822c600400804b1890412c60490411c200c2441cd10618a046044041), (150, 0x3011010420c034a08634d2870c400704b0c610204b20318408120200a0cd1841463423070040020cb2011000432c01840812c800610204824730a0811c300610218c00c04404108100d24610418d18b20010008230128104c2c024610304b2031840810430091840c6143241101042040), (150, 0x10218d00c28204520324504400b08b0090cd1c41411410090cd1c41463411811010420401c40863003012810483042810453011010420c034918328518d1811091c41012032c90440050cb00918328404b0402460ca1061832411c408114904404108200a0461c0301281048304281045), (150, 0x34918a1412030491020472c018d24628504210018d24628518604c04a04120c10a04114c04404108300d24628418d0cb1811002032c70440050cb18910204b1812440811c200918a0c624010a3071050452c23080040020cc2411000432c024d28304804024d28318c046044041081007), (150, 0xc634d24408400b04b00634328404820018d0ca10114200634328418d2411c328304208b00328204b18430408114910c1020410c00ca08618028c1030452cc04a18d10a1412022c018d10a1011c100634428418d0460440410810042821850c904404108100a0463002c32440812c8006), (150, 0x10518900a3042840452cc04a18d10404108b0063440c10810063440c614124110104204028118608c04a04120c10a04114c04404108300d10218d2c318a30410120b00328c10404508910c10204704028c10318b00000a18d28418708b00634a0c120604404118800634a0c114300634a), (150, 0x8904404108100330218800604430204524110104208030934430518d2881801000820c130104a2001840811480c61020410c010c0861cb20600400210b0061020452c318408104200c04618500010118c18110c28304b08c1801002023070040050c910c2820471811010460803090cd), (150, 0x410810071021870080061020452000cc34c1010880c61020410c00cc34c1061c024610304524c0441840c108220018408120610c0411c200610218108304c04120604c04114904c04108300c34c0c634c0441840c10832c804400108604c04128610c0411c200610218d2c0246103045), (150, 0x14100934710418d0881801002cc04724634a1c41c11422c024634a1c418120100918d28710618d04904710204524110104208028710318a0091c40c114104304c04120604c04114904c04108300c34c0c634b0c90440052c91031000432c02471030482c32471030420803011890c6044), (150, 0xcb1811000430c130104a04024408634b2450440070891801000832c024408120b0c91020452c624408104300c0462400c13010481813010452413010420c01c934710518b00904710204524110104208018934710518a14024310014124430424d1c418108100c0462032c024d1c4101), (150, 0x4508018d0ca10518d2411c32841010422c00ca10304b1843010452443010420c00ca10318600a3020452cc04a18d10a10604808b0063442841411c100634428414634118110104204010a1031850c904404108100a10218a3042832441012811811010420400c91031853011c9103042), (150, 0x808a1c010014324130104a24110104924430104718110104610030934410634b0c628c0c120b00328c0c114224430104718110104608028c0862c018110104204028634a10518708b00634a10404820018d28410114200634a10418d3491011002c12c018d0ca10504820018d0ca105), (150, 0x1853012833430420c50033420472c00cd0810420033421890cb2411001c12c31840812c604c24610404a0803091c43451850490440410810043421880cc20110028330904400708b0c610204b20318408120200c2473441850cc04404108100d04618500010118d0891801002c2286004), (150, 0x34204a1811010420801c408620904730710404b18a1011002033090440050cb0c634204a04030918d1061833011c408114c04404108200d0461cc04a0c40cd1410811400c40cd1011cb0061020452c31840810430031033441880ca2411001c12c31840812c80c61020480803091c3345), (150, 0x2820091021860cb1811002012c62440812c604910204708030910734518a0460440410810073421850cc04404108100d04624324504400b18c1011002032890440050c000c2460cd1462811811010420401c408624b0c904400504b0c91c40c108b0c610d0c104200c247104189046044), (150, 0x4100634218504904404108100a10218608c04a10204830428408114c04404108300d04628b2450440072c91801000822c324408114b18910204108030910318824110634304724110c0c910504208b18910204104030324410614c1072440c108a1840440010cb00910204b0c118d081), (110, 0xc91811002c32860440080ca1c110014324130408128910c10204708030934318c18110c2841012c33060440080cc1c110014324430a1030470403090cd10624028c10a1050452cc04a18d0c10822c018d081)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o35 : TipOk cfg_tip4 initF_tip4 4 c38 := by rfl
private def c35 : Cks := [(150, 0x1060c62812c31870812c80c61c20480801061c318d24730a1061013012411060810c100a1060c63412c31870812c80c61c20480801061c318a08c10704130b0c60412c91070412480c604120304604110500418218110c04704130b0060412c90470412480060412040060461c5000006), (150, 0x18304908c1ca1870c130100318218a00334318404524010d0c610114808000d0c60c634034a0c610114d24730a0c610130200028318318a18430318304c0c12431830491000031821840cb0061c204b2001870812020061c218230128334418504904c04a1061c40483011060810c200d), (150, 0x1c40430cc10704108100d18218434a1c31002822c01870812c80061c204808018708634d28704400d0c12431871012423072860813010031870c610d2870c400d08b0061c204b2001870812020061c218a18430318304c34a1c51002830490c60c12430000c608634d28714400d0c1243), (150, 0x18c00c0441820430403490863462c808400408c04a1060c130b0090412c20090462832c318104b2031810481812410470c11810441001060860452c018104b2001810480c12410470c018118924730a0c61c504a0400031870c62430490c61c40430491070410810043460c620610c0c6), (150, 0x18704418b20310004330128318304c2c024104b08024118a2411c318304710000318218214b2431001c118130908128100c24710d1061c62013011060810c100d1060c634424708400b04904c1060c128910c1060c11c200918d24418d18a2021001022c024104b0c130418304a080241), (150, 0x4330128608130b0090412c80c604108300904628b24508400708b1c01001062c80c40010c000c24218804000d0c60c63422c70040042411cc0c61010422c32473491011c100c0c60c63422c80040043011c90810432c024104b0c130318304a08024118c00000d24218d1811091c4283), (150, 0x1820c000d18218d18110c1830473011c93491011062c80c40010cb0c604108100c18218d18b2021001062c80c40010cb0090412c304c18204a2031810420c024118c00b0c910a18404b2c018d24304720018d2430440c018d24318204c1ca1820430403490863462c808400418b203100), (150, 0x18104b2001810480c018118a2c91421001c904730710d18604418b2031000432c31810420403090862062c80840043011c90810422c024104b04024118a04b0c60412c80c60412060490411c304604110400a3460c60c62880840043011093461010422c024104b18424d18304a080241), (150, 0x863452890c400704000c2470cd1061c63412c318104b20318104824430a0811c304604110400418218c00c04a04120100d1ca0c634534a0c400d2000c72441ca18110230128104c2c024418304b08024418318708c04418204c0401ca0860832411060810c100a04604530428104c2c0), (150, 0x18130318304304c04a04120100d28218d34814010020724404400720318c2830442000cc28304110000c28218d3071401001c20000c608630d28708400d24110628304828b1c21001c32c018a0812c800628204108018a0860c300028118200c04a04120c0441820433072810420c034a), (150, 0x4110018d2461060c130728104204034918318d18b2021001062c80c40010cc04a04130b00918204b2031810420c024608624d28710400d0c124318718504908c1ca04130b0c60412c80c604120300318718418134a1c21003422c018718304b2001871830480c11810420c0187183187), (150, 0x30104710018118c3480c010020724404400720318c2830442000cc28304110b0c604108100c28218930110628d18504104800628d18404b2c018a34610110200628d18418204000a0460c23012810483072810420803460863402c324428304b2c018d2461011c3046041088006349184), (150, 0x318218214c2031002853090c40070890441820490403091cd1061863462c808400404304c0412810091060c634904430204708b0091060c120b1891060c110200c0462422c318104b24130104a2031810482443010470c11810441401060860442c018104b18130104a200181048184), (150, 0x24110c28734318704418b2031000420c130104a04010c0861c910730a1cd0c61c11062c80c400110000c04634b2450440073011091cc10110c04724d2431860410c000c0463422880040041811090c61010432c024318304b0c130104a08024318318930428318304a3011c3183047100), (150, 0x862062c808400418b2031000420c130104a20318104208010c0861c62c808400418b2031000442c318104204030118d18110c0811c62c80840043011c93491850410cb0c604108100c0463462c808400418b2031000432c02460812c304c0412880c6041083009182189000003302188), (150, 0x2c018a34304108018a34318a04b0060412c800604120304628d0c11cb0c628d0c10440060462400002860862800cc1061011482c318a30428d18110200030418318108b0060412c604428d0c12480060412030060461c300028d08608500034118d2c32433030420480033020430400cc), (150, 0x830091821893041c934304b34a1c210028c04424d0c120d28708400710b00934204104024d08608c0441820410cb0060412c604934204a2001810480c124d0811c40060460cc0472460c11062c80c400108b00918204b0402460861410001ca34318a30110628d10110120018a34304b), (150, 0x1c124110d08128100a10d0c608300010d08620b0c90cc1840430480033060c10810033060c62062c808400418b2031000420c13060812880c60410820043060c61c62c808400418b2031000442c318104204030608614c04424d0c110a18304400108b00918204b18424d0812880c6041), (150, 0x18104b2001810480801811892c90c01001c62c80840042411cc1c43450410cb0c604108100c2460c614b2450440072c91811001022c62443430410403090c610608c04a18204a2411060810432c018104b0c124434304708018118300c24418404504c04a18204a08b0060412c1006046), (150, 0x1871831873041c90cd1012cc04424334404834a1c21001c32c024334304104024334318a0031033440452012000cd08110b0033420410800cd0861c20000c608608d28714400704000a0cd0c62813070c400a0400060c71061461c22c318104b2031810480c11810440c01060860442c0), (112, 0x3481421002072440440072000cc2861011080c630a18404110b0c604108100c2860c62891cc28318718604a04b0c60412c80c604120200318718418104b0061c60c12c800334204a2001871830480c1181042100)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o52 : TipOk cfg_tip4 initF_tip4 6 c35 := by rfl
private def c32 : Cks := [(150, 0x1070c120904c1070c114604c1070c104300c34c10714634b24608400418b2441000432c02410482c32410450803041c318c00c04a1070c120c04704114200d2460ca1071c634604424204818b2441000432c02460ca1071812c10091832841c618a0c00041c2182140007046244000006), (150, 0x420803431c318d34a18110034500324204508b14010008a2c604400110c04a0c70c130b0090412c20090462822c00c70812c80031c20481842410421400c70810440031c218318b2441000412c32410452c31843441c50440803090862013011c10450403441c318d00904114404304c), (150, 0x3091401003020000c90ca1c518200c04a1c20483011090ca1c50430803442432871863402c508400808c10704130b1890412c610904110300424328714604b14200400810c04704130b0c90412c20090ca1c418a3491811000412c32410452c62410420803090862013011c10453041c1), (150, 0x90460830c130708120904c1c204418130708104300c34c1c418d1891011001091830440010cb00904120b0c904114b18904108300c1c218c08b1401002012c624104b18424104408028d2432871860c130128708120c10704108200d24328714634030128708120100d0c90ca1c618d), (150, 0x1c618a08b1401002022c624104b2c024d1c30451842410440c024d1c318308c04704114c10704108200d1c218d00904114130110908120218424104204024c34c1c51850090411452c21401002021842410440401cc34c1c518324110c34c0c918114c1072420410880c630d307141101), (150, 0x3480031c91071410423011c104c2c62441c304b0801c91071062022c018a0812c800628204108018a0860830001c118310904704114910704108200a04628b2460840042c91831000422c32410452c62410420803090862052c30040082411cc0c624d1c704108b0c90412c100c0c624d), (150, 0x810b0c91c204b04024328318600c04a04120c04704114c10704108300d1c218d30110628d18a18120120018a34628504b2c018a34628504508018a34628518d30110628304808b00628204b2473070810880062820410c018a0863003012810483011c104508034628318d20d282100), (150, 0x28d24328518304c04a04120c04704114c10704108300d24328418d00c04a04120c0442432840433041c10420c034424328518d18b1011002022c62470812c61091c20420801090ca1061403012810483011c10453041c10420c034324328518d3091811003020000c90ca10610b183044), (150, 0x3401ca30a1011482441cc28304524110c28304218914110004400030a0863412c00c70812c80031c204818430a0810850031c20411000c70860c624404400b08c1001002062891040010c000c2460cd1071c63410001070860830001c118c18b1011002012c62470812c61091c2042080), (150, 0x4804024d2831861480c01002cc04724634a1410422c024634a10120100918d2841820400070460c23012810483011c10453041c10420c034a0863400000cc18334718608904430a0c12c030508400808610c28204404010c18334718604910730a0c12cc14200400810000c183347146), (150, 0x30104508030d30318d2411cc0811022c02441c30482c62441c30452c32441c30410c03011890c00041c21821400070463000ca3071011412c018a30710120224730708108100a3070c62c00000c934a10608028730710114b04b0c934a0c12091cc1c204408010934a1060432c024d283), (150, 0x31c20482473010421400c70810440031c21832411cc0812c228400400818c2441000432c318d10710128100c2463441c618d00428c0c114b14c2031001463091040040cb00934a10714120100934a1071463412411c10450402841c318a0091070c11412891801001020c1301048181), (150, 0x52440801000832c024708120b1891c20442c324708104300c0462402411c10452441c10420800cc08620800630204508914010008d24604400110000c04634d1c404400b0cb2011001422c024d2831c504804024d2831c518d04904704114910704108200a0c70c62822c00c70812c8), (150, 0x8904704114910704108200a1c218a3041c91c304524110c34c0c91c70410880c630d3040420402470861002470811412c61011002022473010420401cc34c1060c02470811453011091c30480891cc04110100930d3041810c304c04120604c04114904c04108300c34c0c6349142004), (150, 0xa1cc0c114b04b0c934a1c404824730104208010934a1c518500000324d2871461032c024d28710120100934a1c418d30110628d18a1c704804800628d18a1c604b2c018a34628718104200628d18a1c618d3011062871012022c018a1c304b20018a1c30452473010440c018a1c3183), (150, 0x4108200d04634b0c90cc18d1c604904800330634714128100330634714608024508400b00a14210020224130104a2441c10492473010440c010c18d1c51812450801002ca14200400810604c04128904704124200c18d1c418d00328c0c11452c018a3030480891cc04110100a30218b), (150, 0x4b04030318934518a18b1011002022c62470812c61091c20422c024d08104300934218900610934204818124d08114b1893420410c01c934318b00904704114100624d0c628304918400104910c1093440450403041c31880cb00934204104024d0860830001c118310c04704114c107), (150, 0x4208010d08620624404400b18a1011002022413070812891cc1c204208010c18d10614b0c90cc18d1412412000cc18d1012810033063441842460c11002ca18304400810604c1c204a04030634318600904704114910704108200a1c218a18b10110020904730318934604508b0c91c2), (150, 0x1000c70860c030a1071011481891011002c22c024334304104024334318a0400041c21820c000704624b2430040052c91001000822c624708110b0c91c20410803091c31862c91811001012c62441c30452c32441c304108030910710608118110d0812810070460c22411c10452441c1), (146, 0x24110c2871012c630404400808610c2870c10810043060cd1461400000cc1833451842441cc2871012cc18304400810000c18334418a3011c334304a04b0031031c404b2000c40c71012050031031c40410c00c40c71060812c00c70812c800334204a2000c70812050031c2041)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 50000 in
private theorem o49 : TipOk cfg_tip4 initF_tip4 7 c32 := by rfl
private def c49 : Cks := [(150, 0x2810453011c90810c300d1c90c63403011c90810c100d10724418d04c10a04130b0c90412c30490411c30041c90c618d28708400d04b0c928204b1400c72430470800c72431850cc1ca04130b1890412c60490411c610904110400724218114c04a04130b0090412c2009046283000006), (150, 0x30b0c90412c30490411c300424218418424d18910118130428104504034624318d00c10a04114100d10624418d0c130418910130200010624318700000d0c624418d2411c318910104230428104c2c324104b0c12410470c00c62431860c130624304c10000624218200c107242046304), (150, 0x928204b04024a08634304c18424404304c04424204604034928318d20d28210034904418424404308c04424204c04018928318708b00928204b04024a08608030110908118c0471090c10c200d1c424418d04c1ca04130b1890412c60490411c60442420461001c42431810cc10a041), (150, 0x4108200d24218d00b1890412c60490411c610904110300734324418304c1ca04108100d0c90c634304c18324404304000d24a0c634134a14400d0c13060c910130200018324318704b2021001032c024a0812c10092821820c130324304c0c50032420430400c908614d2870c400704b), (150, 0x10b2460c400110b00904120b0c904114b18904108300c0463002c00ca3491011c100328d24418200b1890412c60490411c610904110300428d24418108b0c90412c30490411c200a3490c61893050440070c130324a1011022c024a0812c90473490c114200928218308c10a04114c1ca), (150, 0x1890c61c90470c624404104604c0412830490411c20031890c618c04a1890c128300018908608018130104a0c12410470801072431863012831c91012811400c72430470400c724318508904c0412860490411c610904110300724218110304c04128100904634b2450840072c9182100), (150, 0x14000d04634c04a18324404a14a0c01001c200018324318230128324304a0850032420430400c908614c04a18424404a1ca1401001c90441842440460c00061090c608024130104a1812410471811090811830071090c604218130104a0c124104708010908610c04a10624404a040004), (150, 0x24610400408b0c904114100c1c90c60432c024104b04024118a00c1c90c114114b0c01001463040040040cb0090412c100904628100010a34318718b20110010d2880c400108b0090412c10090462812c324104b1400ca3430480c12410472c00ca3430411000ca3431860c000a342182), (150, 0x18124d0812830490411c300424218418110c1891010412c32410450403062431873011c934304b34a1821002832c024d0810410093421823011c90810442c024104b18424d0812820090460c00000c908614030710910114104b0c90412c30490411c20042421842c018a30728d1811c2), (150, 0x34304a2c62473430410c024118300910734204a2411cd0811c200a1cd0c60830001cd08614c04724d0c12cd28808400a30428324d1011c32c024d08104100934218230428324304a0800032421851cc1401002812c318424304b2c324d08104200424d0c608c0471090c10422c324104b), (150, 0x2410422c018d0810440063421862c91831002c12443042430470403041cd1061002411cd0811c100624218200b1890412c60490411c61090411030072421810cb0090412c10090462890473031891411c62c804400408b0c91cd0c104100c0c624418218b2011001022c024104b184247), (150, 0x2c91421001cb2460840042c91831000432c32410452c624104208030908620d28508400530110908110d2850840023041c90810442c024104b04024118a1891011002cc0442420480880c634204a1842410422c02463430410c024634318330110634304b0c3049041148006342044181)]
set_option maxRecDepth 50000 in
private theorem o62 : TipOk cfg_tip4 initF_tip4 9 c49 := by rfl
private def c30 : Cks := [(150, 0x3060cd1ca18634520300400b14a0c01002053090c40010c000c2460cd10728818d0400041ca0c61c01ca30304504320400400824110c0811c910730204410000c0463412c00c728304b1400c72830481843010472000c72830411000c72831860c000728218214000a046302000006), (150, 0x411001062831882000cc0812080c630204508814010008d24404400110000c04634c24408400208000318a0c61c32c018a0812c91cc0410880062820410c018a0860c904430204b24c1c410004218430104504010c1833472871880000033060cd1ca1c61c910730204b309184100044), (150, 0x18300c0411410881001002c22c024334710a1811010090cd1c428618d0460442820470401c42831820c00042821852000cc0812080c630204508814010008d24604400110b0c628204704030118d18a1001000810003091c334418a2063412c318a0812c610c04114910c0410880c6282), (150, 0x32820442443010422000ca08104500328218618110c0812c73090840041cc24310004318110a0810c910c04108200c24334428618d34a1821000812c318428304b20318428304108028334610a1863462c80440081cc2421001c32c018428304b2473010422001842830410c0184283), (150, 0xcd28418d1400cc08120814200400534910110010814200400234910110004500030118d1400cc0812cd2860840023011090cd1832870410cb0090cd1832860450402433460ca1863462c404400808b0060ca0c12c91cc0410880060ca0c10430060ca0c60c22c00ca0812c610c041145), (150, 0x34a1861c800630204b3011c318c0cd28704108610c0411c100318c0cd28618608000630334a1460850080c400b04610c0411c10041cc0cd2861862c324730304b0450031cc0cd2860470400c730334a18614020508400b0c910c0411c91cc04110200730334a14604814200400b14000c), (150, 0x4120c10a04114c1ca04108300d0463452830040070400060cc0cd28618204500330334a1410c100330334a14614018328c1011412070801001c20003011822001821002c124430104718110c0cd2850460801c430334a18604814200400b0c610c0411c100430334a146100000106303), (150, 0xc1c93440452c63080040081cc2411001c32c024d08104100934218204000428218500c1c934404520b00628c1ca1410420c124d0811c100a30728418b00a1cc1ca14114b0430493420452c324d08104200424d0c62000000c93431870cb00934204104024d0860830002811830cc04a), (150, 0x812c318a0812c304628204520018d0811080c628204110018d0860c624404400b3011c918d1012022c02463430410402463431870400072821820c000a04618d24408400b18b1011002022c024d08104100934218204b00328204b0c124d0811450032820442000ca081044003282186), (150, 0x1833033451870450033033440460400cc0cd10610918304400b14000c0cd0c624b00328c10a14110b0c628c10a14104224430428304204028c10a1062c000028634318208800634204418110a0810cb0063420410c018d08614c04418a0c12012c018a0812c800628204108018a086), (150, 0x20800630a0c12cc0470c630334604808610c2820420400c630334518300000418c0cd14608200018c0cd1061c91c304400b04604430334404324430a08108200710c0cd14620018328c28504520904708400208000c2821872461011002c318430a08108100430334418518a244100081), (85, 0xb0c91cc28404b0450031cc0cd1410810031cc0cd14610918404400b04610c2820420401073033451832471011002c324730a08114910c2820420801cc0cd106)]
set_option maxRecDepth 50000 in
private theorem o29 : TipOk cfg_tip4 initF_tip4 10 c30 := by rfl
private def c25 : Cks := [(150, 0x10a30418928020210010120018428c1011c80c610a30404308028c34318808604c04128610c0411c200428c0c618700a1440030480060ca30404a04018328c1062012000ca30304a1400ca3030470800ca30318510904c04128910c0411c91cc04110300a30218118000c046341000006), (150, 0x860802000c728c1012850031ca3040430800c728c10614018130104a18430104708010728c1061020c130104a0401ca3031893091c210024118130104a0400c628c10610020318a30304a04010628c1060c220018a30304a18430104508018a30318800304c04128604428c0c1102007), (150, 0x30318900604424c0c114100710930418a24110610930504518b10110010c04a18424c1410430c130104a04018424c10624200010930318718b20110010c04a18324c1410420c130104a04018324c10624c04a0c930404108604c04128500324c0c120610c0411c300324c0c618400024c), (150, 0x28730318110604c04128610c0411c200730218420018c34304104610c0411450031c93040440800c724c10618000010724c1061420001c930318a2411c318930504a04000318930418530128418930504104604c04128610c0411c200418930418430128624c1010430c130104a040189), (150, 0x4518c04424730404308000930d0c628024730304528700a14400308000730d0c620904430d30324730804a3041c91cc10118220318c3430490402473031870c000c34218230110628730504304800628730404604018a1cc10620124130104a2441cc08124910c0411c9047302046100), (150, 0x8320018c0810c100630218500910730404528c2470c400708000c34218200904c04128910c0411c90473020460c02841cc1060420c130104a04010730318900904c0412891073020492411cc08118300a0c73041810450031cc0c12880031cc0c10c910c0410830031cc0c6200247303), (150, 0x4c04108400a1cc34418110304c0412810043021871490c01001c100024418c10608120318c0810c100418c0c628604424318c14128b2430440070800090c63041823011c318c10110c10a0c63040410c304c04128100318c0c624520300400a1490c01001c220318c08124100918c0c6), (150, 0x10614200030d08610024c34304518c04724430404908000910c0c628018124430304a04010c3431852802051002812000cc3430491400cc3430460802443031840c000c34218230110628730d18124120018a1cc34504604018a1cc34518404904730d0c118604c04114910730d0c10c9), (150, 0x821400cc0811880033020430800cc08620024c34304508c04418430404908800610c0c10c100610c0c628020318430304a2000cc3430492001843030460c00cc34318408000c34218500930d0c11420460443020490401c430318a00904c0412890443020492411c43030460c028710c), (112, 0x1480c010028c0472460cc1411c20002460cc10608620300400a0880060cc0c10c10060cc0c614818300400a04000424330418704b20310004118130104a1843010470800c90cc10618814300400a0c00090cc0c6)]
set_option maxRecDepth 50000 in
private theorem o26 : TipOk cfg_tip4 initF_tip4 12 c25 := by rfl
private def c27 : Cks := [(5, 0x6)]
set_option maxRecDepth 50000 in
private theorem o24 : TipOk cfg_tip4 initF_tip4 13 c27 := by rfl
set_option maxRecDepth 50000 in
lemma all_tip4 (a : Nat) (ha2 : 2 ≤ a) (haL : a < 14) (hf : testEdge initF_tip4 0 a = false) :
    ∃ t : PTree, let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) initF_tip4
    checkTreeS cfg_tip4 1 (addEdge (initPathM 14) 0 a) prevF t = true := by
  interval_cases a
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c31, o38⟩
  · exact ⟨parseTreeS c38, o35⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c35, o52⟩
  · exact ⟨parseTreeS c32, o49⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c49, o62⟩
  · exact ⟨parseTreeS c30, o29⟩
  · exact absurd hf (by decide)
  · exact ⟨parseTreeS c25, o26⟩
  · exact ⟨parseTreeS c27, o24⟩
def cfg_lem4_y2 : PTreeCfg := { L := 11, C := 5, targetEnd := 10, kDom := 3, hasDom := true, mode := 2, reqY := 2 }
def initF_lem4_y2 : Nat := addEdge 0 0 10
def cert_lem4_y2 : Cks := [(37, 0x90432470431c60431840431030430c52020c02081420c0147000006)]
set_option maxRecDepth 50000 in
theorem ok_lem4_y2 : checkTreeS cfg_lem4_y2 0 (initPathM 11) initF_lem4_y2 (parseTreeS cert_lem4_y2) = true := by rfl
def cfg_lem4_y5 : PTreeCfg := { L := 11, C := 5, targetEnd := 10, kDom := 3, hasDom := true, mode := 2, reqY := 5 }
def initF_lem4_y5 : Nat := addEdge 0 0 10
def cert_lem4_y5 : Cks := [(97, 0x90432470431c60431890432470431c60431830000061090432470431c60431890c20c91c30831c60c20c62001430081030402810030461040000060c22050c02080850c0087000006)]
set_option maxRecDepth 50000 in
theorem ok_lem4_y5 : checkTreeS cfg_lem4_y5 0 (initPathM 11) initF_lem4_y5 (parseTreeS cert_lem4_y5) = true := by rfl
def cfg_lem4_y8 : PTreeCfg := { L := 11, C := 5, targetEnd := 10, kDom := 3, hasDom := true, mode := 2, reqY := 8 }
def initF_lem4_y8 : Nat := addEdge 0 0 10
def cert_lem4_y8 : Cks := [(150, 0x2810070461050080c01440c100a0400c11872430832491820c91432030010860402810060461c50080c01440080c01040c100a0400c11862430832491c30c32411080c00421c30802810070c21871802030061402030051030402810030461040000060c21480c01450880c0087000006), (150, 0xc70c02810060c70c61850480c01450480c004410100a0401011872440832491831c41432420080c01421831c41002810060c71041871412030051412030011040402810040461830000061090432490c20c92460c30c91432030010860c200a0401830861891c20c9044203001087040), (120, 0x2410c92410c90400001872410c92460832490c60c32460c80c00420c60802810031821822441830c918220300408418200a0401060860450480c00c418100a0401811870800001862410c92440832491831c40c90c1203005086)]
set_option maxRecDepth 50000 in
theorem ok_lem4_y8 : checkTreeS cfg_lem4_y8 0 (initPathM 11) initF_lem4_y8 (parseTreeS cert_lem4_y8) = true := by rfl
end H1CertsData

open H1Base H1Vdp H1DomPath H1Short H1Len8_11 H1PTree H1CertsData
namespace H1Lemmas
section Wrappers
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma chordDeg_sum_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    {A : Finset V} {p : List V} {L C : Nat}
    (hL2 : 2 ≤ L) (hpL : p.length = L) (hp : IsHamPathOn G A p)
    (hproper : A.card < Fintype.card V)
    (hC : L + 2 - (if L % 2 = 0 then 4 else 3) ≤ 2 * C) :
    ∑ k : Fin L, chordDeg G p k.1 ≤ 2 * C := by
  have hne : A.Nonempty := ⟨p[0]'(by omega), by rw [← hp.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hne_u : A ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hproper; omega
  have hcard : A.card = L := by rw [← hp.2.2.2, List.toFinset_card_of_nodup hp.2.2.1, hpL]
  have hex : (if L % 2 = 0 then 4 else 3) ≤ exits G A := by
    by_cases hev : L % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact exits_ge_four_of_even G hreg hconn hne hne_u ⟨L / 2, by omega⟩
    · simp only [hev, ↓reduceIte]
      exact exits_ge_three G hreg hconn hne hne_u
  have hsum := sum_chordDeg_eq hreg hp.2.1 hp.2.2.1 (by omega)
  have hrew : ∑ k : Fin L, chordDeg G p k.1 = ∑ k : Fin p.length, chordDeg G p k.1 := by
    refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  rw [hrew]
  rw [hp.2.2.2, hpL] at hsum
  omega
private lemma forb_cyc_of_noOutEnd {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    {A : Finset V} {q : List V} {L : Nat}
    (hL2 : 2 ≤ L) (hL19 : L ≤ 19) (hqL : q.length = L) (hq : IsHamPathOn G A q)
    (hproper : A.card < Fintype.card V) (hno : NoOutEnd G A) :
    ∀ u v, (hu : u < L) → (hv : v < L) → testEdge (addEdge 0 0 (L - 1)) u v = true →
      ¬ G.Adj (q[u]'(by omega)) (q[v]'(by omega)) := by
  intro u v hu hv hte hadj
  have h0 : testEdge 0 u v = false := by unfold testEdge; simp
  have hte' := testEdge_addEdge 0 0 (L - 1) u v (by omega) (by omega) (by omega) (by omega)
  rw [hte', h0] at hte
  simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
  have hne : A.Nonempty := ⟨q[0]'(by omega), by rw [← hq.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hex : 1 ≤ exits G A := by
    have := exits_ge_three G hreg hconn hne (fun h => by rw [h, Finset.card_univ] at hproper; omega); omega
  rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact noOutEnd_not_cycle hreg hq hno hex (by omega) (by simpa [hqL] using hadj)
  · exact noOutEnd_not_cycle hreg hq hno hex (by omega) (by simpa [hqL] using hadj.symm)
theorem no_noOutEnd_11 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hpL : p.length = 11)
    (hproper : A.card < Fintype.card V) (hno : NoOutEnd G A) : False := by
  have hC := chordDeg_sum_le hreg hconn (by omega) hpL hp hproper (C := 5) (by decide)
  have mh : ModeHyp G A p cfg_no11 :=
    ⟨hreg, hconn, hdf, hproper, by decide, Or.inl rfl, fun _ => ⟨hno, rfl⟩,
     fun h => by simp [cfg_no11] at h, fun h => by simp [cfg_no11] at h⟩
  have hgoal := checkSymList_sound (cfg := cfg_no11) (initF := initF_no11)
    (by decide) (by decide) hpL hp hC rfl (by decide) mh
    (forb_cyc_of_noOutEnd hreg hconn (by decide) (by decide) hpL hp hproper hno)
    (forb_cyc_of_noOutEnd hreg hconn (by decide) (by decide) (by simp [hpL]; rfl) hp.reverse hproper hno)
    all_no11
  simp [PTreeGoal, cfg_no11] at hgoal
theorem no_noOutEnd_14 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hpL : p.length = 14)
    (hproper : A.card < Fintype.card V) (hno : NoOutEnd G A) : False := by
  have hC := chordDeg_sum_le hreg hconn (by omega) hpL hp hproper (C := 6) (by decide)
  have mh : ModeHyp G A p cfg_no14 :=
    ⟨hreg, hconn, hdf, hproper, by decide, Or.inl rfl, fun _ => ⟨hno, rfl⟩,
     fun h => by simp [cfg_no14] at h, fun h => by simp [cfg_no14] at h⟩
  have hgoal := checkSymList_sound (cfg := cfg_no14) (initF := initF_no14)
    (by decide) (by decide) hpL hp hC rfl (by decide) mh
    (forb_cyc_of_noOutEnd hreg hconn (by decide) (by decide) hpL hp hproper hno)
    (forb_cyc_of_noOutEnd hreg hconn (by decide) (by decide) (by simp [hpL]; rfl) hp.reverse hproper hno)
    all_no14
  simp [PTreeGoal, cfg_no14] at hgoal
private lemma lemma3_of_cert {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} {L C k : Nat}
    (hL2 : 2 ≤ L) (hL19 : L ≤ 19) (hmod : L % 3 = 1) (hk : k = L / 3)
    (hp : IsHamPathOn G A p) (hpL : p.length = L) (hproper : A.card < Fintype.card V)
    (hno : NoOutEnd G A)
    (hC_arith : L + 2 - (if L % 2 = 0 then 4 else 3) ≤ 2 * C)
    (hbranches : ∀ a, 2 ≤ a → a + 1 < L → testEdge (initForb0210 L L true) 0 a = false →
      ∃ t : PTree,
        let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) (initForb0210 L L true)
        checkTreeS { L := L, C := C, targetEnd := L, kDom := k, hasDom := true, mode := 0, reqY := L }
          1 (addEdge (initPathM L) 0 a) (addSymForb L a prevF) t = true) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ k ∧ DomOn G D A := by
  by_cases h02 : ∃ (i j : Nat) (_ : i + 2 ≤ j) (_ : j < L),
      G.Adj (p[i]'(by omega)) (p[j]'(by omega)) ∧
      ((i % 3 = 0 ∧ j % 3 = 2) ∨ (i % 3 = 1 ∧ j % 3 = 0))
  · rcases h02 with ⟨i, j, hij, hjL, hadj, hres⟩
    obtain ⟨D, hDsub, hDcard, hDdom⟩ := dom_of_chord_02_10 hp.2.1 (by omega) (by omega) (by omega) (by omega) hadj hres
    rw [hp.2.2.2] at hDsub hDdom
    exact ⟨D, hDsub, by omega, hDdom⟩
  · push Not at h02
    let cfg : PTreeCfg := { L := L, C := C, targetEnd := L, kDom := k, hasDom := true, mode := 0, reqY := L }
    have hC := chordDeg_sum_le hreg hconn hL2 hpL hp hproper hC_arith
    have mh : ModeHyp G A p cfg :=
      ⟨hreg, hconn, hdf, hproper, le_rfl, Or.inl rfl, fun _ => ⟨hno, rfl⟩,
       fun h => by simp [cfg] at h, fun h => by simp [cfg] at h⟩
    have hforb_p : ∀ u v, (hu : u < L) → (hv : v < L) → testEdge (initForb0210 L L true) u v = true →
        ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega)) := by
      intro u v hu hv hte hadj
      rcases testEdge_initForb0210 hL19 le_rfl hu hv hte with ⟨_, hcyc⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hne : A.Nonempty := ⟨p[0]'(by omega), by rw [← hp.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
        have hex : 1 ≤ exits G A := by
          have := exits_ge_three G hreg hconn hne (fun h => by rw [h, Finset.card_univ] at hproper; omega); omega
        rcases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact noOutEnd_not_cycle hreg hp hno hex (by omega) (by simpa [hpL] using hadj)
        · exact noOutEnd_not_cycle hreg hp hno hex (by omega) (by simpa [hpL] using hadj.symm)
      · have := h02 u v h1 hv hadj; omega
      · have := h02 v u h1 hu hadj.symm; omega
    have hforb_rev : ∀ u v, (hu : u < L) → (hv : v < L) → testEdge (initForb0210 L L true) u v = true →
        ¬ G.Adj (p.reverse[u]'(by rw [List.length_reverse]; omega))
                (p.reverse[v]'(by rw [List.length_reverse]; omega)) := by
      intro u v hu hv hte hadj
      have hru : p.reverse[u]'(by rw [List.length_reverse]; omega) = p[L - 1 - u]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      have hrv : p.reverse[v]'(by rw [List.length_reverse]; omega) = p[L - 1 - v]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [hru, hrv] at hadj
      rcases testEdge_initForb0210 hL19 le_rfl hu hv hte with ⟨_, hcyc⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hne : A.Nonempty := ⟨p[0]'(by omega), by rw [← hp.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
        have hex : 1 ≤ exits G A := by
          have := exits_ge_three G hreg hconn hne (fun h => by rw [h, Finset.card_univ] at hproper; omega); omega
        rcases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hs1 : L - 1 - 0 = L - 1 := by omega
          have hs2 : L - 1 - (L - 1) = 0 := by omega
          exact noOutEnd_not_cycle hreg hp hno hex (by omega) (by simpa [hpL, hs1, hs2] using hadj.symm)
        · have hs1 : L - 1 - 0 = L - 1 := by omega
          have hs2 : L - 1 - (L - 1) = 0 := by omega
          exact noOutEnd_not_cycle hreg hp hno hex (by omega) (by simpa [hpL, hs1, hs2] using hadj)
      · have := h02 (L - 1 - v) (L - 1 - u) (by omega) (by omega) hadj.symm; omega
      · have := h02 (L - 1 - u) (L - 1 - v) (by omega) (by omega) hadj; omega
    have hgoal := checkSymList_sound (cfg := cfg) (initF := initForb0210 L L true)
      hL2 hL19 hpL hp hC rfl le_rfl mh hforb_p hforb_rev hbranches
    unfold PTreeGoal at hgoal
    simp only [cfg, ↓reduceIte] at hgoal
    rcases hgoal with ⟨D, hDsub, hDcard, _, hDdom⟩
    rw [← hpL, List.take_length, hp.2.2.2] at hDdom
    exact ⟨D, hDsub, hDcard, hDdom⟩
theorem lemma3_len13 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hpL : p.length = 13)
    (hproper : A.card < Fintype.card V) (hno : NoOutEnd G A) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ 4 ∧ DomOn G D A :=
  lemma3_of_cert hreg hconn hdf (by decide) (by decide) (by decide) (by decide) hp hpL hproper hno (by decide) all_lem3_13
theorem lemma3_len16 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hpL : p.length = 16)
    (hproper : A.card < Fintype.card V) (hno : NoOutEnd G A) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ 5 ∧ DomOn G D A :=
  lemma3_of_cert hreg hconn hdf (by decide) (by decide) (by decide) (by decide) hp hpL hproper hno (by decide) all_lem3_16
theorem lemma3_len19 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hpL : p.length = 19)
    (hproper : A.card < Fintype.card V) (hno : NoOutEnd G A) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ 6 ∧ DomOn G D A :=
  lemma3_of_cert hreg hconn hdf (by decide) (by decide) (by decide) (by decide) hp hpL hproper hno (by decide) all_lem3_19
private lemma tip_of_cert {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} {m L C : Nat}
    (hL_eq : L = 3 * m + 2) (hL19 : L ≤ 19) (hp : IsHamPathOn G A p) (hpL : p.length = L)
    (hproper : A.card < Fintype.card V)
    (hlast_le : intDeg G A (p[L - 1]'(by omega)) ≤ 2)
    (htip : ∀ q, IsHamPathOn G A q → ∀ (hq : 0 < q.length),
      q[q.length - 1]'(by omega) = p[L - 1]'(by omega) → intDeg G A (q[0]'hq) = 3)
    (hC_arith : L + 2 - (if L % 2 = 0 then 4 else 3) ≤ 2 * C)
    (hbranches : ∀ a, 2 ≤ a → a < L → testEdge (initForb0210 L (L - 1) false) 0 a = false →
      ∃ t : PTree,
        let prevF := (List.range a).foldl (fun acc j => if 2 ≤ j then addEdge acc 0 j else acc) (initForb0210 L (L - 1) false)
        checkTreeS { L := L, C := C, targetEnd := L - 1, kDom := m, hasDom := true, mode := 1, reqY := L }
          1 (addEdge (initPathM L) 0 a) prevF t = true) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ m ∧ DomOn G D (p.take (L - 1)).toFinset := by
  by_cases h02 : ∃ (i j : Nat) (_ : i + 2 ≤ j) (_ : j < L - 1),
      G.Adj (p[i]'(by omega)) (p[j]'(by omega)) ∧
      ((i % 3 = 0 ∧ j % 3 = 2) ∨ (i % 3 = 1 ∧ j % 3 = 0))
  · rcases h02 with ⟨i, j, hij, hjT, hadj, hres⟩
    let pt := p.take (L - 1)
    have hptL : pt.length = L - 1 := by simp [pt, List.length_take, hpL]
    have hpt_ch : pt.IsChain G.Adj := isChain_take hp.2.1 (L - 1)
    have hadj_pt : G.Adj (pt[i]'(by omega)) (pt[j]'(by omega)) := by
      simp only [pt, List.getElem_take]; exact hadj
    obtain ⟨D, hDsub, hDcard, hDdom⟩ := dom_of_chord_02_10 hpt_ch (by omega) (by omega) (by omega) (by omega) hadj_pt hres
    have hpt_sub : pt.toFinset ⊆ A := by
      intro v hv; rw [← hp.2.2.2]; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    exact ⟨D, hDsub.trans hpt_sub, by omega, hDdom⟩
  · push Not at h02
    let cfg : PTreeCfg := { L := L, C := C, targetEnd := L - 1, kDom := m, hasDom := true, mode := 1, reqY := L }
    have hC := chordDeg_sum_le hreg hconn (by omega) hpL hp hproper hC_arith
    have mh : ModeHyp G A p cfg :=
      ⟨hreg, hconn, hdf, hproper, by dsimp [cfg]; omega, Or.inr (Or.inl rfl),
       fun h => by simp [cfg] at h,
       fun _ => ⟨rfl, fun _ => hlast_le, fun q hq hq0 _ hl => htip q hq hq0 hl⟩,
       fun h => by simp [cfg] at h⟩
    have hforb_p : ∀ u v, (hu : u < L) → (hv : v < L) → testEdge (initForb0210 L (L - 1) false) u v = true →
        ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega)) := by
      intro u v hu hv hte hadj
      rcases testEdge_initForb0210 hL19 (by omega) hu hv hte with ⟨habs, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Bool.false_ne_true habs
      · have := h02 u v h1 h2 hadj; omega
      · have := h02 v u h1 h2 hadj.symm; omega
    have hgoal := checkTipSplit_sound (cfg := cfg) (initF := initForb0210 L (L - 1) false)
      (by dsimp [cfg]; omega) hL19 hpL hp hC rfl mh hforb_p hbranches
    unfold PTreeGoal at hgoal
    simp only [cfg, ↓reduceIte] at hgoal
    rcases hgoal with ⟨D, hDsub, hDcard, _, hDdom⟩
    exact ⟨D, hDsub, hDcard, hDdom⟩
theorem lemma5_tip {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} {m : Nat} (hm : m ≤ 4)
    (hp : IsHamPathOn G A p) (hpL : p.length = 3 * m + 2)
    (hproper : A.card < Fintype.card V)
    (hlast_le : intDeg G A (p[3 * m + 1]'(by omega)) ≤ 2)
    (htip : ∀ q, IsHamPathOn G A q → ∀ (hq : 0 < q.length),
      q[q.length - 1]'(by omega) = p[3 * m + 1]'(by omega) → intDeg G A (q[0]'hq) = 3) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ m ∧ DomOn G D (p.take (3 * m + 1)).toFinset := by
  interval_cases m
  ·
    have h3 : intDeg G A (p[0]'(by omega)) = 3 := htip p hp (by omega) (by simp [hpL])
    have hle : intDeg G A (p[0]'(by omega)) ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have hcard : A.card = 2 := by rw [← hp.2.2.2, List.toFinset_card_of_nodup hp.2.2.1, hpL]
    omega
  · exact tip_of_cert hreg hconn hdf rfl (by decide) hp hpL hproper hlast_le htip (by decide) all_tip1
  · exact tip_of_cert hreg hconn hdf rfl (by decide) hp hpL hproper hlast_le htip (by decide) all_tip2
  · exact tip_of_cert hreg hconn hdf rfl (by decide) hp hpL hproper hlast_le htip (by decide) all_tip3
  · exact tip_of_cert hreg hconn hdf rfl (by decide) hp hpL hproper hlast_le htip (by decide) all_tip4
theorem lemma4_len11 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {A : Finset V} {p : List V} (hp : IsHamPathOn G A p) (hpL : p.length = 11)
    (hproper : A.card < Fintype.card V)
    (hmo : AtMostOneOutEnd G A)
    (hlast_le : intDeg G A (p[10]'(by omega)) ≤ 2)
    {y : Nat} (hy : y = 2 ∨ y = 5 ∨ y = 8)
    (hy_deg : intDeg G A (p[y]'(by omega)) = 2)
    (hb3 : ∀ q, IsHamPathOn G A q →
      ∃ i, ∃ hi : i < q.length, q[i]'hi = p[y]'(by omega) ∧
        i % 3 = 2 ∧ i ≠ 0 ∧ i ≠ q.length - 1) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ 3 ∧ p[y]'(by omega) ∈ D ∧
      DomOn G D (p.take 10).toFinset := by
  have hC := chordDeg_sum_le hreg hconn (by omega) hpL hp hproper (C := 5) (by decide)
  have hncyc : ¬ G.Adj (p[0]'(by omega)) (p[10]'(by omega)) := by
    intro hcyc
    have hyL : y < p.length := by omega
    have hrot := hp.cycleRotate (by omega) (by simpa [hpL] using hcyc) hyL
    have hprops := cycle_rotate_props hp.2.1 hp.2.2.1 (by omega) (by simpa [hpL] using hcyc) hyL
    have h0_eq : (p.drop y ++ p.take y)[0]'(by rw [hprops.2.2.2.2.1]; omega) = p[y]'(by omega) := by
      rw [hprops.2.2.2.2.2]
    obtain ⟨j, hjL, hqj, _, hj0, _⟩ := hb3 (p.drop y ++ p.take y) hrot
    exact hj0 ((List.Nodup.getElem_inj_iff hrot.2.2.1).mp (hqj.trans h0_eq.symm))
  have hforb_cyc : ∀ u v, (hu : u < 11) → (hv : v < 11) → testEdge (addEdge 0 0 10) u v = true →
      ¬ G.Adj (p[u]'(by omega)) (p[v]'(by omega)) := by
    intro u v hu hv hte hadj
    have h0 : testEdge 0 u v = false := by unfold testEdge; simp
    have hte' := testEdge_addEdge 0 0 10 u v (by omega) (by omega) (by omega) (by omega)
    rw [hte', h0] at hte
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hte
    rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hncyc hadj
    · exact hncyc hadj.symm
  have hst := initPathM_valid (by decide) (by decide) hpL hp hC hforb_cyc
  rcases hy with rfl | rfl | rfl
  · have mh : ModeHyp G A p cfg_lem4_y2 :=
      ⟨hreg, hconn, hdf, hproper, by decide, Or.inr (Or.inr rfl),
       fun h => by simp [cfg_lem4_y2] at h, fun h => by simp [cfg_lem4_y2] at h,
       fun _ => ⟨hmo, by decide, fun _ => hlast_le, fun _ => by dsimp [cfg_lem4_y2, cfg_lem4_y5, cfg_lem4_y8] at *; omega, fun q hq _ => hb3 q hq⟩⟩
    have hg := checkTreeS_sound mh (parseTreeS cert_lem4_y2) 0 _ _ hst ok_lem4_y2
    unfold PTreeGoal at hg; simp only [cfg_lem4_y2, ↓reduceIte] at hg
    rcases hg with ⟨D, hDsub, hDcard, hDreq, hDdom⟩
    exact ⟨D, hDsub, hDcard, hDreq (by decide) (by omega), hDdom⟩
  · have mh : ModeHyp G A p cfg_lem4_y5 :=
      ⟨hreg, hconn, hdf, hproper, by decide, Or.inr (Or.inr rfl),
       fun h => by simp [cfg_lem4_y5] at h, fun h => by simp [cfg_lem4_y5] at h,
       fun _ => ⟨hmo, by decide, fun _ => hlast_le, fun _ => by dsimp [cfg_lem4_y2, cfg_lem4_y5, cfg_lem4_y8] at *; omega, fun q hq _ => hb3 q hq⟩⟩
    have hg := checkTreeS_sound mh (parseTreeS cert_lem4_y5) 0 _ _ hst ok_lem4_y5
    unfold PTreeGoal at hg; simp only [cfg_lem4_y5, ↓reduceIte] at hg
    rcases hg with ⟨D, hDsub, hDcard, hDreq, hDdom⟩
    exact ⟨D, hDsub, hDcard, hDreq (by decide) (by omega), hDdom⟩
  · have mh : ModeHyp G A p cfg_lem4_y8 :=
      ⟨hreg, hconn, hdf, hproper, by decide, Or.inr (Or.inr rfl),
       fun h => by simp [cfg_lem4_y8] at h, fun h => by simp [cfg_lem4_y8] at h,
       fun _ => ⟨hmo, by decide, fun _ => hlast_le, fun _ => by dsimp [cfg_lem4_y2, cfg_lem4_y5, cfg_lem4_y8] at *; omega, fun q hq _ => hb3 q hq⟩⟩
    have hg := checkTreeS_sound mh (parseTreeS cert_lem4_y8) 0 _ _ hst ok_lem4_y8
    unfold PTreeGoal at hg; simp only [cfg_lem4_y8, ↓reduceIte] at hg
    rcases hg with ⟨D, hDsub, hDcard, hDreq, hDdom⟩
    exact ⟨D, hDsub, hDcard, hDreq (by decide) (by omega), hDdom⟩
end Wrappers
end H1Lemmas

open H1Base H1Vdp H1DomPath H1Short H1Len8_11 H1PTree H1CertsData H1Lemmas
namespace H1Main
theorem global_arith
    (n a0 a1o a1is a1iu a2o2 a2_11lo a2_11hi a2_ge14 a2_0ok a2_0bad : Nat)
    (hn10 : 10 ≤ n) (hn40 : n ≤ 40) (heven : n % 2 = 0)
    (hlen : 3*a0 + a1o + 13*a1is + 22*a1iu + 2*a2o2 + 11*a2_11lo + 11*a2_11hi + 14*a2_ge14 + 17*a2_0ok + 35*a2_0bad ≤ n)
    (hmod : (a1o + a1is + a1iu + 2*(a2o2 + a2_11lo + a2_11hi + a2_ge14 + a2_0ok + a2_0bad)) % 3 = n % 3)
    (hwaste : 3*((n + 2)/3 + 1) ≤ n + 2*(a1o + a1is + a1iu) + (a2o2 + a2_11lo + a2_11hi + a2_ge14 + a2_0ok + a2_0bad))
    (harrow : 2*a2_11hi + a2_0bad ≤ a1o + 2*a2o2 + a2_11lo + a2_11hi + a2_ge14)
    (hsender2 : a2o2 + a2_11lo + a2_11hi + a2_ge14 ≥ 1 → a0 + a2o2 + a2_11lo + a2_11hi + a2_ge14 + a2_0ok + a2_0bad ≥ 2)
    (hnot35_1 : ¬ (n = 36 ∧ a2_0bad = 1 ∧ a1o = 1)) :
    n + 2*a1iu + a2_11hi + a2_ge14 + a2_0ok + 4*a2_0bad ≤
      3*((n + 2)/3) + a1o + a1is + 2*a2o2 + 2*a2_11lo := by
  by_cases hs2 : a2o2 + a2_11lo + a2_11hi + a2_ge14 = 0
  · have h1 : a2o2 = 0 := by omega
    have h2 : a2_11lo = 0 := by omega
    have h3 : a2_11hi = 0 := by omega
    have h4 : a2_ge14 = 0 := by omega
    subst h1; subst h2; subst h3; subst h4
    rcases (show a2_0bad = 0 ∨ a2_0bad = 1 by omega) with h | h <;> subst h
    · rcases (show a1iu = 0 ∨ a1iu = 1 by omega) with h | h <;> subst h
      · omega
      · have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod3 with hm | hm | hm <;> omega
    · have : a1iu = 0 ∧ a2_0ok = 0 ∧ a1is = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩
      omega
  · have h2c : a0 + a2o2 + a2_11lo + a2_11hi + a2_ge14 + a2_0ok + a2_0bad ≥ 2 := hsender2 (by omega)
    clear hsender2
    rcases (show a2_0bad = 0 ∨ a2_0bad = 1 by omega) with h | h <;> subst h
    · rcases (show a1iu = 0 ∨ a1iu = 1 by omega) with h | h <;> subst h
      · have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod3 with hm | hm | hm <;> omega
      · have : a2_0ok + a2_ge14 + a2_11hi + a2_11lo + a1is ≤ 1 := by omega
        have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod3 with hm | hm | hm <;> omega
    · have : a1iu = 0 ∧ a2_0ok = 0 ∧ a2_ge14 = 0 ∧ a2_11hi = 0 ∧ a2_11lo = 0 ∧ a1is = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      omega
section GraphAssembly
variable {V : Type*} [Fintype V] [DecidableEq V]
lemma opt_replace_idx {G : SimpleGraph V} {S : List (List V)}
    (hopt : IsOptimalVdp G S) {i : ℕ} (hi : i < S.length) {q : List V}
    (hq : IsHamPathOn G (S[i]'hi).toFinset q) :
    IsOptimalVdp G (S.set i q) := by
  let L1 := S.take i
  let L2 := S.drop (i + 1)
  have hS_eq : S = L1 ++ S[i]'hi :: L2 := by
    have h1 := List.take_append_drop i S
    have h2 : S.drop i = S[i]'hi :: L2 := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have hset_eq : S.set i q = L1 ++ q :: L2 := List.set_eq_take_cons_drop q hi
  have hperm1 : S.Perm (S[i]'hi :: (L1 ++ L2)) := by
    have h := @List.perm_middle _ (S[i]'hi) L1 L2
    rwa [← hS_eq] at h
  have hperm2 : (S.set i q).Perm (q :: (L1 ++ L2)) := by
    rw [hset_eq]; exact List.perm_middle
  have hopt1 := hopt.of_perm hperm1
  have hmem_iff : ∀ v : V, v ∈ q ↔ v ∈ S[i]'hi := by
    intro v; rw [← List.mem_toFinset, ← List.mem_toFinset, hq.2.2.2]
  have hrep := vdp_replace_head hopt1.1 hq.1 hq.2.1 hq.2.2.1 hmem_iff
  have hopt2 : IsOptimalVdp G (q :: (L1 ++ L2)) := by
    refine ⟨hrep.1, fun T hT => ?_⟩
    rw [hrep.2.2]; exact hopt1.2 T hT
  exact hopt2.of_perm hperm2.symm
def IsCanonPath (G : SimpleGraph V) [DecidableRel G.Adj] (p : List V) : Prop :=
  (p.length % 3 = 1 → (∃ h0 : 0 < p.length, intDeg G p.toFinset (p[0]'h0) < 3) ∨ NoOutEnd G p.toFinset) ∧
  (p.length % 3 = 2 →
    (∃ h0 : 0 < p.length, intDeg G p.toFinset (p[0]'h0) < 3 ∧ intDeg G p.toFinset (p[p.length - 1]'(by omega)) < 3) ∨
    (AtMostOneOutEnd G p.toFinset ∧ ∃ h0 : 0 < p.length,
      intDeg G p.toFinset (p[0]'h0) = 3 ∧ intDeg G p.toFinset (p[p.length - 1]'(by omega)) < 3) ∨
    NoOutEnd G p.toFinset)
lemma exists_canon_hamPath (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {p : List V} (hne : p ≠ []) (hch : p.IsChain G.Adj) (hnd : p.Nodup) :
    ∃ q : List V, IsHamPathOn G p.toFinset q ∧ IsCanonPath G q := by
  have hp_ham : IsHamPathOn G p.toFinset p := ⟨hne, hch, hnd, rfl⟩
  by_cases h1 : p.length % 3 = 1
  · by_cases hno : NoOutEnd G p.toFinset
    · exact ⟨p, hp_ham, ⟨fun _ => Or.inr hno, fun h2 => by omega⟩⟩
    · unfold NoOutEnd at hno
      push Not at hno
      obtain ⟨q, hq, hne3⟩ := hno
      have hq_len : q.length = p.length := by
        rw [hq.length_eq, List.toFinset_card_of_nodup hnd]
      have hle3 : intDeg G p.toFinset (q[0]'(List.length_pos_of_ne_nil hq.1)) ≤ 3 :=
        intDeg_le_three G hreg p.toFinset _
      have hq0_pos : 0 < q.length := List.length_pos_of_ne_nil hq.1
      have hlt3 : intDeg G q.toFinset (q[0]'hq0_pos) < 3 := by rw [hq.2.2.2]; omega
      exact ⟨q, hq, ⟨fun _ => Or.inl ⟨hq0_pos, hlt3⟩, fun h2 => by omega⟩⟩
  · by_cases h2 : p.length % 3 = 2
    · by_cases hmo : AtMostOneOutEnd G p.toFinset
      · by_cases hno : NoOutEnd G p.toFinset
        · exact ⟨p, hp_ham, ⟨fun h => by omega, fun _ => Or.inr (Or.inr hno)⟩⟩
        · unfold NoOutEnd at hno
          push Not at hno
          obtain ⟨q, hq, hne3⟩ := hno
          have hq_len : q.length = p.length := by
            rw [hq.length_eq, List.toFinset_card_of_nodup hnd]
          have hle3 : intDeg G p.toFinset (q[0]'(List.length_pos_of_ne_nil hq.1)) ≤ 3 :=
            intDeg_le_three G hreg p.toFinset _
          have hq0_lt : intDeg G p.toFinset (q[0]'(List.length_pos_of_ne_nil hq.1)) < 3 := by omega
          have hq_last3 : intDeg G p.toFinset (q[q.length - 1]'(by have := List.length_pos_of_ne_nil hq.1; omega)) = 3 := by
            rcases hmo q hq with h0 | hlast
            · omega
            · exact hlast
          refine ⟨q.reverse, hq.reverse, ⟨fun h => by simp [hq_len] at h; omega, fun _ => Or.inr (Or.inl ?_)⟩⟩
          rw [hq.reverse.2.2.2]
          refine ⟨hmo, by simp [hq_len]; omega, ?_, ?_⟩
          · have h0 : q.reverse[0]'(by simp [hq_len]; omega) = q[q.length - 1]'(by omega) := by
              rw [List.getElem_reverse]; congr 1
            rw [h0]; exact hq_last3
          · have hl : q.reverse[q.reverse.length - 1]'(by simp [hq_len]; omega) = q[0]'(by omega) := by
              rw [List.getElem_reverse]; congr 1; simp
            rw [hl]; exact hq0_lt
      · unfold AtMostOneOutEnd at hmo
        push Not at hmo
        obtain ⟨q, hq, h0_ne, hl_ne⟩ := hmo
        have hq_len : q.length = p.length := by
          rw [hq.length_eq, List.toFinset_card_of_nodup hnd]
        have hle0 := intDeg_le_three G hreg p.toFinset (q[0]'(List.length_pos_of_ne_nil hq.1))
        have hlel := intDeg_le_three G hreg p.toFinset (q[q.length - 1]'(by have := List.length_pos_of_ne_nil hq.1; omega))
        have hq0_pos : 0 < q.length := List.length_pos_of_ne_nil hq.1
        have hlt0 : intDeg G q.toFinset (q[0]'hq0_pos) < 3 := by rw [hq.2.2.2]; omega
        have hltl : intDeg G q.toFinset (q[q.length - 1]'(by omega)) < 3 := by rw [hq.2.2.2]; omega
        exact ⟨q, hq, ⟨fun h => by omega, fun _ => Or.inl ⟨hq0_pos, hlt0, hltl⟩⟩⟩
    · exact ⟨p, hp_ham, ⟨fun h => by omega, fun h => by omega⟩⟩
lemma exists_canon_optimal_vdp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) :
    ∃ S : List (List V), IsOptimalVdp G S ∧ ∀ p ∈ S, IsCanonPath G p := by
  obtain ⟨S0, hopt0⟩ := exists_optimal_vdp G
  suffices hrec : ∀ (k : ℕ) (_ : k ≤ S0.length),
      ∃ (S : List (List V)), IsOptimalVdp G S ∧ ∃ (hlen : S.length = S0.length),
        ∀ (i : ℕ) (_ : i < k), IsCanonPath G (S[i]'(by omega)) by
    obtain ⟨S, hopt, hlen, hcan⟩ := hrec S0.length le_rfl
    refine ⟨S, hopt, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact hcan i (by omega)
  intro k
  induction k with
  | zero => intro _; exact ⟨S0, hopt0, rfl, fun i hi => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨S, hopt, hlen, hcan⟩ := ih (by omega)
    have hmS : m < S.length := by omega
    have hp_mem : S[m]'hmS ∈ S := List.getElem_mem hmS
    obtain ⟨q, hq_ham, hq_can⟩ := exists_canon_hamPath G hreg
      (hopt.1.nonempty _ hp_mem) (hopt.1.chain _ hp_mem) (hopt.1.nodup_mem hp_mem)
    refine ⟨S.set m q, opt_replace_idx hopt hmS hq_ham, by simp [hlen], ?_⟩
    intro i hi
    by_cases him : i = m
    · subst him; simpa [List.getElem_set_self] using hq_can
    · have hne : m ≠ i := Ne.symm him
      simp only [List.getElem_set_ne hne]
      exact hcan i (by omega)
lemma exists_external_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {A : Finset V} {u : V}
    (hlt : intDeg G A u < 3) : ∃ w : V, G.Adj u w ∧ w ∉ A := by
  by_contra hnone
  push Not at hnone
  have hsub : G.neighborFinset u ⊆ G.neighborFinset u ∩ A := by
    intro w hw
    rw [Finset.mem_inter]
    exact ⟨hw, hnone w ((G.mem_neighborFinset _ _).mp hw)⟩
  have hle := Finset.card_le_card hsub
  have hdeg : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree]; exact hreg u
  unfold intDeg at hlt
  omega
lemma opt_arrow_props {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {S : List (List V)} (hopt : IsOptimalVdp G S)
    {i j : Fin S.length} (hij : i ≠ j)
    (hi_mod : (S[i.1]'i.2).length % 3 ≠ 0)
    {u w : V}
    (hu : u = (S[i.1]'i.2)[0]'(List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem i.2))) ∨
          u = (S[i.1]'i.2)[(S[i.1]'i.2).length - 1]'(by have := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem i.2)); omega))
    (hw : w ∈ S[j.1]'j.2) (hadj : G.Adj u w) :
    (S[j.1]'j.2).length % 3 ≠ 1 ∧
    ((S[j.1]'j.2).length % 3 = 0 → w ∈ pathPick (S[j.1]'j.2) 1) ∧
    ((S[j.1]'j.2).length % 3 = 2 →
      intDeg G (S[j.1]'j.2).toFinset w = 2 ∧
      ∀ q, IsHamPathOn G (S[j.1]'j.2).toFinset q →
        ∃ t, ∃ ht : t < q.length, q[t]'ht = w ∧ t % 3 = 2 ∧ t ≠ 0 ∧ t ≠ q.length - 1) := by
  set p := S[i.1]'i.2
  set q0 := S[j.1]'j.2
  have hp_ne : p ≠ [] := hopt.1.nonempty _ (List.getElem_mem i.2)
  have hq0_ne : q0 ≠ [] := hopt.1.nonempty _ (List.getElem_mem j.2)
  have hij_nat : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hpair : ∀ (q : List V), IsHamPathOn G q0.toFinset q →
      ∃ (p' : List V) (R : List (List V)) (hp'_ne : p' ≠ []),
        IsOptimalVdp G (p' :: q :: R) ∧ p'.length = p.length ∧ p'.getLast hp'_ne = u := by
    intro q hq
    have hopt_q : IsOptimalVdp G (S.set j.1 q) := opt_replace_idx hopt j.2 hq
    have hi_set : i.1 < (S.set j.1 q).length := by simp [i.2]
    have hj_set : j.1 < (S.set j.1 q).length := by simp [j.2]
    obtain ⟨R, hperm⟩ := exists_perm_cons_cons hi_set hj_set hij_nat
    have hgi : (S.set j.1 q)[i.1]'hi_set = p := List.getElem_set_ne (Ne.symm hij_nat) hi_set
    have hgj : (S.set j.1 q)[j.1]'hj_set = q := List.getElem_set_self hj_set
    rw [hgi, hgj] at hperm
    have hopt1 := hopt_q.of_perm hperm
    rcases hu with rfl | rfl
    · have hp_rev_ne : p.reverse ≠ [] := by simp [hp_ne]
      have hrep := vdp_replace_head hopt1.1 hp_rev_ne (isChain_reverse (hopt1.1.chain p (by simp)))
        (List.nodup_reverse.mpr (hopt1.1.nodup_mem (by simp))) (by intro v; simp)
      refine ⟨p.reverse, R, hp_rev_ne, ⟨hrep.1, fun T hT => by rw [hrep.2.2]; exact hopt1.2 T hT⟩,
        List.length_reverse, ?_⟩
      rw [List.getLast_reverse, List.head_eq_getElem_zero]
    · refine ⟨p, R, hp_ne, hopt1, rfl, ?_⟩
      exact List.getLast_eq_getElem hp_ne
  have hq0_ham : IsHamPathOn G q0.toFinset q0 :=
    ⟨hq0_ne, hopt.1.chain _ (List.getElem_mem j.2), hopt.1.nodup_mem (List.getElem_mem j.2), rfl⟩
  obtain ⟨p', R, hp'_ne, hopt1, hp'_len, hp'_last⟩ := hpair q0 hq0_ham
  obtain ⟨t0, ht0, hqt0⟩ := List.mem_iff_getElem.mp hw
  have hadj1 : G.Adj (p'.getLast hp'_ne) (q0[t0]'ht0) := by rw [hp'_last, hqt0]; exact hadj
  refine ⟨?_, ?_, ?_⟩
  · intro hmod1
    exact opt_B1 hopt1 hp'_ne (by omega) hmod1 ht0 hadj1
  · intro hmod0
    have ht1 : t0 % 3 = 1 := opt_B2 hopt1 hp'_ne (by omega) hmod0 ht0 hadj1
    rw [← hqt0]
    exact getElem_mem_pathPick ht0 ht1
  · intro hmod2
    have hfor_all : ∀ q, IsHamPathOn G q0.toFinset q →
        ∃ t, ∃ ht : t < q.length, q[t]'ht = w ∧ t % 3 = 2 ∧ t ≠ 0 ∧ t ≠ q.length - 1 := by
      intro q hq
      obtain ⟨p'', R'', hp''_ne, hopt'', hp''_len, hp''_last⟩ := hpair q hq
      have hw_q : w ∈ q := List.mem_toFinset.mp (hq.2.2.2.symm ▸ List.mem_toFinset.mpr hw)
      obtain ⟨t, ht, hqt⟩ := List.mem_iff_getElem.mp hw_q
      have hadj'' : G.Adj (p''.getLast hp''_ne) (q[t]'ht) := by rw [hp''_last, hqt]; exact hadj
      have hq_len : q.length = q0.length := by
        rw [hq.length_eq, List.toFinset_card_of_nodup (hopt.1.nodup_mem (List.getElem_mem j.2))]
      obtain ⟨ht0', ht1'⟩ := opt_interior_index hopt'' hp''_ne ht hadj''
      have ht2 := opt_B3 hopt'' hp''_ne (by omega) (by omega) ht hadj''
      exact ⟨t, ht, hqt, ht2, by omega, by omega⟩
    refine ⟨?_, hfor_all⟩
    obtain ⟨t, ht, hqt, _, ht0', htlast'⟩ := hfor_all q0 hq0_ham
    have hge2 : 2 ≤ intDeg G q0.toFinset w := by
      have hpd := pathDeg_le_intDeg hq0_ham.2.1 hq0_ham.2.2.1 (by omega : 2 ≤ q0.length) ht
      rw [hqt] at hpd
      have : pathDeg q0.length t = 2 := by unfold pathDeg; simp [ht0', htlast']
      omega
    have hu_not_q0 : u ∉ q0.toFinset := by
      intro hu_in
      have hu_q0 : u ∈ q0 := List.mem_toFinset.mp hu_in
      have hu_p : u ∈ p := by
        rcases hu with rfl | rfl <;> exact List.getElem_mem _
      have hnd_fl : (p' :: q0 :: R).flatten.Nodup := hopt1.1.nodup_flatten
      have hu_p' : u ∈ p' := by rw [← hp'_last]; exact List.getLast_mem hp'_ne
      simp only [List.flatten_cons, List.nodup_append] at hnd_fl
      exact hnd_fl.2.2 u hu_p' u (List.mem_append_left _ hu_q0) rfl
    have hlt3 : intDeg G q0.toFinset w < 3 := by
      have hssub : G.neighborFinset w ∩ q0.toFinset ⊂ G.neighborFinset w := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq => ?_⟩
        have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr hadj.symm
        rw [← heq, Finset.mem_inter] at hu_mem
        exact hu_not_q0 hu_mem.2
      have hlt := Finset.card_lt_card hssub
      have hdeg : (G.neighborFinset w).card = 3 := by
        rw [G.card_neighborFinset_eq_degree]; exact hreg w
      unfold intDeg; omega
    omega
lemma tip_save_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {Q : List V} (hQ_ne : Q ≠ []) (hQ_ch : Q.IsChain G.Adj) (hQ_nd : Q.Nodup)
    (hQ_mod : Q.length % 3 = 2) (hproper : Q.toFinset.card < Fintype.card V)
    (hno : NoOutEnd G Q.toFinset)
    {m1 : ℕ} (hm1 : m1 ≤ 4) (ha1_lt : 3 * m1 + 2 < Q.length)
    (ha1_deg : intDeg G Q.toFinset (Q[3 * m1 + 2]'ha1_lt) = 2)
    (hb3 : ∀ q, IsHamPathOn G Q.toFinset q →
      ∃ t, ∃ ht : t < q.length, q[t]'ht = Q[3 * m1 + 2]'ha1_lt ∧
        t % 3 = 2 ∧ t ≠ 0 ∧ t ≠ q.length - 1) :
    ∃ D : Finset V, D ⊆ Q.toFinset ∧ D.card ≤ (Q.length + 1) / 3 ∧
      DomOn G D Q.toFinset ∧
      ∀ (t : ℕ) (ht : t < Q.length), 3 * m1 + 2 ≤ t → t % 3 = 2 → Q[t]'ht ∈ D := by
  set L := Q.length
  set a1 := 3 * m1 + 2
  have hQ_ham : IsHamPathOn G Q.toFinset Q := ⟨hQ_ne, hQ_ch, hQ_nd, rfl⟩
  let Ridx : Finset (Fin L) := Finset.univ.filter (fun t : Fin L => a1 ≤ t.1 ∧ t.1 % 3 = 2)
  set D_right : Finset V := insert (Q[L - 1]'(by omega)) (Ridx.image (fun t => Q[t.1]'t.2))
  have hDr_sub : D_right ⊆ Q.toFinset := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact List.mem_toFinset.mpr (List.getElem_mem _)
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem
      exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hDr_mem : ∀ (t : ℕ) (ht : t < L), a1 ≤ t → t % 3 = 2 → Q[t]'ht ∈ D_right := by
    intro t ht hge hmod
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨t, ht⟩, ?_, rfl⟩)
    simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hge, hmod⟩
  have hDr_card : D_right.card ≤ (L + 1) / 3 - m1 := by
    have hR_card : Ridx.card ≤ (L - 2) / 3 - m1 := by
      have hcard_fin : (Finset.range ((L - 2) / 3 - m1)).card = (L - 2) / 3 - m1 := Finset.card_range _
      rw [← hcard_fin]
      refine Finset.card_le_card_of_injOn (fun t : Fin L => (t.1 - a1) / 3) ?_ ?_
      · intro t ht
        simp only [Ridx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t1 ht1 t2 ht2 heq
        simp only [Ridx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        dsimp only at heq
        exact Fin.ext (by omega)
    have h1 : D_right.card ≤ (Ridx.image (fun t => Q[t.1]'t.2)).card + 1 :=
      Finset.card_insert_le (Q[L - 1]'(by omega)) (Ridx.image (fun t => Q[t.1]'t.2))
    have h2 := Finset.card_image_le (f := fun t : Fin L => Q[t.1]'t.2) (s := Ridx)
    have hdiv : (L + 1) / 3 = (L - 2) / 3 + 1 := by omega
    have hm1_le : m1 ≤ (L - 2) / 3 := by omega
    omega
  have hDr_dom : ∀ (t : ℕ) (ht : t < L), a1 - 1 ≤ t →
      Q[t]'ht ∈ D_right ∨ ∃ u ∈ D_right, G.Adj (Q[t]'ht) u := by
    intro t ht hge
    by_cases hlast : t = L - 1
    · left; subst hlast; exact Finset.mem_insert_self _ _
    · have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hcases with hm0 | hm1' | hm2
      ·
        right
        refine ⟨Q[t - 1]'(by omega), hDr_mem (t - 1) (by omega) (by omega) (by omega), ?_⟩
        have h := isChain_adj_succ hQ_ch (by omega : t - 1 + 1 < L)
        have heq : t - 1 + 1 = t := by omega
        simpa [heq] using h.symm
      ·
        right
        refine ⟨Q[t + 1]'(by omega), hDr_mem (t + 1) (by omega) (by omega) (by omega), ?_⟩
        exact isChain_adj_succ hQ_ch (by omega)
      · left; exact hDr_mem t ht (by omega) hm2
  let T := Q.take a1
  have hTL : T.length = a1 := List.length_take_of_le (by omega)
  have hT_ne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hT_ch : T.IsChain G.Adj := isChain_take hQ_ch a1
  have hT_nd : T.Nodup := hQ_nd.take
  have hT_ham : IsHamPathOn G T.toFinset T := ⟨hT_ne, hT_ch, hT_nd, rfl⟩
  have hT_sub : T.toFinset ⊆ Q.toFinset := by
    intro v hv; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hT_proper : T.toFinset.card < Fintype.card V :=
    lt_of_le_of_lt (Finset.card_le_card hT_sub) hproper
  have hT_last_eq : T[a1 - 1]'(by omega) = Q[a1 - 1]'(by omega) := List.getElem_take
  have hQa1_not_T : Q[a1]'ha1_lt ∉ T.toFinset := by
    intro hmem
    obtain ⟨k, hk, hkq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
    have hkq' : Q[k]'(by omega) = Q[a1]'ha1_lt := by simpa [T, List.getElem_take] using hkq
    have := (List.Nodup.getElem_inj_iff hQ_nd).mp hkq'
    omega
  have hT_last_deg : intDeg G T.toFinset (T[a1 - 1]'(by omega)) ≤ 2 := by
    have hadj_a1 : G.Adj (T[a1 - 1]'(by omega)) (Q[a1]'ha1_lt) := by
      rw [hT_last_eq]
      have h := isChain_adj_succ hQ_ch (by omega : a1 - 1 + 1 < L)
      have heq : a1 - 1 + 1 = a1 := by omega
      simpa [heq] using h
    have hssub : G.neighborFinset (T[a1 - 1]'(by omega)) ∩ T.toFinset ⊂
        G.neighborFinset (T[a1 - 1]'(by omega)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq => ?_⟩
      have hm : Q[a1]'ha1_lt ∈ G.neighborFinset (T[a1 - 1]'(by omega)) :=
        (G.mem_neighborFinset _ _).mpr hadj_a1
      rw [← heq, Finset.mem_inter] at hm
      exact hQa1_not_T hm.2
    have hlt := Finset.card_lt_card hssub
    have hdeg : (G.neighborFinset (T[a1 - 1]'(by omega))).card = 3 := by
      rw [G.card_neighborFinset_eq_degree]; exact hreg _
    unfold intDeg; omega
  by_cases hall_tip : ∀ T', IsHamPathOn G T.toFinset T' → ∀ (hT'0 : 0 < T'.length),
      T'[T'.length - 1]'(by omega) = T[a1 - 1]'(by omega) → intDeg G T.toFinset (T'[0]'hT'0) = 3
  ·
    obtain ⟨D_left, hDl_sub, hDl_card, hDl_dom⟩ :=
      lemma5_tip hreg hconn hdf hm1 hT_ham hTL hT_proper hT_last_deg hall_tip
    refine ⟨D_left ∪ D_right, Finset.union_subset (hDl_sub.trans hT_sub) hDr_sub, ?_, ?_,
      fun t ht hge hmod => Finset.mem_union_right _ (hDr_mem t ht hge hmod)⟩
    · calc (D_left ∪ D_right).card ≤ D_left.card + D_right.card := Finset.card_union_le _ _
        _ ≤ m1 + ((L + 1) / 3 - m1) := Nat.add_le_add hDl_card hDr_card
        _ = (L + 1) / 3 := by omega
    · intro v hv
      obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hv
      by_cases hlt : t < a1 - 1
      · have hv_tk : Q[t]'ht ∈ (T.take (a1 - 1)).toFinset := by
          rw [List.mem_toFinset]
          have : Q[t]'ht = (T.take (a1 - 1))[t]'(by simp [T, List.length_take]; omega) := by
            simp [T, List.getElem_take]
          rw [this]; exact List.getElem_mem _
        exact domOn_mono Finset.subset_union_left hDl_dom _ hv_tk
      · rcases hDr_dom t ht (by omega) with hm | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ hm)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
  ·
    push Not at hall_tip
    obtain ⟨T', hT'_ham, hT'0, hT'_last, hT'_ne3⟩ := hall_tip
    have hT'_len : T'.length = a1 := by
      rw [hT'_ham.length_eq, List.toFinset_card_of_nodup hT_nd, hTL]
    let Q' := T' ++ Q.drop a1
    have hQ'_len : Q'.length = L := by simp [Q', hT'_len]; omega
    have hQ'_ch : Q'.IsChain G.Adj := by
      apply isChain_append_of_adj hT'_ham.2.1 (isChain_drop hQ_ch a1) hT'_ham.1
        (List.ne_nil_of_length_pos (by simp; omega))
      rw [List.getLast_eq_getElem, hT'_last, hT_last_eq, List.head_eq_getElem_zero, List.getElem_drop]
      have h := isChain_adj_succ hQ_ch (by omega : a1 - 1 + 1 < L)
      have heq : a1 - 1 + 1 = a1 := by omega
      simpa [heq] using h
    have hQ'_fin : Q'.toFinset = Q.toFinset := by
      ext v; simp only [Q', List.toFinset_append, Finset.mem_union, hT'_ham.2.2.2]
      constructor
      · rintro (h1 | h2)
        · exact hT_sub h1
        · exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp h2))
      · intro hv
        have := List.take_append_drop a1 Q
        have hmem : v ∈ Q.take a1 ++ Q.drop a1 := this.symm ▸ List.mem_toFinset.mp hv
        rcases List.mem_append.mp hmem with h1 | h2
        · exact Or.inl (List.mem_toFinset.mpr h1)
        · exact Or.inr (List.mem_toFinset.mpr h2)
    have hQ'_nd : Q'.Nodup := by
      rw [List.nodup_append]
      refine ⟨hT'_ham.2.2.1, hQ_nd.drop, fun x hx1 hx2 => ?_⟩
      have hxT : x ∈ T := List.mem_toFinset.mp (hT'_ham.2.2.2.symm ▸ List.mem_toFinset.mpr hx1)
      have hnd_sp : (Q.take a1 ++ Q.drop a1).Nodup := by rw [List.take_append_drop]; exact hQ_nd
      exact (List.nodup_append.mp hnd_sp).2.2 x hxT hx2
    have hQ'_ham : IsHamPathOn G Q.toFinset Q' := ⟨List.ne_nil_of_length_pos (by omega), hQ'_ch, hQ'_nd, hQ'_fin⟩
    have hdegQ : intDeg G Q.toFinset (T'[0]'hT'0) = 3 := by
      have h := hno Q' hQ'_ham
      have h0 : Q'[0]'(List.length_pos_of_ne_nil hQ'_ham.1) = T'[0]'hT'0 := by
        simp [Q', List.getElem_append_left hT'0]
      simpa [h0] using h
    have hdegT_lt : intDeg G T.toFinset (T'[0]'hT'0) < 3 := by
      have := intDeg_le_three G hreg T.toFinset (T'[0]'hT'0); omega
    have hex_w : ∃ w ∈ Q.toFinset, w ∉ T.toFinset ∧ G.Adj (T'[0]'hT'0) w := by
      by_contra hnone; push Not at hnone
      have hsub : G.neighborFinset (T'[0]'hT'0) ∩ Q.toFinset ⊆ G.neighborFinset (T'[0]'hT'0) ∩ T.toFinset := by
        intro w hw; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw ⊢
        refine ⟨hw.1, ?_⟩
        by_contra hnt; exact hnone w hw.2 hnt hw.1
      have := Finset.card_le_card hsub; unfold intDeg at hdegQ hdegT_lt; omega
    obtain ⟨w, hwQ, hwnT, hadj_w⟩ := hex_w
    obtain ⟨⟨j, hjL⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hwQ
    have hj_ge : a1 ≤ j := by
      by_contra hlt
      apply hwnT; rw [List.mem_toFinset]
      have : Q[j]'hjL = T[j]'(by omega) := by simp [T, List.getElem_take]
      rw [this]; exact List.getElem_mem _
    have hj_ne : j ≠ a1 := by
      intro hjeq; subst hjeq
      have hne1 : Q[a1 - 1]'(by omega) ≠ Q[a1 + 1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hQ_nd).mp h; omega
      have hne2 : T'[0]'hT'0 ≠ Q[a1 - 1]'(by omega) := by
        rw [← hT_last_eq, ← hT'_last]; intro h
        have := (List.Nodup.getElem_inj_iff hT'_ham.2.2.1).mp h; omega
      have hne3 : T'[0]'hT'0 ≠ Q[a1 + 1]'(by omega) := by
        intro h
        have hmT : Q[a1 + 1]'(by omega) ∈ T.toFinset := by
          rw [← h, ← hT'_ham.2.2.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        obtain ⟨k, hk, hkq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmT)
        have : Q[k]'(by omega) = Q[a1 + 1]'(by omega) := by simpa [T, List.getElem_take] using hkq
        have := (List.Nodup.getElem_inj_iff hQ_nd).mp this; omega
      have hsub : ({T'[0]'hT'0, Q[a1 - 1]'(by omega), Q[a1 + 1]'(by omega)} : Finset V) ⊆
          G.neighborFinset (Q[a1]'ha1_lt) ∩ Q.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl | rfl
        · exact ⟨hadj_w.symm, hT_sub (hT'_ham.2.2.2 ▸ List.mem_toFinset.mpr (List.getElem_mem _))⟩
        · refine ⟨?_, List.mem_toFinset.mpr (List.getElem_mem _)⟩
          have h := isChain_adj_succ hQ_ch (by omega : a1 - 1 + 1 < L)
          have heq : a1 - 1 + 1 = a1 := by omega
          simpa [heq] using h.symm
        · exact ⟨isChain_adj_succ hQ_ch (by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne2, hne3]), Finset.card_pair hne1] at hc
      unfold intDeg at ha1_deg; change (G.neighborFinset (Q[a1]'ha1_lt) ∩ Q.toFinset).card = 2 at ha1_deg; omega
    have hj_gt : a1 < j := by omega
    have hQ'_0 : Q'[0]'(by omega) = T'[0]'hT'0 := by simp [Q', List.getElem_append_left hT'0]
    have hQ'_j : Q'[j]'(by omega) = Q[j]'hjL := by
      simp only [Q', List.getElem_append_right (by omega : T'.length ≤ j), List.getElem_drop]
      congr 1; omega
    have hQ'_a1 : Q'[a1]'(by omega) = Q[a1]'ha1_lt := by
      simp only [Q', List.getElem_append_right (by omega : T'.length ≤ a1), List.getElem_drop]
      congr 1; omega
    have hQ''_ham := hQ'_ham.posaLeft (by omega : 1 ≤ j) (by omega : j < Q'.length)
      (by rw [hQ'_0, hQ'_j]; exact hadj_w)
    have hQ''_len : (posaLeft Q' j).length = L := by
      rw [hQ''_ham.length_eq, List.toFinset_card_of_nodup hQ_nd]
    have hQ''_at : (posaLeft Q' j)[j - 1 - a1]'(by omega) = Q[a1]'ha1_lt := by
      unfold posaLeft
      have htk : (Q'.take j).reverse.length = j := by rw [List.length_reverse, List.length_take]; omega
      rw [List.getElem_append_left (by omega), List.getElem_reverse, List.getElem_take]
      have hidx : (Q'.take j).length - 1 - (j - 1 - a1) = a1 := by rw [List.length_take]; omega
      rw [← hQ'_a1]; congr 1
    obtain ⟨t, ht, hqt, ht_mod, _, _⟩ := hb3 (posaLeft Q' j) hQ''_ham
    have hteq : t = j - 1 - a1 := (List.Nodup.getElem_inj_iff hQ''_ham.2.2.1).mp (hqt.trans hQ''_at.symm)
    have hj_mod : j % 3 = 2 := by omega
    have hQj_mem : Q[j]'hjL ∈ D_right := hDr_mem j hjL (by omega) hj_mod
    let mid := (T'.drop 1).take (3 * m1)
    have hmid_len : mid.length = 3 * m1 := by simp [mid, List.length_take, hT'_len]; omega
    have hmid_ch : mid.IsChain G.Adj := isChain_take (isChain_drop hT'_ham.2.1 1) (3 * m1)
    obtain ⟨hDl_card, hDl_dom⟩ := dom_zero_path hmid_ch (by omega : mid.length % 3 = 0)
    set D_left := pathPick mid 1
    have hDl_sub : D_left ⊆ mid.toFinset := pathPick_subset mid 1
    have hmid_sub_Q : mid.toFinset ⊆ Q.toFinset := by
      intro v hv
      have h1 : v ∈ T' := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hv))
      exact hT_sub (hT'_ham.2.2.2 ▸ List.mem_toFinset.mpr h1)
    refine ⟨D_left ∪ D_right, Finset.union_subset (hDl_sub.trans hmid_sub_Q) hDr_sub, ?_, ?_,
      fun t ht hge hmod => Finset.mem_union_right _ (hDr_mem t ht hge hmod)⟩
    · calc (D_left ∪ D_right).card ≤ D_left.card + D_right.card := Finset.card_union_le _ _
        _ ≤ m1 + ((L + 1) / 3 - m1) := Nat.add_le_add (by omega) hDr_card
        _ = (L + 1) / 3 := by omega
    · intro v hv
      by_cases hvT : v ∈ T.toFinset
      · have hvT' : v ∈ T'.toFinset := hT'_ham.2.2.2.symm ▸ hvT
        obtain ⟨⟨k, hk⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hvT'
        by_cases hk0 : k = 0
        · subst hk0
          exact Or.inr ⟨Q[j]'hjL, Finset.mem_union_right _ hQj_mem, hadj_w⟩
        · by_cases hklast : k = a1 - 1
          · have hveq : T'[k]'hk = Q[a1 - 1]'(by omega) := by
              have h1 : k = T'.length - 1 := by omega
              simpa [h1, hT_last_eq] using hT'_last
            rw [hveq]
            rcases hDr_dom (a1 - 1) (by omega) le_rfl with hm | ⟨u, hu, hadj⟩
            · exact Or.inl (Finset.mem_union_right _ hm)
            · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
          · have hv_mid : T'[k]'hk ∈ mid.toFinset := by
              rw [List.mem_toFinset]
              have : T'[k]'hk = mid[k - 1]'(by omega) := by
                simp only [mid, List.getElem_take, List.getElem_drop]; congr 1; omega
              rw [this]; exact List.getElem_mem _
            exact domOn_mono Finset.subset_union_left hDl_dom _ hv_mid
      · obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp hv
        have ht_ge : a1 ≤ t := by
          by_contra hlt; apply hvT; rw [List.mem_toFinset]
          have : Q[t]'ht = T[t]'(by omega) := by simp [T, List.getElem_take]
          rw [this]; exact List.getElem_mem _
        rcases hDr_dom t ht (by omega) with hm | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ hm)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
lemma tip_save_right {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3) (hdf : DiamondFree G)
    {Q : List V} (hQ_ne : Q ≠ []) (hQ_ch : Q.IsChain G.Adj) (hQ_nd : Q.Nodup)
    (hQ_mod : Q.length % 3 = 2) (hproper : Q.toFinset.card < Fintype.card V)
    (hno : NoOutEnd G Q.toFinset)
    {m2 : ℕ} (hm2 : m2 ≤ 4) (ha2_lt : 3 * m2 + 2 < Q.length)
    (ha2_deg : intDeg G Q.toFinset (Q[Q.length - 1 - (3 * m2 + 2)]'(by omega)) = 2)
    (hb3 : ∀ q, IsHamPathOn G Q.toFinset q →
      ∃ t, ∃ ht : t < q.length, q[t]'ht = Q[Q.length - 1 - (3 * m2 + 2)]'(by omega) ∧
        t % 3 = 2 ∧ t ≠ 0 ∧ t ≠ q.length - 1) :
    ∃ D : Finset V, D ⊆ Q.toFinset ∧ D.card ≤ (Q.length + 1) / 3 ∧
      DomOn G D Q.toFinset ∧
      ∀ (t : ℕ) (ht : t < Q.length), t ≤ Q.length - 1 - (3 * m2 + 2) → t % 3 = 2 → Q[t]'ht ∈ D := by
  have hrev_fin : Q.reverse.toFinset = Q.toFinset := by ext v; simp
  have hget : Q.reverse[3 * m2 + 2]'(by simp; omega) = Q[Q.length - 1 - (3 * m2 + 2)]'(by omega) := by
    rw [List.getElem_reverse]
  obtain ⟨D, hDsub, hDcard, hDdom, hDmem⟩ :=
    tip_save_left hreg hconn hdf (by simp [hQ_ne]) (isChain_reverse hQ_ch)
      (List.nodup_reverse.mpr hQ_nd) (by simp [hQ_mod]) (by rw [hrev_fin]; exact hproper)
      (by rw [hrev_fin]; exact hno) hm2 (by simp; omega)
      (by rw [hrev_fin, hget]; exact ha2_deg)
      (fun q hq => by rw [hget]; exact hb3 q (by rw [← hrev_fin]; exact hq))
  rw [hrev_fin] at hDsub hDdom
  rw [List.length_reverse] at hDcard
  refine ⟨D, hDsub, hDcard, hDdom, fun t ht hle hmod => ?_⟩
  have h := hDmem (Q.length - 1 - t) (by simp; omega) (by omega) (by omega)
  have hge : Q.reverse[Q.length - 1 - t]'(by simp; omega) = Q[t]'ht := by
    rw [List.getElem_reverse]; congr 1; omega
  rwa [hge] at h
private inductive PathCat where
  | c0 | c1o | c1is | c1iu | c2o2 | c2_11lo | c2_11hi | c2_ge14 | c2_0ok | c2_0bad
  deriving DecidableEq
set_option maxHeartbeats 800000 in
theorem h1_main (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : IsKConnected G 3)
    (hnovdp : ¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3)
    (hn40 : Fintype.card V ≤ 40) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  set n := Fintype.card V
  by_cases hn8 : n ≤ 8
  · exact small_cubic_dom G hreg (by have := hconn.1; omega) hn8
  · have hn10 : 10 ≤ n := by
      have hev := cubic_even_card G hreg
      rcases hev with ⟨k, hk⟩; omega
    have heven : n % 2 = 0 := by
      rcases cubic_even_card G hreg with ⟨k, hk⟩; omega
    have hdf : DiamondFree G := three_conn_cubic_diamond_free G hreg hconn (by omega)
    obtain ⟨S, hopt, hcan⟩ := exists_canon_optimal_vdp G hreg
    set m := S.length
    have hcov_idx : ∀ v : V, ∃ i : Fin m, v ∈ S[i.1]'i.2 := by
      intro v
      obtain ⟨p, hpS, hvp⟩ := List.mem_flatten.mp (hopt.1.cover v)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpS
      exact ⟨⟨i, hi⟩, hvp⟩
    have hdisj_idx : ∀ {i j : Fin m} {v : V}, v ∈ S[i.1]'i.2 → v ∈ S[j.1]'j.2 → i = j := by
      intro i j v hvi hvj
      by_contra hne
      obtain ⟨R, hperm⟩ := exists_perm_cons_cons i.2 j.2 (fun h => hne (Fin.ext h))
      have hnd := (hopt.of_perm hperm).1.nodup_flatten
      simp only [List.flatten_cons, List.nodup_append] at hnd
      exact hnd.2.2 v hvi v (List.mem_append_left _ hvj) rfl
    have hsum_len : (∑ i : Fin m, (S[i.1]'i.2).length) = n := by
      have h1 : (S.map List.length).sum = n := hopt.1.sum_lengths
      rw [← h1]
      rw [Fin.sum_univ_def]
      have hmap : (List.finRange m).map (fun i : Fin m => (S[i.1]'i.2).length) = S.map List.length := by
        apply List.ext_getElem (by simp [m])
        intro k h1 h2; simp
      rw [hmap]
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 0 ∨ m = 1 := by omega
      rcases hm1 with hm0 | hm1
      · have : n = 0 := by
          have hS0 : S = [] := List.eq_nil_of_length_eq_zero hm0
          have h1 := hopt.1.sum_lengths; rw [hS0] at h1; simpa using h1.symm
        omega
      · apply hnovdp
        refine ⟨S, fun p hp => hopt.1.chain p hp, fun v => List.mem_flatten.mp (hopt.1.cover v), ?_⟩
        have hS1 : S = [S[0]'(by omega)] := List.ext_getElem (by simp; exact hm1) (fun k h1 h2 => by
          have hk0 : k = 0 := by simp at h2; exact h2
          subst hk0; rfl)
        have hL : (S[0]'(by omega)).length = n := by
          have := hopt.1.sum_lengths; rw [hS1] at this; simpa using this
        rw [hS1]; simp [hL]
    have hproper_i : ∀ i : Fin m, (S[i.1]'i.2).toFinset.card < n := by
      intro i
      have hj : ∃ j : Fin m, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨j, hji⟩ := hj
      have hlen_pos : 0 < (S[j.1]'j.2).length := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem j.2))
      have hcard_i : (S[i.1]'i.2).toFinset.card = (S[i.1]'i.2).length :=
        List.toFinset_card_of_nodup (hopt.1.nodup_mem (List.getElem_mem i.2))
      have hle_sum : (S[i.1]'i.2).length + (S[j.1]'j.2).length ≤ ∑ k : Fin m, (S[k.1]'k.2).length := by
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have h := Finset.sum_le_sum_of_subset (f := fun k : Fin m => (S[k.1]'k.2).length) hsub
        rwa [Finset.sum_pair hji.symm] at h
      omega
    have hwaste_lb : 3 * ((n + 2) / 3 + 1) ≤ n + ∑ i : Fin m, pathWaste (S[i.1]'i.2).length := by
      have hgt : (n + 2) / 3 < (S.map (fun p => (p.length + 2) / 3)).sum := by
        by_contra hle; push Not at hle
        exact hnovdp ⟨S, fun p hp => hopt.1.chain p hp, fun v => List.mem_flatten.mp (hopt.1.cover v), hle⟩
      have h3 : 3 * (S.map (fun p => (p.length + 2) / 3)).sum =
          (∑ i : Fin m, (S[i.1]'i.2).length) + ∑ i : Fin m, pathWaste (S[i.1]'i.2).length := by
        rw [← Finset.sum_add_distrib]
        have hmap : (List.finRange m).map (fun i : Fin m => ((S[i.1]'i.2).length + 2) / 3) =
            S.map (fun p => (p.length + 2) / 3) := by
          apply List.ext_getElem (by simp [m]); intro k _ _; simp
        have hsum_eq : (S.map (fun p => (p.length + 2) / 3)).sum =
            ∑ i : Fin m, ((S[i.1]'i.2).length + 2) / 3 := by
          rw [Fin.sum_univ_def, hmap]
        rw [hsum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => three_mul_ceil_div_three _)
      omega
    let isActive : Fin m × Bool → Prop := fun a =>
      let p := S[a.1.1]'a.1.2
      have hp0 : 0 < p.length := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem a.1.2))
      if a.2 = false then
        (p.length % 3 = 1 ∧ intDeg G p.toFinset (p[0]'hp0) < 3) ∨
        (p.length % 3 = 2 ∧ intDeg G p.toFinset (p[0]'hp0) < 3 ∧ intDeg G p.toFinset (p[p.length - 1]'(by omega)) < 3)
      else
        p.length % 3 = 2 ∧ intDeg G p.toFinset (p[p.length - 1]'(by omega)) < 3
    let Arrows : Finset (Fin m × Bool) := Finset.univ.filter (fun a => isActive a)
    let arrowSrc : Fin m × Bool → V := fun a =>
      let p := S[a.1.1]'a.1.2
      have hp0 : 0 < p.length := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem a.1.2))
      if a.2 = false then p[0]'hp0 else p[p.length - 1]'(by omega)
    have hex_arrow_tgt : ∀ a ∈ Arrows, ∃ (j : Fin m) (w : V),
        j ≠ a.1 ∧ w ∈ S[j.1]'j.2 ∧ G.Adj (arrowSrc a) w ∧
        ((S[a.1.1]'a.1.2).length = 1 ∧ (S[j.1]'j.2).length = 35 ∧ m = 2 →
          ∃ t, ∃ ht : t < (S[j.1]'j.2).length, (S[j.1]'j.2)[t]'ht = w ∧ (t ≤ 14 ∨ 20 ≤ t)) := by
      intro a ha
      have hact : isActive a := (Finset.mem_filter.mp ha).2
      set p := S[a.1.1]'a.1.2
      have hp0 : 0 < p.length := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem a.1.2))
      have hdeg_lt : intDeg G p.toFinset (arrowSrc a) < 3 := by
        dsimp only [isActive, arrowSrc] at hact ⊢
        cases h2 : a.2
        · simp only [h2, ↓reduceIte] at hact ⊢
          rcases hact with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
        · simp only [h2, Bool.true_eq_false, ↓reduceIte] at hact ⊢
          exact hact.2
      obtain ⟨w0, hadj0, hwn0⟩ := exists_external_neighbor hreg hdeg_lt
      obtain ⟨j0, hw0_mem⟩ := hcov_idx w0
      have hj0_ne : j0 ≠ a.1 := fun heq => hwn0 (List.mem_toFinset.mpr (by simpa [heq] using hw0_mem))
      by_cases h35 : p.length = 1 ∧ (S[j0.1]'j0.2).length = 35 ∧ m = 2
      ·
        rcases h35 with ⟨hp1, hQ35, hm2⟩
        set Q := S[j0.1]'j0.2
        have hp1' : (S[a.1.1]'a.1.2).length = 1 := hp1
        have hQ35' : (S[j0.1]'j0.2).length = 35 := hQ35
        have hv_eq : arrowSrc a = p[0]'hp0 := by
          dsimp only [arrowSrc]; split
          · rfl
          · congr 1; omega
        have hnb_in_Q : ∀ w ∈ G.neighborFinset (arrowSrc a), w ∈ Q := by
          intro w hw
          have hadj_w : G.Adj (arrowSrc a) w := (G.mem_neighborFinset _ _).mp hw
          obtain ⟨j', hj'_mem⟩ := hcov_idx w
          have hj'_ne_a : j' ≠ a.1 := by
            intro heq; rw [heq] at hj'_mem
            have hw_eq : w = p[0]'hp0 := by
              obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hj'_mem
              have : k = 0 := by change k < p.length at hk; omega
              subst this; exact hkw.symm
            rw [hv_eq, hw_eq] at hadj_w; exact G.ne_of_adj hadj_w rfl
          have hj'_eq_j0 : j' = j0 := by
            have h1 : j'.1 ≠ a.1.1 := fun h => hj'_ne_a (Fin.ext h)
            have h2 : j0.1 ≠ a.1.1 := fun h => hj0_ne (Fin.ext h)
            have h3 := j'.2; have h4 := j0.2; have h5 := a.1.2
            apply Fin.ext; omega
          rwa [hj'_eq_j0] at hj'_mem
        let idxSet : Finset ℕ := (G.neighborFinset (arrowSrc a)).image (fun w => Q.idxOf w)
        have hidx_card : idxSet.card = 3 := by
          rw [Finset.card_image_of_injOn]
          · rw [G.card_neighborFinset_eq_degree]; exact hreg _
          · intro w1 hw1 w2 hw2 heq
            have h1 := hnb_in_Q w1 hw1; have h2 := hnb_in_Q w2 hw2
            have hl1 := List.idxOf_lt_length_of_mem h1; have hl2 := List.idxOf_lt_length_of_mem h2
            rw [← List.getElem_idxOf hl1, ← List.getElem_idxOf hl2]; simp [heq]
        have hidx_prop : ∀ t ∈ idxSet, t < 35 ∧ t % 3 = 2 := by
          intro t ht
          obtain ⟨w, hw_nb, rfl⟩ := Finset.mem_image.mp ht
          have hwQ := hnb_in_Q w hw_nb
          have hl : Q.idxOf w < Q.length := List.idxOf_lt_length_of_mem hwQ
          have hget : Q[Q.idxOf w]'hl = w := List.getElem_idxOf hl
          have hprops := opt_arrow_props hreg hopt hj0_ne.symm (by omega : p.length % 3 ≠ 0)
            (Or.inl hv_eq) hwQ ((G.mem_neighborFinset _ _).mp hw_nb)
          have hQ_ham : IsHamPathOn G Q.toFinset Q :=
            ⟨hopt.1.nonempty _ (List.getElem_mem j0.2), hopt.1.chain _ (List.getElem_mem j0.2),
             hopt.1.nodup_mem (List.getElem_mem j0.2), rfl⟩
          obtain ⟨t', ht', hqt', hmod', _, _⟩ := (hprops.2.2 (by omega)).2 Q hQ_ham
          have heq : t' = Q.idxOf w := (List.Nodup.getElem_inj_iff hQ_ham.2.2.1).mp (hqt'.trans hget.symm)
          have hQ_len_eq : Q.length = 35 := hQ35
          exact ⟨by omega, by rw [← heq]; exact hmod'⟩
        have hex_good : ∃ t ∈ idxSet, t ≤ 14 ∨ 20 ≤ t := by
          by_contra hnone; push Not at hnone
          have hsub : idxSet ⊆ {17} := by
            intro t ht
            have hp := hidx_prop t ht; have hng := hnone t ht
            rw [Finset.mem_singleton]; omega
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
        obtain ⟨t, ht_in, ht_good⟩ := hex_good
        obtain ⟨w, hw_nb, htw⟩ := Finset.mem_image.mp ht_in
        have hwQ := hnb_in_Q w hw_nb
        have hl : Q.idxOf w < Q.length := List.idxOf_lt_length_of_mem hwQ
        have hQ_len_eq : Q.length = 35 := hQ35
        refine ⟨j0, w, hj0_ne, hwQ, (G.mem_neighborFinset _ _).mp hw_nb, fun _ =>
          ⟨t, by omega, by simpa [htw] using List.getElem_idxOf hl, ht_good⟩⟩
      · refine ⟨j0, w0, hj0_ne, hw0_mem, hadj0, fun h => absurd h h35⟩
    let arrowTgt : Fin m × Bool → Fin m := fun a =>
      if ha : a ∈ Arrows then (hex_arrow_tgt a ha).choose else a.1
    let arrowVert : Fin m × Bool → V := fun a =>
      if ha : a ∈ Arrows then (hex_arrow_tgt a ha).choose_spec.choose else arrowSrc a
    have harrow_spec : ∀ a (ha : a ∈ Arrows),
        arrowTgt a ≠ a.1 ∧ arrowVert a ∈ S[(arrowTgt a).1]'(arrowTgt a).2 ∧
        G.Adj (arrowSrc a) (arrowVert a) ∧
        ((S[a.1.1]'a.1.2).length = 1 ∧ (S[(arrowTgt a).1]'(arrowTgt a).2).length = 35 ∧ m = 2 →
          ∃ t, ∃ ht : t < (S[(arrowTgt a).1]'(arrowTgt a).2).length,
            (S[(arrowTgt a).1]'(arrowTgt a).2)[t]'ht = arrowVert a ∧ (t ≤ 14 ∨ 20 ≤ t)) := by
      intro a ha
      simp only [arrowTgt, arrowVert, ha, ↓reduceDIte]
      exact (hex_arrow_tgt a ha).choose_spec.choose_spec
    let inArrows : Fin m → Finset (Fin m × Bool) := fun j => Arrows.filter (fun a => arrowTgt a = j)
    have hinArrow_props : ∀ j a, a ∈ inArrows j →
        (S[j.1]'j.2).length % 3 ≠ 1 ∧
        ((S[j.1]'j.2).length % 3 = 0 → arrowVert a ∈ pathPick (S[j.1]'j.2) 1) ∧
        ((S[j.1]'j.2).length % 3 = 2 →
          intDeg G (S[j.1]'j.2).toFinset (arrowVert a) = 2 ∧
          ∀ q, IsHamPathOn G (S[j.1]'j.2).toFinset q →
            ∃ t, ∃ ht : t < q.length, q[t]'ht = arrowVert a ∧ t % 3 = 2 ∧ t ≠ 0 ∧ t ≠ q.length - 1) := by
      intro j a ha
      have haA : a ∈ Arrows := (Finset.mem_filter.mp ha).1
      have htg : arrowTgt a = j := (Finset.mem_filter.mp ha).2
      have hsp := harrow_spec a haA
      rw [htg] at hsp
      have hact : isActive a := (Finset.mem_filter.mp haA).2
      have hmod : (S[a.1.1]'a.1.2).length % 3 ≠ 0 := by
        dsimp only [isActive] at hact
        cases h2 : a.2
        · simp only [h2, ↓reduceIte] at hact; rcases hact with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
        · simp only [h2, Bool.true_eq_false, ↓reduceIte] at hact; omega
      have hsrc : arrowSrc a = (S[a.1.1]'a.1.2)[0]'(List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem a.1.2))) ∨
          arrowSrc a = (S[a.1.1]'a.1.2)[(S[a.1.1]'a.1.2).length - 1]'(by have := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem a.1.2)); omega) := by
        dsimp only [arrowSrc]; split <;> [exact Or.inl rfl; exact Or.inr rfl]
      exact opt_arrow_props hreg hopt hsp.1.symm hmod hsrc hsp.2.1 hsp.2.2.1
    have hex_per_path : ∀ i : Fin m, ∃ (cat : PathCat) (Di : Finset V),
        Di ⊆ (S[i.1]'i.2).toFinset ∧
        (∀ v ∈ S[i.1]'i.2,
          (v ∈ Di ∨ ∃ u ∈ Di, G.Adj v u) ∨
          (∃ a ∈ Arrows, a.1 = i ∧ arrowSrc a = v)) ∧
        (∀ a ∈ inArrows i, arrowVert a ∈ Di) ∧
        (match cat with
         | .c0 => (S[i.1]'i.2).length % 3 = 0 ∧ 3 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card ≤ (S[i.1]'i.2).length ∧
             (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c1o => (S[i.1]'i.2).length % 3 = 1 ∧ 1 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card + 1 ≤ (S[i.1]'i.2).length ∧
             (Arrows.filter (fun a => a.1 = i)).card = 1
         | .c1is => (S[i.1]'i.2).length % 3 = 1 ∧ 13 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card + 1 ≤ (S[i.1]'i.2).length ∧
             (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c1iu => (S[i.1]'i.2).length % 3 = 1 ∧ 22 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card ≤ (S[i.1]'i.2).length + 2 ∧
             (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c2o2 => (S[i.1]'i.2).length % 3 = 2 ∧ 2 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card + 2 ≤ (S[i.1]'i.2).length ∧
             (Arrows.filter (fun a => a.1 = i)).card = 2
         | .c2_11lo => (S[i.1]'i.2).length % 3 = 2 ∧ 11 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card + 2 ≤ (S[i.1]'i.2).length ∧
             (Arrows.filter (fun a => a.1 = i)).card = 1
         | .c2_11hi => (S[i.1]'i.2).length % 3 = 2 ∧ 11 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card ≤ (S[i.1]'i.2).length + 1 ∧
             (Arrows.filter (fun a => a.1 = i)).card = 1 ∧ 2 ≤ (inArrows i).card
         | .c2_ge14 => (S[i.1]'i.2).length % 3 = 2 ∧ 14 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card ≤ (S[i.1]'i.2).length + 1 ∧
             (Arrows.filter (fun a => a.1 = i)).card = 1
         | .c2_0ok => (S[i.1]'i.2).length % 3 = 2 ∧ 17 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card ≤ (S[i.1]'i.2).length + 1 ∧
             (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c2_0bad => (S[i.1]'i.2).length % 3 = 2 ∧ 35 ≤ (S[i.1]'i.2).length ∧
             3 * Di.card ≤ (S[i.1]'i.2).length + 4 ∧
             (Arrows.filter (fun a => a.1 = i)).card = 0 ∧ 1 ≤ (inArrows i).card ∧
             (∀ a ∈ inArrows i, ∀ t (ht : t < (S[i.1]'i.2).length),
               (S[i.1]'i.2)[t]'ht = arrowVert a → 15 ≤ t ∧ t + 15 ≤ (S[i.1]'i.2).length - 1)) := by
      intro i
      set p := S[i.1]'i.2
      have hp_ne : p ≠ [] := hopt.1.nonempty _ (List.getElem_mem i.2)
      have hp_ch : p.IsChain G.Adj := hopt.1.chain _ (List.getElem_mem i.2)
      have hp_nd : p.Nodup := hopt.1.nodup_mem (List.getElem_mem i.2)
      have hp_ham : IsHamPathOn G p.toFinset p := ⟨hp_ne, hp_ch, hp_nd, rfl⟩
      have hp0 : 0 < p.length := List.length_pos_of_ne_nil hp_ne
      have hp_can : IsCanonPath G p := hcan p (List.getElem_mem i.2)
      have hprop := hproper_i i
      have hsent_eq : Arrows.filter (fun a => a.1 = i) =
          ({(i, false), (i, true)} : Finset (Fin m × Bool)).filter (fun a => isActive a) := by
        ext ⟨j, b⟩
        simp only [Arrows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        cases b <;> tauto
      have hmod_cases : p.length % 3 = 0 ∨ p.length % 3 = 1 ∨ p.length % 3 = 2 := by omega
      rcases hmod_cases with hmod0 | hmod1 | hmod2
      ·
        obtain ⟨hDcard, hDdom⟩ := dom_zero_path hp_ch hmod0
        refine ⟨.c0, pathPick p 1, pathPick_subset p 1, ?_, ?_, ?_⟩
        · intro v hv
          left
          have := dom_zero_path hp_ch hmod0
          obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
          have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
          rcases hc with ht0 | ht1 | ht2
          · exact Or.inr ⟨p[t + 1]'(by omega), getElem_mem_pathPick (by omega) (by omega), isChain_adj_succ hp_ch (by omega)⟩
          · exact Or.inl (getElem_mem_pathPick ht ht1)
          · refine Or.inr ⟨p[t - 1]'(by omega), getElem_mem_pathPick (by omega) (by omega), ?_⟩
            have h := isChain_adj_succ hp_ch (by omega : t - 1 + 1 < p.length)
            have heq : t - 1 + 1 = t := by omega
            simpa [heq] using h.symm
        · intro a ha; exact (hinArrow_props i a ha).2.1 hmod0
        · refine ⟨hmod0, by omega, ?_, ?_⟩
          · have hc := pathPick_card_le p 1 (by omega); omega
          · rw [hsent_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha hact
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · dsimp only [isActive] at hact; simp only [↓reduceIte] at hact
              rcases hact with ⟨h1, _⟩ | ⟨h2, _, _⟩
              · change p.length % 3 = 1 at h1; omega
              · change p.length % 3 = 2 at h2; omega
            · dsimp only [isActive] at hact; simp only [Bool.true_eq_false, ↓reduceIte] at hact
              have h2 : p.length % 3 = 2 := hact.1; omega
      ·
        have hno_in : inArrows i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha; exact (hinArrow_props i a ha).1 hmod1
        rcases hp_can.1 hmod1 with ⟨_, hlt0⟩ | hno
        ·
          obtain ⟨hDcard, hDdom⟩ := dom_one_path_drop0 hp_ch hmod1
          refine ⟨.c1o, pathPick p 2, pathPick_subset p 2, ?_, fun a ha => by rw [hno_in] at ha; simp at ha, ?_⟩
          · intro v hv
            obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
            by_cases ht0 : t = 0
            · subst ht0
              right
              refine ⟨(i, false), ?_, rfl, rfl⟩
              simp only [Arrows, Finset.mem_filter, Finset.mem_univ, true_and, isActive, ↓reduceIte]
              exact Or.inl ⟨hmod1, hlt0⟩
            · left; exact hDdom t ht (by omega)
          · refine ⟨hmod1, by omega, by omega, ?_⟩
            rw [hsent_eq]
            have hset : ({(i, false), (i, true)} : Finset (Fin m × Bool)).filter (fun a => isActive a) = {(i, false)} := by
              ext ⟨j, b⟩
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              cases b
              · simp only [and_true, Bool.false_eq_true, and_false, or_false]
                constructor
                · intro h; exact h.1
                · rintro rfl; refine ⟨rfl, ?_⟩
                  dsimp only [isActive]; simp only [↓reduceIte]; exact Or.inl ⟨hmod1, hlt0⟩
              · simp only [Bool.true_eq_false, and_false, false_or, and_true, iff_false, not_and]
                rintro rfl hact; dsimp only [isActive] at hact; simp only [Bool.true_eq_false, ↓reduceIte] at hact; have h2 : p.length % 3 = 2 := hact.1; omega
            rw [hset, Finset.card_singleton]
        ·
          have hsent0 : (Arrows.filter (fun a => a.1 = i)).card = 0 := by
            rw [hsent_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha hact
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · dsimp only [isActive] at hact; simp only [↓reduceIte] at hact
              rcases hact with ⟨_, hlt⟩ | ⟨h2, _, _⟩
              · have h3 := hno p hp_ham; change intDeg G p.toFinset (p[0]'hp0) < 3 at hlt; omega
              · change p.length % 3 = 2 at h2; omega
            · dsimp only [isActive] at hact; simp only [Bool.true_eq_false, ↓reduceIte] at hact
              have h2 : p.length % 3 = 2 := hact.1; omega
          by_cases hle10 : p.length ≤ 10
          · exfalso
            exact no_noOutEnd_small G hreg hconn (fun h => by rw [h, Finset.card_univ] at hprop; omega) hp_ham hno (by omega)
          · by_cases h13 : p.length = 13
            · obtain ⟨D, hDsub, hDcard, hDdom⟩ := lemma3_len13 hreg hconn hdf hp_ham h13 hprop hno
              exact ⟨.c1is, D, hDsub, fun v hv => Or.inl (hDdom v (List.mem_toFinset.mpr hv)),
                fun a ha => by rw [hno_in] at ha; simp at ha, ⟨hmod1, by omega, by omega, hsent0⟩⟩
            · by_cases h16 : p.length = 16
              · obtain ⟨D, hDsub, hDcard, hDdom⟩ := lemma3_len16 hreg hconn hdf hp_ham h16 hprop hno
                exact ⟨.c1is, D, hDsub, fun v hv => Or.inl (hDdom v (List.mem_toFinset.mpr hv)),
                  fun a ha => by rw [hno_in] at ha; simp at ha, ⟨hmod1, by omega, by omega, hsent0⟩⟩
              · by_cases h19 : p.length = 19
                · obtain ⟨D, hDsub, hDcard, hDdom⟩ := lemma3_len19 hreg hconn hdf hp_ham h19 hprop hno
                  exact ⟨.c1is, D, hDsub, fun v hv => Or.inl (hDdom v (List.mem_toFinset.mpr hv)),
                    fun a ha => by rw [hno_in] at ha; simp at ha, ⟨hmod1, by omega, by omega, hsent0⟩⟩
                ·
                  refine ⟨.c1iu, pathPick p 0, pathPick_subset p 0, ?_,
                    fun a ha => by rw [hno_in] at ha; simp at ha, ⟨hmod1, by omega, ?_, hsent0⟩⟩
                  · intro v hv; left
                    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                    have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
                    rcases hc with ht0 | ht1 | ht2
                    · exact Or.inl (getElem_mem_pathPick ht ht0)
                    · refine Or.inr ⟨p[t - 1]'(by omega), getElem_mem_pathPick (by omega) (by omega), ?_⟩
                      have h := isChain_adj_succ hp_ch (by omega : t - 1 + 1 < p.length)
                      have heq : t - 1 + 1 = t := by omega
                      simpa [heq] using h.symm
                    · exact Or.inr ⟨p[t + 1]'(by omega), getElem_mem_pathPick (by omega) (by omega), isChain_adj_succ hp_ch (by omega)⟩
                  · have hc := pathPick_card_le p 0 (by omega); omega
      ·
        have h2_mem_pick2 : ∀ a ∈ inArrows i, arrowVert a ∈ pathPick p 2 := by
          intro a ha
          obtain ⟨t, ht, hqt, htmod, _, _⟩ := (hinArrow_props i a ha).2.2 hmod2 |>.2 p hp_ham
          rw [← hqt]; exact getElem_mem_pathPick ht htmod
        rcases hp_can.2 hmod2 with ⟨_, hlt0, hltL⟩ | ⟨hmo, _, hdeg0, hltL⟩ | hno
        ·
          have hdom_int := (dom_two_path_interior hp_ch hmod2).2
          refine ⟨.c2o2, pathPick p 2, pathPick_subset p 2, ?_, h2_mem_pick2, ?_⟩
          · intro v hv
            obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
            by_cases ht0 : t = 0
            · subst ht0; right; refine ⟨(i, false), ?_, rfl, rfl⟩
              simp only [Arrows, Finset.mem_filter, Finset.mem_univ, true_and, isActive, ↓reduceIte]
              exact Or.inr ⟨hmod2, hlt0, hltL⟩
            · by_cases htL : t = p.length - 1
              · right; refine ⟨(i, true), ?_, rfl, ?_⟩
                · simp only [Arrows, Finset.mem_filter, Finset.mem_univ, true_and, isActive, Bool.true_eq_false, ↓reduceIte]
                  exact ⟨hmod2, hltL⟩
                · dsimp only [arrowSrc]; simp only [Bool.true_eq_false, ↓reduceIte]; change p[p.length - 1]'(by omega) = p[t]'ht; congr 1; omega
              · left; exact hdom_int t ht (by omega) (by omega)
          · refine ⟨hmod2, by omega, ?_, ?_⟩
            · have hc := pathPick_card_le p 2 (by omega); omega
            · rw [hsent_eq]
              have hset : ({(i, false), (i, true)} : Finset (Fin m × Bool)).filter (fun a => isActive a) =
                  {(i, false), (i, true)} := by
                rw [Finset.filter_eq_self]
                intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl
                · dsimp only [isActive]; simp only [↓reduceIte]; exact Or.inr ⟨hmod2, hlt0, hltL⟩
                · dsimp only [isActive]; simp only [Bool.true_eq_false, ↓reduceIte]; exact ⟨hmod2, hltL⟩
              rw [hset, Finset.card_pair (fun h => by cases h)]
        ·
          have hsent1 : (Arrows.filter (fun a => a.1 = i)).card = 1 := by
            rw [hsent_eq]
            have hset : ({(i, false), (i, true)} : Finset (Fin m × Bool)).filter (fun a => isActive a) = {(i, true)} := by
              ext ⟨j, b⟩
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              cases b
              · simp only [and_true, Bool.false_eq_true, and_false, or_false, iff_false, not_and]
                rintro rfl hact; dsimp only [isActive] at hact; simp only [↓reduceIte] at hact
                rcases hact with ⟨h1, _⟩ | ⟨_, hlt0, _⟩
                · change p.length % 3 = 1 at h1; omega
                · change intDeg G p.toFinset (p[0]'hp0) < 3 at hlt0; omega
              · simp only [Bool.true_eq_false, and_false, false_or, and_true]
                constructor
                · intro h; exact h.1
                · rintro rfl; refine ⟨rfl, ?_⟩
                  dsimp only [isActive]; simp only [Bool.true_eq_false, ↓reduceIte]; exact ⟨hmod2, hltL⟩
            rw [hset, Finset.card_singleton]
          have hact_last : (i, true) ∈ Arrows := by
            simp only [Arrows, Finset.mem_filter, Finset.mem_univ, true_and, isActive, Bool.true_eq_false, ↓reduceIte]
            exact ⟨hmod2, hltL⟩
          by_cases hL2 : p.length = 2
          · exact False.elim (no_mo1_len2 G hp_ham hmo hL2)
          · by_cases hL5 : p.length = 5
            · exact False.elim (no_mo1_len5 G hreg hconn hdf (fun h => by rw [h, Finset.card_univ] at hprop; omega) hp_ham hmo hL5)
            · by_cases hL8 : p.length = 8
              · exact False.elim (no_mo1_len8 G hreg hconn hdf (fun h => by rw [h, Finset.card_univ] at hprop; omega) hp_ham hmo hL8)
              · by_cases hL11 : p.length = 11
                · by_cases hin0 : (inArrows i).card = 0
                  ·
                    have hin_emp : inArrows i = ∅ := Finset.card_eq_zero.mp hin0
                    have htip3 : ∀ q, IsHamPathOn G p.toFinset q → ∀ (hq0 : 0 < q.length),
                        q[q.length - 1]'(by omega) = p[10]'(by omega) → intDeg G p.toFinset (q[0]'hq0) = 3 := by
                      intro q hq hq0 hql
                      rcases hmo q hq with h0 | hl
                      · exact h0
                      · have h10 : intDeg G p.toFinset (p[10]'(by omega)) < 3 := by
                          have : 10 = p.length - 1 := by omega
                          simpa [this] using hltL
                        rw [hql] at hl; omega
                    have h10_le : intDeg G p.toFinset (p[10]'(by omega)) ≤ 2 := by
                      have heq : 10 = p.length - 1 := by omega
                      have h10 : intDeg G p.toFinset (p[10]'(by omega)) < 3 := by simpa [heq] using hltL
                      omega
                    obtain ⟨D, hDsub, hDcard, hDdom⟩ :=
                      lemma5_tip hreg hconn hdf (m := 3) (by decide) hp_ham (by omega) hprop h10_le htip3
                    refine ⟨.c2_11lo, D, hDsub, ?_, fun a ha => by rw [hin_emp] at ha; simp at ha,
                      ⟨hmod2, by omega, by omega, hsent1⟩⟩
                    intro v hv
                    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                    by_cases ht10 : t = 10
                    · right; refine ⟨(i, true), hact_last, rfl, ?_⟩
                      dsimp only [arrowSrc]; simp only [Bool.true_eq_false, ↓reduceIte]; change p[p.length - 1]'(by omega) = p[t]'ht; congr 1; omega
                    · left; apply hDdom
                      rw [List.mem_toFinset]
                      have : p[t]'ht = (p.take 10)[t]'(by simp [List.length_take, hL11]; omega) := by
                        simp [List.getElem_take]
                      rw [this]; exact List.getElem_mem _
                  · by_cases hin1 : (inArrows i).card = 1
                    ·
                      obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hin1
                      have ha0_in : a0 ∈ inArrows i := by rw [ha0_eq]; exact Finset.mem_singleton_self _
                      have hprops0 := (hinArrow_props i a0 ha0_in).2.2 hmod2
                      obtain ⟨y, hyL, hpy, hymod, hy0, hy10⟩ := hprops0.2 p hp_ham
                      have hy_cases : y = 2 ∨ y = 5 ∨ y = 8 := by omega
                      have h10_le : intDeg G p.toFinset (p[10]'(by omega)) ≤ 2 := by
                        have heq : 10 = p.length - 1 := by omega
                        have h10 : intDeg G p.toFinset (p[10]'(by omega)) < 3 := by simpa [heq] using hltL
                        omega
                      obtain ⟨D, hDsub, hDcard, hy_mem, hDdom⟩ :=
                        lemma4_len11 hreg hconn hdf hp_ham hL11 hprop hmo h10_le hy_cases
                          (by simpa [hpy] using hprops0.1) (fun q hq => by simpa [hpy] using hprops0.2 q hq)
                      refine ⟨.c2_11lo, D, hDsub, ?_, ?_, ⟨hmod2, by omega, by omega, hsent1⟩⟩
                      · intro v hv
                        obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                        by_cases ht10 : t = 10
                        · right; refine ⟨(i, true), hact_last, rfl, ?_⟩
                          dsimp only [arrowSrc]; simp only [Bool.true_eq_false, ↓reduceIte]; change p[p.length - 1]'(by omega) = p[t]'ht; congr 1; omega
                        · left; apply hDdom
                          rw [List.mem_toFinset]
                          have : p[t]'ht = (p.take 10)[t]'(by simp [List.length_take, hL11]; omega) := by
                            simp [List.getElem_take]
                          rw [this]; exact List.getElem_mem _
                      · intro a ha; rw [ha0_eq, Finset.mem_singleton] at ha; subst ha; exact hpy ▸ hy_mem
                    ·
                      set D := insert (p[0]'hp0) (pathPick p 2)
                      refine ⟨.c2_11hi, D, Finset.insert_subset (List.mem_toFinset.mpr (List.getElem_mem _)) (pathPick_subset p 2),
                        ?_, fun a ha => Finset.mem_insert_of_mem (h2_mem_pick2 a ha), ?_⟩
                      · intro v hv
                        obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                        by_cases ht0 : t = 0
                        · left; subst ht0; exact Or.inl (Finset.mem_insert_self _ _)
                        · by_cases ht10 : t = 10
                          · right; refine ⟨(i, true), hact_last, rfl, ?_⟩
                            dsimp only [arrowSrc]; simp only [Bool.true_eq_false, ↓reduceIte]; change p[p.length - 1]'(by omega) = p[t]'ht; congr 1; omega
                          · left
                            have hi := (dom_two_path_interior hp_ch hmod2).2 t ht (by omega) (by omega)
                            rcases hi with hm | ⟨u, hu, hadj⟩
                            · exact Or.inl (Finset.mem_insert_of_mem hm)
                            · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, hadj⟩
                      · refine ⟨hmod2, by omega, ?_, hsent1, by omega⟩
                        have h1 : D.card ≤ (pathPick p 2).card + 1 := Finset.card_insert_le (p[0]'hp0) (pathPick p 2)
                        have h2 := pathPick_card_le p 2 (by omega); omega
                ·
                  set D := insert (p[0]'hp0) (pathPick p 2)
                  refine ⟨.c2_ge14, D, Finset.insert_subset (List.mem_toFinset.mpr (List.getElem_mem _)) (pathPick_subset p 2),
                    ?_, fun a ha => Finset.mem_insert_of_mem (h2_mem_pick2 a ha), ?_⟩
                  · intro v hv
                    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                    by_cases ht0 : t = 0
                    · left; subst ht0; exact Or.inl (Finset.mem_insert_self _ _)
                    · by_cases htL : t = p.length - 1
                      · right; refine ⟨(i, true), hact_last, rfl, ?_⟩
                        dsimp only [arrowSrc]; simp only [Bool.true_eq_false, ↓reduceIte]; change p[p.length - 1]'(by omega) = p[t]'ht; congr 1; omega
                      · left
                        have hi := (dom_two_path_interior hp_ch hmod2).2 t ht (by omega) (by omega)
                        rcases hi with hm | ⟨u, hu, hadj⟩
                        · exact Or.inl (Finset.mem_insert_of_mem hm)
                        · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, hadj⟩
                  · refine ⟨hmod2, by omega, ?_, hsent1⟩
                    have h1 : D.card ≤ (pathPick p 2).card + 1 := Finset.card_insert_le (p[0]'hp0) (pathPick p 2)
                    have h2 := pathPick_card_le p 2 (by omega); omega
        ·
          have hsent0 : (Arrows.filter (fun a => a.1 = i)).card = 0 := by
            rw [hsent_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha hact
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · dsimp only [isActive] at hact; simp only [↓reduceIte] at hact
              rcases hact with ⟨h1, _⟩ | ⟨_, hlt0, _⟩
              · change p.length % 3 = 1 at h1; omega
              · have h3 := hno p hp_ham; change intDeg G p.toFinset (p[0]'hp0) < 3 at hlt0; omega
            · dsimp only [isActive] at hact; simp only [Bool.true_eq_false, ↓reduceIte] at hact
              have h3 := hno.right_eq_three hp_ham
              have hlt : intDeg G p.toFinset (p[p.length - 1]'(by omega)) < 3 := hact.2; omega
          by_cases hle10 : p.length ≤ 10
          · exact False.elim (no_noOutEnd_small G hreg hconn (fun h => by rw [h, Finset.card_univ] at hprop; omega) hp_ham hno (by omega))
          · by_cases h11 : p.length = 11
            · exact False.elim (no_noOutEnd_11 hreg hconn hdf hp_ham h11 hprop hno)
            · by_cases h14 : p.length = 14
              · exact False.elim (no_noOutEnd_14 hreg hconn hdf hp_ham h14 hprop hno)
              ·
                have hL17 : 17 ≤ p.length := by omega
                by_cases hin_emp : inArrows i = ∅
                ·
                  refine ⟨.c2_0ok, pathPick p 1, pathPick_subset p 1, ?_,
                    fun a ha => by rw [hin_emp] at ha; simp at ha, ⟨hmod2, hL17, ?_, hsent0⟩⟩
                  · intro v hv; left
                    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                    have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
                    rcases hc with ht0 | ht1 | ht2
                    · exact Or.inr ⟨p[t + 1]'(by omega), getElem_mem_pathPick (by omega) (by omega), isChain_adj_succ hp_ch (by omega)⟩
                    · exact Or.inl (getElem_mem_pathPick ht ht1)
                    · refine Or.inr ⟨p[t - 1]'(by omega), getElem_mem_pathPick (by omega) (by omega), ?_⟩
                      have h := isChain_adj_succ hp_ch (by omega : t - 1 + 1 < p.length)
                      have heq : t - 1 + 1 = t := by omega
                      simpa [heq] using h.symm
                  · have hc := pathPick_card_le p 1 (by omega); omega
                ·
                  have hin_ne : (inArrows i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hin_emp
                  let recvIdxs : Finset ℕ := (inArrows i).image (fun a => p.idxOf (arrowVert a))
                  have hrecv_ne : recvIdxs.Nonempty := hin_ne.image _
                  have hrecv_spec : ∀ t ∈ recvIdxs, ∃ a ∈ inArrows i, ∃ ht : t < p.length,
                      p[t]'ht = arrowVert a ∧ t % 3 = 2 ∧
                      intDeg G p.toFinset (p[t]'ht) = 2 ∧
                      ∀ q, IsHamPathOn G p.toFinset q →
                        ∃ s, ∃ hs : s < q.length, q[s]'hs = p[t]'ht ∧ s % 3 = 2 ∧ s ≠ 0 ∧ s ≠ q.length - 1 := by
                    intro t ht
                    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
                    have hprops := (hinArrow_props i a ha).2.2 hmod2
                    obtain ⟨s, hs, hps, hsmod, _, _⟩ := hprops.2 p hp_ham
                    have hmem_p : arrowVert a ∈ p := hps ▸ List.getElem_mem hs
                    have hlt : p.idxOf (arrowVert a) < p.length := List.idxOf_lt_length_of_mem hmem_p
                    have hget : p[p.idxOf (arrowVert a)]'hlt = arrowVert a := List.getElem_idxOf hlt
                    have hseq : s = p.idxOf (arrowVert a) :=
                      (List.Nodup.getElem_inj_iff hp_nd).mp (hps.trans hget.symm)
                    refine ⟨a, ha, hlt, hget, by omega, by rw [hget]; exact hprops.1,
                      fun q hq => by rw [hget]; exact hprops.2 q hq⟩
                  let a1 := recvIdxs.min' hrecv_ne
                  let a2 := recvIdxs.max' hrecv_ne
                  have ha1_in : a1 ∈ recvIdxs := Finset.min'_mem _ _
                  have ha2_in : a2 ∈ recvIdxs := Finset.max'_mem _ _
                  obtain ⟨_, _, ha1_lt, _, ha1_mod, ha1_deg, ha1_b3⟩ := hrecv_spec a1 ha1_in
                  obtain ⟨_, _, ha2_lt, _, ha2_mod, ha2_deg, ha2_b3⟩ := hrecv_spec a2 ha2_in
                  by_cases hleft_ok : a1 ≤ 14
                  ·
                    have hm1 : a1 / 3 ≤ 4 := by omega
                    have ha1_eq : 3 * (a1 / 3) + 2 = a1 := by omega
                    obtain ⟨D, hDsub, hDcard, hDdom, hDmem⟩ :=
                      tip_save_left hreg hconn hdf hp_ne hp_ch hp_nd hmod2 hprop hno hm1
                        (by omega) (by simpa [ha1_eq] using ha1_deg)
                        (fun q hq => by simpa [ha1_eq] using ha1_b3 q hq)
                    refine ⟨.c2_0ok, D, hDsub, fun v hv => Or.inl (hDdom v (List.mem_toFinset.mpr hv)), ?_,
                      ⟨hmod2, hL17, by omega, hsent0⟩⟩
                    intro a ha
                    have ht_in : p.idxOf (arrowVert a) ∈ recvIdxs := Finset.mem_image_of_mem _ ha
                    obtain ⟨_, _, ht_lt, _, ht_mod, _, _⟩ := hrecv_spec _ ht_in
                    have hget_a : p[p.idxOf (arrowVert a)]'ht_lt = arrowVert a := List.getElem_idxOf ht_lt
                    have hge : a1 ≤ p.idxOf (arrowVert a) := Finset.min'_le _ _ ht_in
                    rw [← hget_a]; exact hDmem _ ht_lt (by omega) ht_mod
                  · by_cases hright_ok : p.length - 1 - a2 ≤ 14
                    ·
                      have hm2 : (p.length - 1 - a2) / 3 ≤ 4 := by omega
                      have ha2_eq : p.length - 1 - (3 * ((p.length - 1 - a2) / 3) + 2) = a2 := by omega
                      obtain ⟨D, hDsub, hDcard, hDdom, hDmem⟩ :=
                        tip_save_right hreg hconn hdf hp_ne hp_ch hp_nd hmod2 hprop hno hm2
                          (by omega) (by simpa [ha2_eq] using ha2_deg)
                          (fun q hq => by simpa [ha2_eq] using ha2_b3 q hq)
                      refine ⟨.c2_0ok, D, hDsub, fun v hv => Or.inl (hDdom v (List.mem_toFinset.mpr hv)), ?_,
                        ⟨hmod2, hL17, by omega, hsent0⟩⟩
                      intro a ha
                      have ht_in : p.idxOf (arrowVert a) ∈ recvIdxs := Finset.mem_image_of_mem _ ha
                      obtain ⟨_, _, ht_lt, _, ht_mod, _, _⟩ := hrecv_spec _ ht_in
                      have hget_a : p[p.idxOf (arrowVert a)]'ht_lt = arrowVert a := List.getElem_idxOf ht_lt
                      have hle : p.idxOf (arrowVert a) ≤ a2 := Finset.le_max' _ _ ht_in
                      rw [← hget_a]; exact hDmem _ ht_lt (by omega) ht_mod
                    ·
                      have ha1_le_a2 : a1 ≤ a2 := Finset.min'_le _ _ ha2_in
                      have hL35 : 35 ≤ p.length := by omega
                      set D := insert (p[0]'hp0) (insert (p[p.length - 1]'(by omega)) (pathPick p 2))
                      refine ⟨.c2_0bad, D,
                        Finset.insert_subset (List.mem_toFinset.mpr (List.getElem_mem _))
                          (Finset.insert_subset (List.mem_toFinset.mpr (List.getElem_mem _)) (pathPick_subset p 2)),
                        ?_, fun a ha => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h2_mem_pick2 a ha)), ?_⟩
                      · intro v hv; left
                        obtain ⟨⟨t, ht⟩, rfl⟩ := mem_toFinset_iff_exists_getElem.mp (List.mem_toFinset.mpr hv); dsimp only at *
                        by_cases ht0 : t = 0
                        · subst ht0; exact Or.inl (Finset.mem_insert_self _ _)
                        · by_cases htL : t = p.length - 1
                          · subst htL; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                          · rcases (dom_two_path_interior hp_ch hmod2).2 t ht (by omega) (by omega) with hm | ⟨u, hu, hadj⟩
                            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
                            · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hadj⟩
                      · refine ⟨hmod2, hL35, ?_, hsent0, Finset.card_pos.mpr hin_ne, ?_⟩
                        · have h1 : D.card ≤ (insert (p[p.length - 1]'(by omega)) (pathPick p 2)).card + 1 := Finset.card_insert_le (p[0]'hp0) (insert (p[p.length - 1]'(by omega)) (pathPick p 2))
                          have h2 := Finset.card_insert_le (p[p.length - 1]'(by omega)) (pathPick p 2)
                          have h3 := pathPick_card_le p 2 (by omega); omega
                        · intro a ha t ht hpt
                          have ht_in : p.idxOf (arrowVert a) ∈ recvIdxs := Finset.mem_image_of_mem _ ha
                          have hmem_p : arrowVert a ∈ p := hpt ▸ List.getElem_mem ht
                          have hget : p[p.idxOf (arrowVert a)]'(List.idxOf_lt_length_of_mem hmem_p) = arrowVert a :=
                            List.getElem_idxOf _
                          have hteq : t = p.idxOf (arrowVert a) :=
                            (List.Nodup.getElem_inj_iff hp_nd).mp (hpt.trans hget.symm)
                          have hge1 : a1 ≤ p.idxOf (arrowVert a) := Finset.min'_le _ _ ht_in
                          have hle2 : p.idxOf (arrowVert a) ≤ a2 := Finset.le_max' _ _ ht_in
                          omega
    let cat : Fin m → PathCat := fun i => (hex_per_path i).choose
    let Dof : Fin m → Finset V := fun i => (hex_per_path i).choose_spec.choose
    have hD_spec : ∀ i : Fin m, Dof i ⊆ (S[i.1]'i.2).toFinset ∧
        (∀ v ∈ S[i.1]'i.2, (v ∈ Dof i ∨ ∃ u ∈ Dof i, G.Adj v u) ∨
          (∃ a ∈ Arrows, a.1 = i ∧ arrowSrc a = v)) ∧
        (∀ a ∈ inArrows i, arrowVert a ∈ Dof i) ∧
        (match cat i with
         | .c0 => (S[i.1]'i.2).length % 3 = 0 ∧ 3 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card ≤ (S[i.1]'i.2).length ∧ (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c1o => (S[i.1]'i.2).length % 3 = 1 ∧ 1 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card + 1 ≤ (S[i.1]'i.2).length ∧ (Arrows.filter (fun a => a.1 = i)).card = 1
         | .c1is => (S[i.1]'i.2).length % 3 = 1 ∧ 13 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card + 1 ≤ (S[i.1]'i.2).length ∧ (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c1iu => (S[i.1]'i.2).length % 3 = 1 ∧ 22 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card ≤ (S[i.1]'i.2).length + 2 ∧ (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c2o2 => (S[i.1]'i.2).length % 3 = 2 ∧ 2 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card + 2 ≤ (S[i.1]'i.2).length ∧ (Arrows.filter (fun a => a.1 = i)).card = 2
         | .c2_11lo => (S[i.1]'i.2).length % 3 = 2 ∧ 11 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card + 2 ≤ (S[i.1]'i.2).length ∧ (Arrows.filter (fun a => a.1 = i)).card = 1
         | .c2_11hi => (S[i.1]'i.2).length % 3 = 2 ∧ 11 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card ≤ (S[i.1]'i.2).length + 1 ∧ (Arrows.filter (fun a => a.1 = i)).card = 1 ∧ 2 ≤ (inArrows i).card
         | .c2_ge14 => (S[i.1]'i.2).length % 3 = 2 ∧ 14 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card ≤ (S[i.1]'i.2).length + 1 ∧ (Arrows.filter (fun a => a.1 = i)).card = 1
         | .c2_0ok => (S[i.1]'i.2).length % 3 = 2 ∧ 17 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card ≤ (S[i.1]'i.2).length + 1 ∧ (Arrows.filter (fun a => a.1 = i)).card = 0
         | .c2_0bad => (S[i.1]'i.2).length % 3 = 2 ∧ 35 ≤ (S[i.1]'i.2).length ∧ 3 * (Dof i).card ≤ (S[i.1]'i.2).length + 4 ∧ (Arrows.filter (fun a => a.1 = i)).card = 0 ∧ 1 ≤ (inArrows i).card ∧
             (∀ a ∈ inArrows i, ∀ t (ht : t < (S[i.1]'i.2).length), (S[i.1]'i.2)[t]'ht = arrowVert a → 15 ≤ t ∧ t + 15 ≤ (S[i.1]'i.2).length - 1)) :=
      fun i => (hex_per_path i).choose_spec.choose_spec
    let D : Finset V := Finset.univ.biUnion Dof
    refine ⟨D, ?_, ?_⟩
    ·
      intro v
      obtain ⟨i, hvi⟩ := hcov_idx v
      rcases (hD_spec i).2.1 v hvi with (hmem | ⟨u, hu, hadj⟩) | ⟨a, haA, _, hsrc⟩
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem⟩)
      · exact Or.inr ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩, hadj⟩
      · let j := arrowTgt a
        have ha_in : a ∈ inArrows j := Finset.mem_filter.mpr ⟨haA, rfl⟩
        have hw_D : arrowVert a ∈ D :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (hD_spec j).2.2.1 a ha_in⟩
        exact Or.inr ⟨arrowVert a, hw_D, hsrc ▸ (harrow_spec a haA).2.2.1⟩
    ·
      let cnt : PathCat → ℕ := fun c => (Finset.univ.filter (fun i : Fin m => cat i = c)).card
      have hcnt_sum : ∀ f : PathCat → ℕ,
          (∑ i : Fin m, f (cat i)) =
            f .c0 * cnt .c0 + f .c1o * cnt .c1o + f .c1is * cnt .c1is + f .c1iu * cnt .c1iu +
            f .c2o2 * cnt .c2o2 + f .c2_11lo * cnt .c2_11lo + f .c2_11hi * cnt .c2_11hi +
            f .c2_ge14 * cnt .c2_ge14 + f .c2_0ok * cnt .c2_0ok + f .c2_0bad * cnt .c2_0bad := by
        intro f
        have hstep : ∀ c : PathCat, (∑ i ∈ Finset.univ.filter (fun i : Fin m => cat i = c), f (cat i)) = f c * cnt c := by
          intro c
          have : ∑ i ∈ Finset.univ.filter (fun i : Fin m => cat i = c), f (cat i) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin m => cat i = c), f c :=
            Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
          rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
        have hpt : ∀ i : Fin m, f (cat i) =
            (if cat i = .c0 then f .c0 else 0) + (if cat i = .c1o then f .c1o else 0) +
            (if cat i = .c1is then f .c1is else 0) + (if cat i = .c1iu then f .c1iu else 0) +
            (if cat i = .c2o2 then f .c2o2 else 0) + (if cat i = .c2_11lo then f .c2_11lo else 0) +
            (if cat i = .c2_11hi then f .c2_11hi else 0) + (if cat i = .c2_ge14 then f .c2_ge14 else 0) +
            (if cat i = .c2_0ok then f .c2_0ok else 0) + (if cat i = .c2_0bad then f .c2_0bad else 0) := by
          intro i; cases cat i <;> simp
        rw [Finset.sum_congr rfl (fun i _ => hpt i)]
        repeat rw [Finset.sum_add_distrib]
        have hif : ∀ c : PathCat, (∑ i : Fin m, if cat i = c then f c else 0) = f c * cnt c := by
          intro c; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        simp only [hif]
      have hlen : 3*(cnt .c0) + cnt .c1o + 13*(cnt .c1is) + 22*(cnt .c1iu) + 2*(cnt .c2o2) +
          11*(cnt .c2_11lo) + 11*(cnt .c2_11hi) + 14*(cnt .c2_ge14) + 17*(cnt .c2_0ok) + 35*(cnt .c2_0bad) ≤ n := by
        let fl : PathCat → ℕ
          | .c0 => 3 | .c1o => 1 | .c1is => 13 | .c1iu => 22 | .c2o2 => 2
          | .c2_11lo => 11 | .c2_11hi => 11 | .c2_ge14 => 14 | .c2_0ok => 17 | .c2_0bad => 35
        have h1 : (∑ i : Fin m, fl (cat i)) ≤ ∑ i : Fin m, (S[i.1]'i.2).length := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hs := (hD_spec i).2.2.2; cases hc : cat i <;> rw [hc] at hs <;> dsimp only [fl] <;> omega
        rw [hcnt_sum fl, hsum_len] at h1; simpa [fl] using h1
      have hmod : (cnt .c1o + cnt .c1is + cnt .c1iu +
          2*(cnt .c2o2 + cnt .c2_11lo + cnt .c2_11hi + cnt .c2_ge14 + cnt .c2_0ok + cnt .c2_0bad)) % 3 = n % 3 := by
        let fm : PathCat → ℕ
          | .c0 => 0 | .c1o => 1 | .c1is => 1 | .c1iu => 1
          | .c2o2 => 2 | .c2_11lo => 2 | .c2_11hi => 2 | .c2_ge14 => 2 | .c2_0ok => 2 | .c2_0bad => 2
        have hcong : ∀ s : Finset (Fin m), (∑ i ∈ s, fm (cat i)) % 3 = (∑ i ∈ s, (S[i.1]'i.2).length) % 3 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s his ih =>
            rw [Finset.sum_insert his, Finset.sum_insert his, Nat.add_mod, Nat.add_mod, ih]
            have hmi : fm (cat i) % 3 = (S[i.1]'i.2).length % 3 := by
              have hs := (hD_spec i).2.2.2; cases hc : cat i <;> rw [hc] at hs <;> dsimp only [fm] <;> omega
            rw [hmi]; simp [Nat.add_mod]
        have h1 := hcong Finset.univ
        rw [hcnt_sum fm, hsum_len] at h1
        dsimp only [fm] at h1
        omega
      have hwaste : 3*((n + 2)/3 + 1) ≤ n + 2*(cnt .c1o + cnt .c1is + cnt .c1iu) +
          (cnt .c2o2 + cnt .c2_11lo + cnt .c2_11hi + cnt .c2_ge14 + cnt .c2_0ok + cnt .c2_0bad) := by
        let fw : PathCat → ℕ
          | .c0 => 0 | .c1o => 2 | .c1is => 2 | .c1iu => 2
          | .c2o2 => 1 | .c2_11lo => 1 | .c2_11hi => 1 | .c2_ge14 => 1 | .c2_0ok => 1 | .c2_0bad => 1
        have heq : (∑ i : Fin m, pathWaste (S[i.1]'i.2).length) = ∑ i : Fin m, fw (cat i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hs := (hD_spec i).2.2.2
          cases hc : cat i <;> rw [hc] at hs <;> dsimp only [fw, pathWaste] <;> split_ifs <;> omega
        rw [heq, hcnt_sum fw] at hwaste_lb
        dsimp only [fw] at hwaste_lb; omega
      have harrow : 2*(cnt .c2_11hi) + cnt .c2_0bad ≤
          cnt .c1o + 2*(cnt .c2o2) + cnt .c2_11lo + cnt .c2_11hi + cnt .c2_ge14 := by
        have hin_eq : (∑ j : Fin m, (inArrows j).card) = Arrows.card := by
          simpa [inArrows] using Finset.sum_card_fiberwise_eq_card_filter (s := Arrows) (t := Finset.univ) (g := arrowTgt)
        have hout_eq : (∑ i : Fin m, (Arrows.filter (fun a => a.1 = i)).card) = Arrows.card := by
          simpa using Finset.sum_card_fiberwise_eq_card_filter (s := Arrows) (t := Finset.univ) (g := Prod.fst)
        let fr : PathCat → ℕ | .c2_11hi => 2 | .c2_0bad => 1 | _ => 0
        let fs : PathCat → ℕ | .c1o => 1 | .c2o2 => 2 | .c2_11lo => 1 | .c2_11hi => 1 | .c2_ge14 => 1 | _ => 0
        have hr_le : (∑ j : Fin m, fr (cat j)) ≤ ∑ j : Fin m, (inArrows j).card := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hs := (hD_spec j).2.2.2; cases hc : cat j <;> rw [hc] at hs <;> dsimp only [fr] <;> omega
        have hs_eq : (∑ i : Fin m, (Arrows.filter (fun a => a.1 = i)).card) = ∑ i : Fin m, fs (cat i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hs := (hD_spec i).2.2.2; cases hc : cat i <;> rw [hc] at hs <;> dsimp only [fs] <;> omega
        rw [hcnt_sum fr] at hr_le; rw [hcnt_sum fs] at hs_eq
        dsimp only [fr, fs] at hr_le hs_eq; omega
      have hsender2 : cnt .c2o2 + cnt .c2_11lo + cnt .c2_11hi + cnt .c2_ge14 ≥ 1 →
          cnt .c0 + cnt .c2o2 + cnt .c2_11lo + cnt .c2_11hi + cnt .c2_ge14 + cnt .c2_0ok + cnt .c2_0bad ≥ 2 := by
        intro hpos
        have hex_i : ∃ i : Fin m, cat i = .c2o2 ∨ cat i = .c2_11lo ∨ cat i = .c2_11hi ∨ cat i = .c2_ge14 := by
          have h4 : 0 < cnt .c2o2 ∨ 0 < cnt .c2_11lo ∨ 0 < cnt .c2_11hi ∨ 0 < cnt .c2_ge14 := by omega
          rcases h4 with h | h | h | h
          · obtain ⟨i, hi⟩ := Finset.card_pos.mp h; exact ⟨i, Or.inl (Finset.mem_filter.mp hi).2⟩
          · obtain ⟨i, hi⟩ := Finset.card_pos.mp h; exact ⟨i, Or.inr (Or.inl (Finset.mem_filter.mp hi).2)⟩
          · obtain ⟨i, hi⟩ := Finset.card_pos.mp h; exact ⟨i, Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp hi).2))⟩
          · obtain ⟨i, hi⟩ := Finset.card_pos.mp h; exact ⟨i, Or.inr (Or.inr (Or.inr (Finset.mem_filter.mp hi).2))⟩
        obtain ⟨i, hi_cat⟩ := hex_i
        have hsent_pos : 0 < (Arrows.filter (fun a => a.1 = i)).card := by
          have hs := (hD_spec i).2.2.2
          rcases hi_cat with h | h | h | h <;> rw [h] at hs <;> omega
        obtain ⟨a, ha_f⟩ := Finset.card_pos.mp hsent_pos
        have haA : a ∈ Arrows := (Finset.mem_filter.mp ha_f).1
        have ha1 : a.1 = i := (Finset.mem_filter.mp ha_f).2
        let j := arrowTgt a
        have hji : j ≠ i := ha1 ▸ (harrow_spec a haA).1
        have hj_mod : (S[j.1]'j.2).length % 3 ≠ 1 := (hinArrow_props j a (Finset.mem_filter.mpr ⟨haA, rfl⟩)).1
        let f02 : PathCat → ℕ | .c1o => 0 | .c1is => 0 | .c1iu => 0 | _ => 1
        have hi02 : f02 (cat i) = 1 := by rcases hi_cat with h | h | h | h <;> simp [f02, h]
        have hj02 : f02 (cat j) = 1 := by
          have hs := (hD_spec j).2.2.2; cases hc : cat j <;> rw [hc] at hs <;> simp [f02] <;> omega
        have hle : f02 (cat i) + f02 (cat j) ≤ ∑ k : Fin m, f02 (cat k) := by
          have h := Finset.sum_le_sum_of_subset (f := fun k : Fin m => f02 (cat k))
            (Finset.subset_univ ({i, j} : Finset (Fin m)))
          rwa [Finset.sum_pair hji.symm] at h
        rw [hi02, hj02, hcnt_sum f02] at hle; dsimp only [f02] at hle; omega
      have hnot35_1 : ¬ (n = 36 ∧ cnt .c2_0bad = 1 ∧ cnt .c1o = 1) := by
        rintro ⟨hn36, hbad1, h1o1⟩
        obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hbad1
        have hj_mem : j ∈ Finset.univ.filter (fun x : Fin m => cat x = .c2_0bad) :=
          hj_eq.symm ▸ Finset.mem_singleton_self j
        have hj_cat : cat j = .c2_0bad := (Finset.mem_filter.mp hj_mem).2
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1o1
        have hi_mem : i ∈ Finset.univ.filter (fun x : Fin m => cat x = .c1o) :=
          hi_eq.symm ▸ Finset.mem_singleton_self i
        have hi_cat : cat i = .c1o := (Finset.mem_filter.mp hi_mem).2
        have hij : i ≠ j := fun h => by rw [h, hj_cat] at hi_cat; cases hi_cat
        have hsj := (hD_spec j).2.2.2; rw [hj_cat] at hsj
        have hsi := (hD_spec i).2.2.2; rw [hi_cat] at hsi
        have hm2 : m = 2 := by
          by_contra hne2
          have hm3 : 3 ≤ m := by omega
          have hex_k : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := by
              intro k _; simp only [Finset.mem_insert, Finset.mem_singleton]; by_cases hki : k = i
              · exact Or.inl hki
              · exact Or.inr (hall k hki)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij] at hc; omega
          obtain ⟨k, hki, hkj⟩ := hex_k
          have hk_pos : 0 < (S[k.1]'k.2).length := List.length_pos_of_ne_nil (hopt.1.nonempty _ (List.getElem_mem k.2))
          have hsub : ({k, i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have h := Finset.sum_le_sum_of_subset (f := fun x : Fin m => (S[x.1]'x.2).length) hsub
          rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_pair hij, hsum_len] at h
          omega
        have hsum_ij : (S[i.1]'i.2).length + (S[j.1]'j.2).length = 36 := by
          have hsub : ({i, j} : Finset (Fin m)) = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]; omega
          have h := hsum_len; rw [← hsub, Finset.sum_pair hij] at h; omega
        have hLi1 : (S[i.1]'i.2).length = 1 := by omega
        have hLj35 : (S[j.1]'j.2).length = 35 := by omega
        obtain ⟨a, ha_in⟩ := Finset.card_pos.mp hsj.2.2.2.2.1
        have haA : a ∈ Arrows := (Finset.mem_filter.mp ha_in).1
        have hatgt : arrowTgt a = j := (Finset.mem_filter.mp ha_in).2
        have ha_ne_j : a.1 ≠ j := fun heq => (harrow_spec a haA).1 (by rw [hatgt, heq])
        have ha_eq_i : a.1 = i := by
          have hsub : ({i, j} : Finset (Fin m)) = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]; omega
          have hm : a.1 ∈ ({i, j} : Finset (Fin m)) := hsub ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact h
          · exact absurd h ha_ne_j
        have hsp := (harrow_spec a haA).2.2.2
        rw [ha_eq_i, hatgt] at hsp
        obtain ⟨t, ht, hpt, hgood⟩ := hsp ⟨hLi1, hLj35, hm2⟩
        have hbad_t := hsj.2.2.2.2.2 a ha_in t ht hpt
        omega
      have harith := global_arith n (cnt .c0) (cnt .c1o) (cnt .c1is) (cnt .c1iu)
        (cnt .c2o2) (cnt .c2_11lo) (cnt .c2_11hi) (cnt .c2_ge14) (cnt .c2_0ok) (cnt .c2_0bad)
        hn10 hn40 heven hlen hmod hwaste harrow hsender2 hnot35_1
      have hcard_le : D.card ≤ ∑ i : Fin m, (Dof i).card := Finset.card_biUnion_le
      let fpos : PathCat → ℕ
        | .c1iu => 2 | .c2_11hi => 1 | .c2_ge14 => 1 | .c2_0ok => 1 | .c2_0bad => 4 | _ => 0
      let fneg : PathCat → ℕ
        | .c1o => 1 | .c1is => 1 | .c2o2 => 2 | .c2_11lo => 2 | _ => 0
      have h3sum : (∑ i : Fin m, 3 * (Dof i).card) + (∑ i : Fin m, fneg (cat i)) ≤
          (∑ i : Fin m, (S[i.1]'i.2).length) + (∑ i : Fin m, fpos (cat i)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hs := (hD_spec i).2.2.2
        cases hc : cat i <;> rw [hc] at hs <;> dsimp only [fpos, fneg] <;> omega
      rw [← Finset.mul_sum, hsum_len, hcnt_sum fneg, hcnt_sum fpos] at h3sum
      dsimp only [fpos, fneg] at h3sum
      omega
end GraphAssembly
end H1Main


end H1Proof

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1.H1 := by
  intro V _ _ G _ hreg hconn _ hnovdp hn40
  exact H1Main.h1_main G hreg hconn hnovdp hn40
