import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R2
import Mathlib

/-!
For the four-edge local transversal condition, the sharp bound at positive uniformity `k`
is `k + (k + 1) / 2`, as in Erdős, Fon-Der-Flaass, Kostochka and Tuza (1992).
-/

namespace OMA.Erdos644Four

open Finset

/-- Three edges disjoint from a fixed edge have a common point. -/
private lemma common_of_disjoint {V : Type} {F : Set (Finset V)}
    (hl : ∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 4 →
      (E : Set (Finset V)).HasFiniteTransversal 2)
    {a b c d : Finset V} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (hab : Disjoint a b) (hac : Disjoint a c) (had : Disjoint a d) :
    ∃ y ∈ b, y ∈ c ∧ y ∈ d := by
  classical
  obtain ⟨S, hS, hhit⟩ := hl {a, b, c, d} (by
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff] using And.intro ha (And.intro hb (And.intro hc hd))) card_le_four
  obtain ⟨x, hxS, hxa⟩ := hhit a (by simp)
  obtain ⟨y, hyS, hyb⟩ := hhit b (by simp)
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hab hxa (h.symm ▸ hyb)
  have hsub : {x, y} ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hxS, Finset.singleton_subset_iff.mpr hyS⟩
  have hSeq : ({x, y} : Finset V) = S :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [hxy] using hS)
  have hit {e : Finset V} (he : e ∈ ({a, b, c, d} : Finset (Finset V)))
      (hae : Disjoint a e) : y ∈ e := by
    obtain ⟨z, hzS, hze⟩ := hhit e he
    rw [← hSeq, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl
    · exact (Finset.disjoint_left.mp hae hxa hze).elim
    · exact hze
  exact ⟨y, hyb, hit (by simp) hac, hit (by simp) had⟩

/-- Three-way intersections give a transversal of at most half an edge, rounded up. -/
private lemma three_wise_cover {V : Type} {k : ℕ} (F : Set (Finset V))
    (hu : ∀ a ∈ F, a.card = k)
    (htriple : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∃ x ∈ a, x ∈ b ∧ x ∈ c) :
    F.HasFiniteTransversal ((k + 1) / 2) := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨a, ha⟩ := hF
    by_cases h : ∃ b ∈ F, (a ∩ b).card ≤ (k + 1) / 2
    · obtain ⟨b, hb, hab⟩ := h
      refine ⟨a ∩ b, hab, fun c hc => ?_⟩
      obtain ⟨x, hxa, hxb, hxc⟩ := htriple a ha b hb c hc
      exact ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩, hxc⟩
    · have hsize : (k + 1) / 2 ≤ a.card := by rw [hu a ha]; omega
      obtain ⟨T, hTa, hT⟩ := Finset.exists_subset_card_eq hsize
      refine ⟨T, hT.le, fun b hb => Finset.not_disjoint_iff.mp ?_⟩
      intro hd
      have hb' : (k + 1) / 2 < (a ∩ b).card := lt_of_not_ge (fun hab => h ⟨b, hb, hab⟩)
      have hd' : Disjoint T (a ∩ b) := hd.mono_right Finset.inter_subset_right
      have hcard : (T ∪ (a ∩ b)).card ≤ a.card :=
        Finset.card_le_card (Finset.union_subset hTa Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd', hT, hu a ha] at hcard
      omega
  · exact ⟨∅, by simp, fun a ha => (hF ⟨a, ha⟩).elim⟩

private lemma four_upper (k : ℕ) :
    Hypergraph.subfamilyTransversalBound k 4 2 ≤ ((k + (k + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine iInf_le_of_le (k + (k + 1) / 2) (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  by_cases hF : F.Nonempty
  · obtain ⟨a, ha⟩ := hF
    let G : Set (Finset V) := {e ∈ F | Disjoint a e}
    obtain ⟨T, hT, hhit⟩ := three_wise_cover G (fun e he => hu e he.1) (by
      intro b hb c hc d hd
      exact common_of_disjoint hl ha hb.1 hc.1 hd.1 hb.2 hc.2 hd.2)
    refine ⟨a ∪ T, (Finset.card_union_le a T).trans ?_, fun e he => ?_⟩
    · rw [hu a ha]
      exact Nat.add_le_add_left hT k
    · by_cases h : Disjoint a e
      · obtain ⟨x, hxT, hxe⟩ := hhit e ⟨he, h⟩
        exact ⟨x, Finset.mem_union_right a hxT, hxe⟩
      · obtain ⟨x, hxa, hxe⟩ := Finset.not_disjoint_iff.mp h
        exact ⟨x, Finset.mem_union_left T hxa, hxe⟩
  · exact ⟨∅, by simp, fun a ha => (hF ⟨a, ha⟩).elim⟩

/-- Four nonempty `k`-sets on `N` vertices have a two-point transversal if `2 * N < 5 * k`. -/
private lemma four_cover {k N : ℕ} (hk : 0 < k) (hN : 2 * N < 5 * k)
    (a b c d : Finset (Fin N)) (ha : a.card = k) (hb : b.card = k)
    (hc : c.card = k) (hd : d.card = k) :
    (({a, b, c, d} : Finset (Finset (Fin N))) : Set (Finset (Fin N))).HasFiniteTransversal 2 := by
  classical
  let E : Finset (Finset (Fin N)) := {a, b, c, d}
  change (E : Set (Finset (Fin N))).HasFiniteTransversal 2
  by_contra hn
  have hit {e f g i : Finset (Fin N)} (hsub : E ⊆ {e, f, g, i}) {x y : Fin N}
      (he : x ∈ e ∨ y ∈ e) (hf : x ∈ f ∨ y ∈ f) (hg : x ∈ g ∨ y ∈ g)
      (hi : x ∈ i ∨ y ∈ i) : False := by
    apply hn
    refine ⟨{x, y}, Finset.card_le_two, fun z hz => ?_⟩
    have hz' := hsub (show z ∈ E from hz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    have hxy : x ∈ z ∨ y ∈ z := by
      rcases hz' with rfl | rfl | rfl | rfl <;> assumption
    rcases hxy with hx | hy
    · exact ⟨x, by simp, hx⟩
    · exact ⟨y, by simp, hy⟩
  -- A partition into two intersecting pairs would give a transversal.
  have split (e f g i : Finset (Fin N)) (hsub : E ⊆ {e, f, g, i}) :
      Disjoint e f ∨ Disjoint g i := by
    by_cases hef : Disjoint e f
    · exact Or.inl hef
    · refine Or.inr ?_
      by_contra hgi
      obtain ⟨x, hxe, hxf⟩ := Finset.not_disjoint_iff.mp hef
      obtain ⟨y, hyg, hyi⟩ := Finset.not_disjoint_iff.mp hgi
      exact hit hsub (.inl hxe) (.inl hxf) (.inr hyg) (.inr hyi)
  have triangle {e f g : Finset (Fin N)} (he : e.card = k) (hf : f.card = k)
      (hg : g.card = k) (hef : Disjoint e f) (heg : Disjoint e g) (hfg : Disjoint f g) :
      False := by
    have hcard := Finset.card_le_univ ((e ∪ f) ∪ g)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨heg, hfg⟩),
      Finset.card_union_of_disjoint hef, he, hf, hg, Fintype.card_fin] at hcard
    omega
  -- If one edge is disjoint from the other three, those three must share a point.
  have star (e f g i : Finset (Fin N)) (he : e.card = k) (hf : f.card = k)
      (hg : g.card = k) (hi : i.card = k) (hei : Disjoint e i) (hfi : Disjoint f i)
      (hgi : Disjoint g i) (hsub : E ⊆ {e, f, g, i}) : False := by
    have hdis : Disjoint (e ∩ f) g := by
      by_contra h
      obtain ⟨x, hx, hxg⟩ := Finset.not_disjoint_iff.mp h
      obtain ⟨hxe, hxf⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hyi⟩ := Finset.card_pos.mp (by rwa [hi])
      exact hit hsub (.inl hxe) (.inl hxf) (.inl hxg) (.inr hyi)
    have hi₁ := Finset.disjoint_union_left.mpr ⟨hei, hfi⟩
    have hi₂ : Disjoint ((e ∩ f) ∪ g) i :=
      Finset.disjoint_union_left.mpr ⟨hei.mono_left Finset.inter_subset_left, hgi⟩
    have h₁ := Finset.card_le_univ ((e ∪ f) ∪ i)
    have h₂ := Finset.card_le_univ (((e ∩ f) ∪ g) ∪ i)
    have h₃ := Finset.card_union_add_card_inter e f
    rw [Finset.card_union_of_disjoint hi₁, hi, Fintype.card_fin] at h₁
    rw [Finset.card_union_of_disjoint hi₂, Finset.card_union_of_disjoint hdis,
      hg, hi, Fintype.card_fin] at h₂
    rw [he, hf] at h₃
    omega
  -- Choosing a disjoint pair in each partition produces a triangle or a star.
  have h₁ := split a b c d (by rfl)
  have h₂ := split a c b d (by simp [E, Finset.insert_subset_iff, Finset.singleton_subset_iff])
  have h₃ := split a d b c (by simp [E, Finset.insert_subset_iff, Finset.singleton_subset_iff])
  rcases h₁ with hab | hcd
  · rcases h₂ with hac | hbd
    · rcases h₃ with had | hbc
      · exact star b c d a hb hc hd ha hab.symm hac.symm had.symm
          (by simp [E, Finset.insert_subset_iff, Finset.singleton_subset_iff])
      · exact triangle ha hb hc hab hac hbc
    · rcases h₃ with had | hbc
      · exact triangle ha hb hd hab had hbd
      · exact star a c d b ha hc hd hb hab hbc.symm hbd.symm
          (by simp [E, Finset.insert_subset_iff, Finset.singleton_subset_iff])
  · rcases h₂ with hac | hbd
    · rcases h₃ with had | hbc
      · exact triangle ha hc hd hac had hcd
      · exact star a b d c ha hb hd hc hac hbc hcd.symm
          (by simp [E, Finset.insert_subset_iff, Finset.singleton_subset_iff])
    · rcases h₃ with had | hbc
      · exact star a b c d ha hb hc hd had hbd hcd (by rfl)
      · exact triangle hb hc hd hbc hbd hcd

/-- As in `Erdos644.erdos_644.parts.ii.R1.H1.R1.H1`, enumerate the subfamily by cardinality.
Repetition pads any nonempty subfamily to a four-tuple. -/
private lemma four_local {k N : ℕ} (hk : 0 < k) (hN : 2 * N < 5 * k)
    (E : Finset (Finset (Fin N))) (hu : ∀ a ∈ E, a.card = k) (hcard : E.card ≤ 4) :
    (E : Set (Finset (Fin N))).HasFiniteTransversal 2 := by
  classical
  interval_cases h : E.card
  · have hE := Finset.card_eq_zero.mp h
    subst E
    exact ⟨∅, by simp, by simp⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    have ha := hu a (by simp)
    simpa using four_cover hk hN a a a a ha ha ha ha
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    simpa using four_cover hk hN a b b b ha hb hb hb
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    have hc := hu c (by simp)
    simpa using four_cover hk hN a b c c ha hb hc hc
  · obtain ⟨a, b, c, d, _, _, _, _, _, _, rfl⟩ := Finset.card_eq_four.mp h
    exact four_cover hk hN a b c d (hu a (by simp)) (hu b (by simp))
      (hu c (by simp)) (hu d (by simp))

/-- As in `Erdos644.erdos_644.parts.ii.R1.H2`, a sufficiently small set misses an edge of
the complete uniform family because its complement contains a `k`-set. -/
private lemma four_lower {k : ℕ} (hk : 0 < k) :
    ((k + (k + 1) / 2 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 4 2 := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf₂ fun b hb => ?_
  let N := k + (k + (k + 1) / 2) - 1
  let F : Set (Finset (Fin N)) := {e | e.card = k}
  have hN : 2 * N < 5 * k := by dsimp [N]; omega
  obtain ⟨S, hS, hhit⟩ := hb _ F (fun _ he => he)
    (fun E he hc => four_local hk hN E (fun _ ht => he ht) hc)
  suffices hh : k + (k + 1) / 2 ≤ b by exact_mod_cast hh
  by_contra! hbt
  have hc : k ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    dsimp [N]
    omega
  obtain ⟨e, he, hek⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨v, hv, hve⟩ := hhit e (show e ∈ F from hek)
  exact (Finset.mem_compl.mp (he hve)) hv

private lemma four_exact {k : ℕ} (hk : 0 < k) :
    Hypergraph.subfamilyTransversalBound k 4 2 = ((k + (k + 1) / 2 : ℕ) : ℕ∞) :=
  le_antisymm (four_upper k) (four_lower hk)

end OMA.Erdos644Four

open OMA.Erdos644Four Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2.H1
  apply IsLittleO.isEquivalent
  refine IsBigO.trans_isLittleO (g := fun _ : ℕ => (1 : ℝ)) ?_ ?_
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Pi.sub_apply, four_exact hk, ENat.toNat_natCast, Real.norm_eq_abs, Nat.cast_add]
    have hlo : k ≤ 2 * ((k + 1) / 2) := by omega
    have hhi : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
    have hlo' : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hlo
    have hhi' : 2 * (((k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hhi
    simp only [norm_one, mul_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hlin : Tendsto (fun k : ℕ => (3 / 2 : ℝ) * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hlin))
