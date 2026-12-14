import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1

open Finset

namespace OMA.CHDegreeSixElementary

variable {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

private theorem neighborhood_count (S : Finset V) {x : V} (hx : x ∈ S)
    (hor : ∀ a b, G.Adj a b → ¬ G.Adj b a) :
    ((S.erase x \ (S.filter (G.Adj x) ∪ S.filter fun u => G.Adj u x))).card + ((S.filter (G.Adj x))).card + ((S.filter fun u => G.Adj u x)).card + 1 = S.card := by
  have hsub : (S.filter (G.Adj x)) ∪ (S.filter fun u => G.Adj u x) ⊆ S.erase x := by
    intro y hy
    have h : (y ∈ S ∧ G.Adj x y) ∨ (y ∈ S ∧ G.Adj y x) := by
      simpa [] using hy
    rcases h with ⟨hs, he⟩ | ⟨hs, he⟩
    all_goals
      refine mem_erase.mpr ⟨?_, hs⟩
      rintro rfl
      exact hor _ _ he he
  have hd : Disjoint ((S.filter (G.Adj x))) ((S.filter fun u => G.Adj u x)) := by
    refine disjoint_left.mpr fun y ha hb => ?_
    exact hor x y (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have he := card_sdiff_add_card_eq_card hsub
  have hx' := card_erase_add_one hx
  rw [card_union_of_disjoint hd] at he
  omega

private theorem out_split (S : Finset V) {x y : V} (hxy : G.Adj x y)
    (hor : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (hnt : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    (S.filter (G.Adj y)) ⊆ ((S.filter (G.Adj x)).filter (G.Adj y)) ∪ (S.erase x \ (S.filter (G.Adj x) ∪ S.filter fun u => G.Adj u x)) := by
  intro z hz
  obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
  by_cases hxz : G.Adj x z
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hzS, hxz⟩, hyz⟩)
  · have hzx := hnt x y z hxy hyz
    have hne : z ≠ x := fun he => hor x y hxy (he ▸ hyz)
    exact mem_union_right _ (by simp [hne, hzS, hxz, hzx])

private theorem out_le_split (S : Finset V) {x y : V} (hxy : G.Adj x y)
    (hor : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (hnt : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ((S.filter (G.Adj y))).card ≤ (((S.filter (G.Adj x)).filter (G.Adj y))).card + ((S.erase x \ (S.filter (G.Adj x) ∪ S.filter fun u => G.Adj u x))).card :=
  (card_le_card (out_split G S hxy hor hnt)).trans (card_union_le _ _)

omit [DecidableEq V] in
private theorem has_high_indegree {S : Finset V} (hne : S.Nonempty) {r : ℕ}
    (hdeg : ∀ x ∈ S, r ≤ ((S.filter (G.Adj x))).card) :
    ∃ x ∈ S, r ≤ ((S.filter fun u => G.Adj u x)).card := by
  by_contra! h
  exact (lt_irrefl _) (Finset.card_nsmul_lt_card_nsmul_of_le_of_lt G.Adj
    (s := S) (t := S) hne hdeg h)

private theorem small_set_outdegree {S : Finset V} (hne : S.Nonempty) (hs : S.card ≤ 6)
    (hor : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (hnt : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ∃ x ∈ S, ((S.filter (G.Adj x))).card ≤ 1 := by
  by_contra! hn
  have hdeg : ∀ x ∈ S, 2 ≤ ((S.filter (G.Adj x))).card := fun x hx => by have := hn x hx; omega
  obtain ⟨x, hx, hin⟩ := has_high_indegree G hne hdeg
  let A := (S.filter (G.Adj x))
  have ha : 2 ≤ A.card := hdeg x hx
  have ha_ne := card_pos.mp (show 0 < A.card by omega)
  have hc := neighborhood_count G S hx hor
  change ((S.erase x \ (S.filter (G.Adj x) ∪ S.filter fun u => G.Adj u x))).card + A.card + ((S.filter fun u => G.Adj u x)).card + 1 = S.card at hc
  have hd (y : V) (hy : y ∈ A) :
      2 ≤ ((A.filter (G.Adj y))).card + ((S.erase x \ (S.filter (G.Adj x) ∪ S.filter fun u => G.Adj u x))).card := by
    obtain ⟨hys, hxy⟩ := mem_filter.mp hy
    exact (hdeg y hys).trans (out_le_split G S hxy hor hnt)
  by_cases ht : A.card ≤ 2
  · have h1 (y : V) (hy : y ∈ A) : 1 ≤ ((A.filter (G.Adj y))).card := by have := hd y hy; omega
    obtain ⟨y, hy, hyin⟩ := has_high_indegree G ha_ne h1
    have hyout := h1 y hy
    have hh := neighborhood_count G A hy hor
    omega
  · have h2 (y : V) (hy : y ∈ A) : 2 ≤ ((A.filter (G.Adj y))).card := by have := hd y hy; omega
    obtain ⟨y, hy, hyin⟩ := has_high_indegree G ha_ne h2
    have hyout := h2 y hy
    have hh := neighborhood_count G A hy hor
    omega

omit [DecidableEq V] in
private theorem degree_balance [Fintype V] {r : ℕ}
    (hout : ∀ x, ((univ.filter (G.Adj x))).card = r)
    (hin : ∀ x, ((univ.filter fun u => G.Adj u x)).card ≤ r) (x : V) :
    ((univ.filter fun u => G.Adj u x)).card = r := by
  have hsum : (∑ v : V, ((univ.filter fun u => G.Adj u v)).card) = ∑ _v : V, r := by
    calc
      _ = ∑ v : V, ((univ.filter (G.Adj v))).card :=
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm
      _ = _ := by simp_rw [hout]
  apply le_antisymm (hin x)
  by_contra! hz
  exact (ne_of_lt (Finset.sum_lt_sum (fun v _ => hin v) ⟨x, mem_univ _, hz⟩)) hsum

/-- A triangle-free out-regular oriented graph on at most 3r vertices and with
2 ≤ r ≤ 6 cannot exist. -/
theorem triangle_of_degree_at_most_six [Fintype V] [Nonempty V] {r : ℕ}
    (hlo : 2 ≤ r) (hhi : r ≤ 6) (hsize : Fintype.card V ≤ 3*r)
    (hor : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (hout : ∀ x, (univ.filter fun y => G.Adj x y).card = r) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  by_contra! hnt0
  have hnt (a b c : V) (ab : G.Adj a b) (bc : G.Adj b c) : ¬ G.Adj c a :=
    hnt0 a b c ab bc
  have hinsmall (x : V) : ((univ.filter fun u => G.Adj u x)).card ≤ r := by
    by_contra! hi
    let A := (univ.filter (G.Adj x))
    have hcard : A.card = r := hout x
    have ha : A.Nonempty := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y, hy, hydeg⟩ := small_set_outdegree G ha (hcard.le.trans hhi) hor hnt
    have hsplit := out_le_split G univ (mem_filter.mp hy).2 hor hnt
    have hcount := neighborhood_count G univ (mem_univ x) hor
    rw [card_univ, hout] at hcount
    rw [hout] at hsplit
    change r ≤ ((A.filter (G.Adj y))).card + ((univ.erase x \ (univ.filter (G.Adj x) ∪ univ.filter fun u => G.Adj u x))).card at hsplit
    omega
  have hin := degree_balance G hout hinsmall
  let x : V := Classical.choice (inferInstance : Nonempty V)
  let A := (univ.filter (G.Adj x))
  let B := (univ.filter fun u => G.Adj u x)
  let R := (univ.erase x \ (univ.filter (G.Adj x) ∪ univ.filter fun u => G.Adj u x))
  have hA : A.card = r := hout x
  have hB : B.card = r := hin x
  have ha : A.Nonempty := card_pos.mp (show 0 < A.card by omega)
  have hpart : R.card + A.card + B.card + 1 = Fintype.card V := by
    simpa only [A, B, R, card_univ] using neighborhood_count G univ (mem_univ x) hor
  obtain ⟨y, hy, hsmall⟩ := small_set_outdegree G ha (hA.le.trans hhi) hor hnt
  have hxy := (mem_filter.mp hy).2
  have hsplit := out_le_split G univ hxy hor hnt
  rw [hout] at hsplit
  change r ≤ ((A.filter (G.Adj y))).card + R.card at hsplit
  have hr : R.card + 1 = r := by omega
  have hsingle : ((A.filter (G.Adj y))).card = 1 := by omega
  have hRout : ∀ z ∈ R, G.Adj y z := by
    intro z hz
    by_contra hno
    have sub : (univ.filter (G.Adj y)) ⊆ (A.filter (G.Adj y)) ∪ R.erase z := by
      intro w hw
      rcases mem_union.mp (out_split G univ hxy hor hnt hw) with ha | hb
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_erase.mpr
          ⟨fun he => hno (he ▸ (mem_filter.mp hw).2), hb⟩)
    have hu := (card_le_card sub).trans (card_union_le _ _)
    have he := card_erase_add_one hz
    rw [hout] at hu
    omega
  have noBy : ∀ t ∈ B, ¬ G.Adj t y := by
    intro t ht hty
    have htx := (mem_filter.mp ht).2
    have hsub : (univ.filter fun u => G.Adj u t) ⊆ B.erase t := by
      intro z hz
      have hzt := (mem_filter.mp hz).2
      refine mem_erase.mpr ⟨fun he => hor t t (he ▸ hzt) (he ▸ hzt), ?_⟩
      by_contra hno
      have hzB : ¬ G.Adj z x := fun hh => hno (mem_filter.mpr ⟨mem_univ z, hh⟩)
      have hzA : ¬ G.Adj x z := fun hxz => hnt x z t hxz hzt htx
      have hzx : z ≠ x := fun he => hor t x htx (he ▸ hzt)
      have hzR : z ∈ R := by simp [R, hzA, hzB, hzx]
      exact hnt t y z hty (hRout z hzR) hzt
    have hh := card_le_card hsub
    rw [hin] at hh
    have he := card_erase_add_one ht
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((A.filter (G.Adj y))).card by omega)
  obtain ⟨hwA, hyw⟩ := mem_filter.mp hw
  have hw_ne : w ≠ y := fun he => hor y y (he ▸ hyw) (he ▸ hyw)
  have hsub : (univ.filter fun u => G.Adj u y) ⊆ insert x ((A.erase y).erase w) := by
    intro z hz
    have hzy := (mem_filter.mp hz).2
    by_cases hzx : z = x
    · exact hzx ▸ mem_insert_self _ _
    · have hzA : z ∈ A := by
        by_contra hno
        have hza : ¬ G.Adj x z := fun h => hno (mem_filter.mpr ⟨mem_univ z, h⟩)
        have hzb : ¬ G.Adj z x := fun h => noBy z (mem_filter.mpr ⟨mem_univ z, h⟩) hzy
        have hzR : z ∈ R := by simp [R, hza, hzb, hzx]
        exact hor y z (hRout z hzR) hzy
      have hnzy : z ≠ y := fun he => hor y y (he ▸ hzy) (he ▸ hzy)
      have hnzw : z ≠ w := fun he => hor y w hyw (he ▸ hzy)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hnzw, mem_erase.mpr ⟨hnzy, hzA⟩⟩)
  have hp := (card_le_card hsub).trans (card_insert_le _ _)
  rw [hin] at hp
  have ht1 := card_erase_add_one hy
  have ht2 := card_erase_add_one (mem_erase.mpr ⟨hw_ne, hwA⟩)
  omega

/-- Thinning extends the triangle theorem to arbitrary outdegree at least r. -/
theorem triangle_of_min_degree_at_most_six [Fintype V] [Nonempty V] {r : ℕ}
    (hlo : 2 ≤ r) (hhi : r ≤ 6) (hsize : Fintype.card V ≤ 3*r)
    (hor : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (hdeg : ∀ x, r ≤ (univ.filter fun y => G.Adj x y).card) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  choose S hsub hc using fun x => exists_subset_card_eq (hdeg x)
  let D : Digraph V := ⟨fun x y => y ∈ S x⟩
  let : DecidableRel D.Adj := fun _ _ => Finset.decidableMem _ _
  have hedge (x y : V) (h : D.Adj x y) : G.Adj x y :=
    (mem_filter.mp (hsub x h)).2
  have hr (x : V) : (univ.filter fun y => D.Adj x y).card = r := by
    have he : (univ.filter fun y => D.Adj x y) = S x := by ext y; simp [D]
    rw [he, hc]
  obtain ⟨x, y, z, hxy, hyz, hzx⟩ :=
    triangle_of_degree_at_most_six D hlo hhi hsize
      (fun a b hab hba => hor a b (hedge a b hab) (hedge b a hba)) hr
  exact ⟨x, y, z, hedge x y hxy, hedge y z hyz, hedge z x hzx⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The degree-six order bound is sharp, as the 19-vertex forward circulant shows. -/
theorem sharp_at_nineteen :
    let A (x y : Fin 19) := 1 ≤ (y.val + 19 - x.val) % 19 ∧
      (y.val + 19 - x.val) % 19 ≤ 6
    (∀ x, (univ.filter fun y => A x y).card = 6) ∧
    (∀ x y, A x y → ¬ A y x) ∧ ¬ (∃ x y z, A x y ∧ A y z ∧ A z x) := by
  decide +kernel

end OMA.CHDegreeSixElementary

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1

open OMA.S_opg_caccetta_haggkvist_conjecture

/-- The triangle range at outdegree at least seven. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (G : Digraph (Fin n)) [DecidableRel G.Adj],
    7 ≤ r → 2*r+2 ≤ n → n ≤ 3*r →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    HasDirectedCycleOfLength G 3

/-- The longer-cycle range after removing graphs that already have a triangle. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 3*r < n →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ¬ HasDirectedCycleOfLength G 3 →
    ∃ k, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧ HasDirectedCycleOfLength G k

private theorem cycle_of_triangle {V : Type} (G : Digraph V)
    (hloop : ∀ x, ¬ G.Adj x x)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    HasDirectedCycleOfLength G 3 := by
  have ab : a ≠ b := fun h => hloop b (h ▸ hab)
  have bc : b ≠ c := fun h => hloop c (h ▸ hbc)
  have ca : c ≠ a := fun h => hloop a (h ▸ hca)
  let cycl : Fin 3 → V := ![a,b,c]
  refine ⟨by decide, cycl, ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [cycl, ne_comm]
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hca

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1.H2 := by
  intro htriangle hlong n r G _ hr hn hloop hor hreg hpair
  have hrq : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have budget : 3 ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ hrq).mpr
    exact_mod_cast (show 2*r < n by omega)
  by_cases hdense : n ≤ 3*r
  · refine ⟨3, budget, ?_⟩
    by_cases hrsmall : r ≤ 6
    · have hpos : 0 < n := by omega
      let : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
      have hsize : Fintype.card (Fin n) ≤ 3*r := by simpa using hdense
      obtain ⟨a, b, c, hab, hbc, hca⟩ :=
        OMA.CHDegreeSixElementary.triangle_of_degree_at_most_six G hr hrsmall hsize hor hreg
      exact cycle_of_triangle G hloop hab hbc hca
    · exact htriangle n r G (by omega) hn hdense hloop hor hreg hpair
  · by_cases ht : HasDirectedCycleOfLength G 3
    · exact ⟨3, budget, ht⟩
    · exact hlong n r G hr (by omega) hloop hor hreg hpair ht

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1
