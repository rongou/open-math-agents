import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
import Mathlib

/-!
# A growing score band and cyclic partitions in the unbalanced Sumner step

Credit: @asternberg. This refines @Stefano299's R4.H2.R1.H2. The Hall counting
argument in this file proves that a tournament of minimum semidegree at least
n − 1 − a suffices for any tree with k > a(a − 1) leaves and at least two
nonleaves, when 1 ≤ a ≤ k. The remaining cases separate cyclic three-part
hosts from hosts admitting no such partition. The original induction hypothesis
is available in both branches.
-/
namespace SumnerHallMaster

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

lemma degree_sum_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) (v : V) (hv : v ∈ P) :
    (P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card = P.card - 1 := by
  have hdisj : Disjoint (P.filter (G.Adj v)) (P.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hw =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hunion : P.filter (G.Adj v) ∪ P.filter (fun u => G.Adj u v) = P.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨huP, h⟩ | ⟨huP, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, huP⟩
      · exact ⟨ne_of_adj_tourn hG h, huP⟩
    · rintro ⟨hne, huP⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨huP, h⟩
      · exact Or.inr ⟨huP, h⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at hc
  exact hc

lemma sum_outDeg_eq_sum_inDeg {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ v ∈ P, (P.filter (G.Adj v)).card = ∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma two_mul_sum_inDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card) = P.card * (P.card - 1) := by
  have hsum : ∑ v ∈ P, ((P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card) =
      ∑ _v ∈ P, (P.card - 1) :=
    Finset.sum_congr rfl fun v hv => degree_sum_finset hG P v hv
  rw [Finset.sum_add_distrib, sum_outDeg_eq_sum_inDeg G P, Finset.sum_const, smul_eq_mul] at hsum
  omega

lemma two_mul_sum_outDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (G.Adj v)).card) = P.card * (P.card - 1) := by
  rw [sum_outDeg_eq_sum_inDeg G P]
  exact two_mul_sum_inDeg_finset hG P

lemma exists_outDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra! hlt
  have hle : ∀ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n - 4 :=
    fun v _ => by have := hlt v; omega
  have hsum_le : ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤
      (Finset.univ : Finset V).card * (2 * n - 4) := by
    calc ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card
        ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 * n - 4) := Finset.sum_le_sum hle
      _ = (Finset.univ : Finset V).card * (2 * n - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum] at hsum_le
  have h2 := two_mul_sum_outDeg_finset hG (Finset.univ : Finset V)
  rw [Finset.card_univ, hV] at hsum_le h2
  have hlt_mul : (2 * n - 2) * (2 * n - 4) < (2 * n - 2) * (2 * n - 2 - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

lemma exists_inDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
  let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
  exact exists_outDeg_ge_n_sub_one hn Grev hV hGrev

lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

private theorem degree_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

theorem unique_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private theorem path_stays_in_core {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) →
      ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h; apply hno; subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1; omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

theorem core_isTree {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W)) :
    (T.induce ({w : W | T.degree w ≠ 1} : Set W)).IsTree := by
  have hpre : (T.induce ({w : W | T.degree w ≠ 1} : Set W)).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

private theorem path_of_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

theorem no_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

theorem leaf_parent_exists {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) :=
    fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

set_option maxHeartbeats 1600000 in
/-- **Master Core-Edge + Hall-Deficit Theorem**:
Given an oriented tree `D` on `n` vertices with leaf set `L` (`|L| = k`), core `C = W \ L`
(`|C| = n - k ≥ 2`), and a tournament `G` on `2n - 2` vertices with minimum semidegree
`δ⁰(G) ≥ n - 1 - a` (`1 ≤ a ≤ k`), suppose there is a core vertex `r0 ∈ C` and `signOut : Bool`
such that NO nonempty Hall-obstruction leaf set `S ⊆ L` can arise at the tree level:
specifically, for every `d` with `d < a` and `1 ≤ k - d`, there do NOT exist disjoint subsets
`Aplus, Aminus ⊆ C` with:
  1. `(signOut = true → r0 ∉ Aplus)` and `(signOut = false → r0 ∉ Aminus)`
  2. `k - d ≤ ∑ p ∈ Aplus, k+(p) + ∑ q ∈ Aminus, k-(q)`
  3. `∀ p ∈ Aplus, deg^-_{C}(p) ≤ a - d - 1` and
     `Aplus.card * (Aplus.card - 1) + 2 * #{(q, p) ∈ (C \ Aplus) × Aplus | D.Adj q p} ≤ 2 * Aplus.card * (a - d - 1)`
  4. `∀ q ∈ Aminus, deg^+_{C}(q) ≤ a - d - 1` and
     `Aminus.card * (Aminus.card - 1) + 2 * #{(q, p) ∈ Aminus × (C \ Aminus) | D.Adj q p} ≤ 2 * Aminus.card * (a - d - 1)`.
Then `Embeds D G` holds! -/
theorem embeds_of_master_hall_criterion {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hak : a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (r0 : W)
    (hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1)
    (signOut : Bool)
    (hNoObs :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ d : ℕ, d < a → 1 ≤ Lset.card - d →
        ∀ Aplus Aminus : Finset W,
          Aplus ⊆ Cset → Aminus ⊆ Cset → Disjoint Aplus Aminus →
          (signOut = true → r0 ∉ Aplus) →
          (signOut = false → r0 ∉ Aminus) →
          (∀ p ∈ Aplus, (Cset.filter (fun q => D.Adj q p)).card ≤ a - d - 1) →
          (∀ q ∈ Aminus, (Cset.filter (fun p => D.Adj q p)).card ≤ a - d - 1) →
          Aplus.card * (Aplus.card - 1) +
            2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
            2 * Aplus.card * (a - d - 1) →
          Aminus.card * (Aminus.card - 1) +
            2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
            2 * Aminus.card * (a - d - 1) →
          (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
            (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := by
    intro w; simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := by
    intro w; simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  have hk_ge_a : a ≤ k := hak
  have hr0_deg : T.degree r0 ≠ 1 := by rw [hdeg_eq]; exact hr0_core
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), hTc,
     fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  -- Choose anchor vertex v0 in V with degree >= n - 1 in direction signOut
  have hex_v0 : ∃ v0 : V,
      (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj v0)).card) ∧
      (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v0)).card) := by
    by_cases hso : signOut = true
    · obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun _ => hv0, fun hf => by rw [hso] at hf; cases hf⟩
    · obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun ht => absurd ht hso, fun _ => hv0⟩
  obtain ⟨v0, hv0_out, hv0_in⟩ := hex_v0
  let r0_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨r0, hr0_deg⟩
  obtain ⟨f, hf_inj, hf_r0⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc hcard_core hDc
    r0_sub G hG.1 (n - 1 - a) (by omega) hSemi v0
  let fc : ({w : W | T.degree w ≠ 1} : Set W) → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  -- Leaf type and candidate choices in F
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  -- Helper: split neighbors of any fc p into F and used.erase (fc p)
  have hsplit_out : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on Lsub!
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    -- 1. Every leaf l ∈ S has choices(l).card ≥ k - a, so d < a!
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - a ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_a : d < a := by
      have := hchoices_lb l0
      omega
    -- 2. Define Aplus and Aminus in Cset
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Csub := ({w : W | T.degree w ≠ 1} : Set W)
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have hAm_sub : Aminus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    -- 3. Disjoint Aplus Aminus: if p ∈ both, choices(l+) ∪ choices(l-) = F, size n+k-2 ≥ k ≥ S.card!
    have hDisj_sub : Disjoint Aplus_sub Aminus_sub := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨lp, hlpS, hlp_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨lm, hlmS, hlm_eq⟩ := Finset.mem_image.mp hp2
      have hlp_in : lp ∈ S := (Finset.mem_filter.mp hlpS).1
      have hlp_out : isOut lp := (Finset.mem_filter.mp hlpS).2
      have hlm_in : lm ∈ S := (Finset.mem_filter.mp hlmS).1
      have hlm_nout : ¬ isOut lm := (Finset.mem_filter.mp hlmS).2
      have hF_sub : F ⊆ U_S := by
        rw [hUS_eq]
        intro z hzF
        have hzne : z ≠ fc p := fun heq =>
          (Finset.mem_sdiff.mp hzF).2 (heq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ p))
        rcases adj_or_rev_tourn hG hzne.symm with h1 | h2
        · apply Finset.subset_biUnion_of_mem choices hlp_in
          simp only [choices, hlp_out, ↓reduceIte, hlp_eq, Finset.mem_filter]
          exact ⟨hzF, h1⟩
        · apply Finset.subset_biUnion_of_mem choices hlm_in
          simp only [choices, hlm_nout, ↓reduceIte, hlm_eq, Finset.mem_filter]
          exact ⟨hzF, h2⟩
      have hF_le := Finset.card_le_card hF_sub
      omega
    have hDisj : Disjoint Aplus Aminus := Finset.disjoint_map embC |>.mpr hDisj_sub
    -- 4. Pinned r0 exclusion
    have hr0_not_Ap : signOut = true → r0 ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_out hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    have hr0_not_Am : signOut = false → r0 ∉ Aminus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hp
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_in hso
      have h1 := hsplit_in r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u v0)).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par, hfc_r0]
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      omega
    -- 5. Key bound: for every p ∈ Aplus_sub, |N^-_G(fc p) ∩ used| ≤ a - d - 1,
    --    and for every q ∈ Aminus_sub, |N^+_G(fc q) ∩ used| ≤ a - d - 1!
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ a - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ a - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    -- 6. Helper injection map from Cset to V
    let fcW : W → V := fun q => if hq : T.degree q ≠ 1 then fc ⟨q, hq⟩ else v0
    have hfcW_eq : ∀ (q : W) (hq : T.degree q ≠ 1), fcW q = fc ⟨q, hq⟩ :=
      fun q hq => dif_pos hq
    have hfcW_inj : ∀ q1 ∈ Cset, ∀ q2 ∈ Cset, fcW q1 = fcW q2 → q1 = q2 := by
      intro q1 hq1 q2 hq2 heq
      have h1 : T.degree q1 ≠ 1 := (hC_iff q1).mp hq1
      have h2 : T.degree q2 ≠ 1 := (hC_iff q2).mp hq2
      rw [hfcW_eq q1 h1, hfcW_eq q2 h2] at heq
      exact congrArg Subtype.val (hfc_inj heq)
    -- Individual core degree bounds
    have hCoreIn_le : ∀ w ∈ Aplus, (Cset.filter (fun q => D.Adj q w)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
      have hle := hin_used_le p hp
      have hinj_map : (Cset.filter (fun q => D.Adj q p.val)).card ≤
          (used.filter (fun u => G.Adj u (fc p))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
          have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1
          let q_sub : Csub := ⟨q, hqC⟩
          rw [hfcW_eq q hqC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub),
            f.map_adj' (u := q_sub) (v := p) hq.2⟩
        · intro q1 hq1 q2 hq2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          exact hfcW_inj q1 hq1.1 q2 hq2.1 heq
      exact hinj_map.trans hle
    have hCoreOut_le : ∀ w ∈ Aminus, (Cset.filter (fun p => D.Adj w p)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
      have hle := hout_used_le q hq
      have hinj_map : (Cset.filter (fun p => D.Adj q.val p)).card ≤
          (used.filter (G.Adj (fc q))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
          have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1
          let p_sub : Csub := ⟨p, hpC⟩
          rw [hfcW_eq p hpC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub),
            f.map_adj' (u := q) (v := p_sub) hp.2⟩
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          exact hfcW_inj p1 hp1.1 p2 hp2.1 heq
      exact hinj_map.trans hle
    -- 7. Master Tournament + Core-Edge Sum Inequality for Aplus
    have hMaster_Ap :
        Aplus.card * (Aplus.card - 1) +
          2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
          2 * Aplus.card * (a - d - 1) := by
      let Pplus : Finset V := Aplus_sub.image fc
      have hPp_card : Pplus.card = Aplus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hpt : ∀ p ∈ Aplus_sub,
          (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            (used.filter (fun u => G.Adj u (fc p))).card := by
        intro p hp
        have hPp_sub_used : Pplus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aplus_sub)
        have hdisj : Disjoint (Pplus.filter (fun u => G.Adj u (fc p)))
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pplus.filter (fun u => G.Adj u (fc p)) ∪
            (used \ Pplus).filter (fun u => G.Adj u (fc p)) =
            used.filter (fun u => G.Adj u (fc p)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPp_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pplus <;> tauto
        have hcard_eq : (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card =
            (used.filter (fun u => G.Adj u (fc p))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1.1
            let q_sub : Csub := ⟨q, hqC⟩
            rw [hfcW_eq q hqC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub), ?_⟩,
              f.map_adj' (u := q_sub) (v := p) hq.2⟩
            intro hmemP
            obtain ⟨q', hq'Ap, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hqq' : q_sub = q' := hfc_inj hfc_eq.symm
            apply hq.1.2
            exact Finset.mem_map.mpr ⟨q', hq'Ap, (congrArg Subtype.val hqq').symm⟩
          · intro q1 hq1 q2 hq2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq1 hq2
            exact hfcW_inj q1 hq1.1.1 q2 hq2.1.1 heq
        omega
      have hsum1 : ∑ p ∈ Aplus_sub,
          ((Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card) ≤
          ∑ p ∈ Aplus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun p hp => (hpt p hp).trans (hin_used_le p hp)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ p ∈ Aplus_sub, (Pplus.filter (fun u => G.Adj u (fc p))).card =
          ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card :=
        (Finset.sum_image (f := fun v => (Pplus.filter (fun u => G.Adj u v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ p ∈ Aplus_sub, ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card =
          ∑ w ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q w)).card :=
        (Finset.sum_map Aplus_sub embC
          (fun w => ((Cset \ Aplus).filter (fun q => D.Adj q w)).card)).symm
      have h2P := two_mul_sum_inDeg_finset hG Pplus
      have hAp_cnt : Aplus_sub.card = Aplus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAp_cnt] at hsum1
      rw [hPp_card] at h2P
      have hmul_assoc1 : 2 * (Aplus.card * (a - d - 1)) = 2 * Aplus.card * (a - d - 1) := by ring
      omega
    -- 8. Master Tournament + Core-Edge Sum Inequality for Aminus
    have hMaster_Am :
        Aminus.card * (Aminus.card - 1) +
          2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
          2 * Aminus.card * (a - d - 1) := by
      let Pminus : Finset V := Aminus_sub.image fc
      have hPm_card : Pminus.card = Aminus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hqt : ∀ q ∈ Aminus_sub,
          (Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            (used.filter (G.Adj (fc q))).card := by
        intro q hq
        have hPm_sub_used : Pminus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aminus_sub)
        have hdisj : Disjoint (Pminus.filter (G.Adj (fc q)))
            ((used \ Pminus).filter (G.Adj (fc q))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pminus.filter (G.Adj (fc q)) ∪
            (used \ Pminus).filter (G.Adj (fc q)) =
            used.filter (G.Adj (fc q)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPm_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pminus <;> tauto
        have hcard_eq : (Pminus.filter (G.Adj (fc q))).card +
            ((used \ Pminus).filter (G.Adj (fc q))).card =
            (used.filter (G.Adj (fc q))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            ((used \ Pminus).filter (G.Adj (fc q))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1.1
            let p_sub : Csub := ⟨p, hpC⟩
            rw [hfcW_eq p hpC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub), ?_⟩,
              f.map_adj' (u := q) (v := p_sub) hp.2⟩
            intro hmemP
            obtain ⟨p', hp'Am, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hpp' : p_sub = p' := hfc_inj hfc_eq.symm
            apply hp.1.2
            exact Finset.mem_map.mpr ⟨p', hp'Am, (congrArg Subtype.val hpp').symm⟩
          · intro p1 hp1 p2 hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
            exact hfcW_inj p1 hp1.1.1 p2 hp2.1.1 heq
        omega
      have hsum1 : ∑ q ∈ Aminus_sub,
          ((Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card) ≤
          ∑ q ∈ Aminus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun q hq => (hqt q hq).trans (hout_used_le q hq)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ q ∈ Aminus_sub, (Pminus.filter (G.Adj (fc q))).card =
          ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card :=
        (Finset.sum_image (f := fun v => (Pminus.filter (G.Adj v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ q ∈ Aminus_sub, ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card =
          ∑ w ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj w p)).card :=
        (Finset.sum_map Aminus_sub embC
          (fun w => ((Cset \ Aminus).filter (fun p => D.Adj w p)).card)).symm
      have h2P := two_mul_sum_outDeg_finset hG Pminus
      have hAm_cnt : Aminus_sub.card = Aminus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAm_cnt] at hsum1
      rw [hPm_card] at h2P
      have hmul_assoc2 : 2 * (Aminus.card * (a - d - 1)) = 2 * Aminus.card * (a - d - 1) := by ring
      omega
    -- 9. Bound Splus.card and Sminus.card by leaf counts of Aplus and Aminus!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    -- 10. Contradict hNoObs!
    have hlt_obs := hNoObs d hd_lt_a h1_le_kd Aplus Aminus hAp_sub hAm_sub hDisj
      hr0_not_Ap hr0_not_Am hCoreIn_le hCoreOut_le hMaster_Ap hMaster_Am
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < k - d at hlt_obs
    omega
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  -- Glue core embedding fc and leaf matching gL!
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

/-- The directional leaf counts at the core vertices partition the leaves. -/
lemma leaf_partition_sum {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    let Lset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    let Cset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
    Lset.card = ∑ p ∈ Cset, ((Lset.filter (fun l => D.Adj p l)).card +
                             (Lset.filter (fun l => D.Adj l p)).card) := by
  classical
  dsimp only
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hC_pos : 0 < Cset.card := by change 2 ≤ n - Lset.card at hcore2; omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  have hbiU : Lset = Cset.biUnion (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hlL
      have hldeg : T.degree l = 1 := (hL_iff l).mp hlL
      obtain ⟨p, hp⟩ := leaf_parent_exists T hT hc_ne ⟨l, hldeg⟩
      refine ⟨p.val, (hC_iff p.val).mpr p.property, hlL, ?_⟩
      rcases adj_or_rev_orient hO hp with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro ⟨_, _, hlL, _⟩; exact hlL
  have hpw : (Cset : Set W).PairwiseDisjoint
      (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter] at hl1 hl2
    have hldeg : T.degree l = 1 := (hL_iff l).mp hl1.1
    have hT1 : T.Adj l p1 := hl1.2.elim (fun h => (hO.1 p1 l h).symm) (hO.1 l p1)
    have hT2 : T.Adj l p2 := hl2.2.elim (fun h => (hO.1 p2 l h).symm) (hO.1 l p2)
    exact hne (unique_neighbor T hldeg hT1 hT2)
  have hcard_biU := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hpw] at hcard_biU
  rw [hcard_biU]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdisj_dir : Disjoint (Lset.filter (fun l => D.Adj p l))
      (Lset.filter (fun l => D.Adj l p)) :=
    Finset.disjoint_left.mpr fun l h1 h2 => by
      have hpl := (Finset.mem_filter.mp h1).2
      have hlp := (Finset.mem_filter.mp h2).2
      exact ((hO.2 p l (hO.1 p l hpl)).mp hpl) hlp
  have hun_dir : Lset.filter (fun l => D.Adj p l ∨ D.Adj l p) =
      Lset.filter (fun l => D.Adj p l) ∪ Lset.filter (fun l => D.Adj l p) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hun_dir, Finset.card_union_of_disjoint hdisj_dir]


end SumnerHallMaster

namespace SumnerHallWeighted

open Finset

private lemma sum_le_card_mul {α : Type*} (S : Finset α) (w : α → ℕ) {b : ℕ}
    (h : ∀ i ∈ S, w i ≤ b) : ∑ i ∈ S, w i ≤ S.card * b := by
  calc
    ∑ i ∈ S, w i ≤ ∑ _i ∈ S, b := Finset.sum_le_sum h
    _ = S.card * b := by simp

private lemma sign_partition_card {α : Type*} (S : Finset α) (sign : α → Bool) :
    (S.filter (fun i => sign i = true)).card + (S.filter (fun i => sign i = false)).card = S.card := by
  simpa only [Bool.not_eq_true] using S.card_filter_add_card_filter_not (fun i => sign i = true)

private lemma sign_partition_sum {α : Type*} (S : Finset α) (sign : α → Bool) (w : α → ℕ) :
    (∑ i ∈ S.filter (fun i => sign i = true), w i) +
      (∑ i ∈ S.filter (fun i => sign i = false), w i) = ∑ i ∈ S, w i := by
  simpa only [Bool.not_eq_true] using S.sum_filter_add_sum_filter_not (fun i => sign i = true) w

private lemma twice_bound {a m : ℕ} (ha : m < a) :
    2 * (2 * (a - m) - 1) * m ≤ a * (a - 1) := by
  have ha1 : 1 ≤ a := by omega
  have ham : m ≤ a := by omega
  have hdiff : 1 ≤ 2 * (a - m) := by omega
  zify [ha1, ham, hdiff]
  let x : ℤ := (a : ℤ) - 2 * m
  have hx : 0 ≤ x * (x - 1) := by
    rcases le_or_gt x 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  dsimp [x] at hx
  nlinarith

private lemma shortfall_bound {a m : ℕ} (ha : m < a) :
    (2 * (2 * (a - m) - 1) + 1) * m ≤ a * (a - 1) + (2 * (a - m) - 1) := by
  have ha1 : 1 ≤ a := by omega
  have ham : m ≤ a := by omega
  have hdiff : 1 ≤ 2 * (a - m) := by omega
  have hz : (m : ℤ) + 1 ≤ a := by exact_mod_cast ha
  zify [ha1, ham, hdiff]
  nlinarith [sq_nonneg ((a : ℤ) - 2 * m)]

/-- There is a signed category whose exclusion makes the Hall weight threshold impossible. -/
theorem exists_heavy_anchor_excluding {α : Type*} [DecidableEq α]
    (S : Finset α) (sign : α → Bool) (w : α → ℕ)
    (hpos : ∀ x ∈ S, 0 < w x) {a k : ℕ} (hak : a ≤ k) (ha : 1 ≤ a)
    (hsum : ∑ x ∈ S, w x = k) (hk : a * (a - 1) < k) :
    ∃ x ∈ S, ∀ d, d < a → ∀ B ⊆ S.erase x,
      (B.filter (fun i => sign i = true)).card ≤ 2 * (a - d) - 1 →
      (B.filter (fun i => sign i = false)).card ≤ 2 * (a - d) - 1 →
      (∑ i ∈ B, w i) < k - d := by
  by_contra! hbad
  have hS : S.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨x₀, hx₀, hmax⟩ := S.exists_max_image w hS
  let m := w x₀
  have hm : 1 ≤ m := hpos x₀ hx₀
  have hle : ∀ i ∈ S, w i ≤ m := hmax
  have hm_lt_a : m < a := by
    obtain ⟨d, hd, B, hB, _, _, hlarge⟩ := hbad x₀ hx₀
    have hsumB := Finset.sum_le_sum_of_subset hB (f := w)
    have herase := S.sum_erase_add w hx₀
    omega
  let t := 2 * (a - m) - 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hk_weight : 2 * t * m < k := lt_of_le_of_lt (twice_bound hm_lt_a) hk
  have hcount_large : 2 * t + 1 ≤ S.card := by
    have htotal := sum_le_card_mul S w hle
    rw [hsum] at htotal
    by_contra! h
    exact (not_le_of_gt hk_weight) (htotal.trans (Nat.mul_le_mul_right m (by omega)))
  have hmax_anchor : ∀ x ∈ S, w x = m →
      ((S.erase x).filter (fun i => sign i = true)).card = t ∧
      ((S.erase x).filter (fun i => sign i = false)).card = t := by
    intro x hx hw
    obtain ⟨d, hd, B, hB, hplus, hminus, hlarge⟩ := hbad x hx
    have hsumB := Finset.sum_le_sum_of_subset hB (f := w)
    have herase := S.sum_erase_add w hx
    have hmd : m ≤ d := by omega
    let t' := 2 * (a - d) - 1
    have hcardB : B.card ≤ 2 * t' := by
      have hpart := sign_partition_card B sign
      change _ ≤ t' at hplus hminus
      omega
    have hweightB := sum_le_card_mul B w
      (fun i hi => hle i (Finset.mem_of_mem_erase (hB hi)))
    have hk_bound : k ≤ d + 2 * t' * m := by
      have hmul := Nat.mul_le_mul_right m hcardB
      omega
    have hd_eq : d = m := by
      by_contra! hd_ne
      let e := d - m
      have he : 1 ≤ e := by dsimp [e]; omega
      have hd' : d = m + e := by dsimp [e]; omega
      have ht' : t = t' + 2 * e := by dsimp [t, t', e]; omega
      have hem : e ≤ e * m := by simpa using Nat.mul_le_mul_left e hm
      have hme : m ≤ e * m := by simpa using Nat.mul_le_mul_right m he
      have hde : d ≤ 4 * (e * m) := by omega
      have hcalc : d + 2 * t' * m ≤ 2 * t * m := by
        rw [ht']
        nlinarith only [hde]
      exact (not_le_of_gt hk_weight) (hk_bound.trans hcalc)
    have hB_eq : B = S.erase x := by
      apply Finset.Subset.antisymm hB
      intro i hi
      by_contra! hnot
      have hstrict := Finset.sum_lt_sum_of_subset hB hi hnot
        (hpos i (Finset.mem_of_mem_erase hi)) (fun _ _ _ => Nat.zero_le _)
      omega
    subst B
    have hpart := sign_partition_card (S.erase x) sign
    have hsize := S.card_erase_of_mem hx
    rw [hd_eq] at hplus hminus
    change _ ≤ t at hplus hminus
    exact ⟨by omega, by omega⟩
  let P := S.filter (fun i => sign i = true)
  let Q := S.filter (fun i => sign i = false)
  have hPpart : P.card + Q.card = S.card := sign_partition_card S sign
  have hsum_PQ : (∑ i ∈ P, w i) + (∑ i ∈ Q, w i) = k :=
    (sign_partition_sum S sign w).trans hsum
  have hx₀_count := hmax_anchor x₀ hx₀ rfl
  obtain ⟨hpos₀, hneg₀⟩ := hx₀_count
  rw [Finset.filter_erase] at hpos₀ hneg₀
  change (P.erase x₀).card = t at hpos₀
  change (Q.erase x₀).card = t at hneg₀
  have hP : t ≤ P.card := hpos₀ ▸ Finset.card_le_card (Finset.erase_subset _ _)
  have hQ : t ≤ Q.card := hneg₀ ▸ Finset.card_le_card (Finset.erase_subset _ _)
  have hS_card : S.card = 2 * t + 1 := by
    have hparts := sign_partition_card (S.erase x₀) sign
    rw [Finset.filter_erase, Finset.filter_erase, S.card_erase_of_mem hx₀] at hparts
    change (P.erase x₀).card + (Q.erase x₀).card = _ at hparts
    omega
  have hshort : (2 * t + 1) * m < k + t :=
    lt_of_le_of_lt (shortfall_bound hm_lt_a) (Nat.add_lt_add_right hk t)
  have hPweight : ∃ x ∈ P, w x = m := by
    by_contra! h
    have hwP := sum_le_card_mul P w (b := m - 1) fun i hi => by
      have := hle i (Finset.mem_of_mem_filter i hi)
      have := h i hi
      omega
    have hwQ := sum_le_card_mul Q w fun i hi => hle i (Finset.mem_of_mem_filter i hi)
    have hbound : k + P.card ≤ (P.card + Q.card) * m := by
      rw [Nat.add_mul]
      have hmul : P.card * (m - 1) + P.card = P.card * m := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hPpart, hS_card] at hbound
    omega
  have hQweight : ∃ x ∈ Q, w x = m := by
    by_contra! h
    have hwP := sum_le_card_mul P w fun i hi => hle i (Finset.mem_of_mem_filter i hi)
    have hwQ := sum_le_card_mul Q w (b := m - 1) fun i hi => by
      have := hle i (Finset.mem_of_mem_filter i hi)
      have := h i hi
      omega
    have hbound : k + Q.card ≤ (P.card + Q.card) * m := by
      rw [Nat.add_mul]
      have hmul : Q.card * (m - 1) + Q.card = Q.card * m := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hPpart, hS_card] at hbound
    omega
  obtain ⟨xp, hxp, hwxp⟩ := hPweight
  obtain ⟨xq, hxq, hwxq⟩ := hQweight
  have hpc := (hmax_anchor xp (Finset.mem_of_mem_filter _ hxp) hwxp).1
  have hqc := (hmax_anchor xq (Finset.mem_of_mem_filter _ hxq) hwxq).1
  rw [Finset.filter_erase] at hpc hqc
  change (P.erase xp).card = t at hpc
  change (P.erase xq).card = t at hqc
  have hxq_not : xq ∉ P := by
    intro h
    have hp := (Finset.mem_filter.mp h).2
    have hq := (Finset.mem_filter.mp hxq).2
    rw [hq] at hp
    contradiction
  rw [Finset.card_erase_of_mem hxp] at hpc
  rw [Finset.erase_eq_of_notMem hxq_not] at hqc
  omega

end SumnerHallWeighted

namespace SumnerHallMaster

open Finset Digraph SumnerUniversalTournamentConjecture

private lemma card_bound_of_hall_score {a d s e : ℕ} (hd : d < a)
    (hscore : s * (s - 1) + 2 * e ≤ 2 * s * (a - d - 1)) :
    s ≤ 2 * (a - d) - 1 := by
  by_cases hs : s = 0
  · simp [hs]
  have hmul : s * (s - 1) ≤ s * (2 * (a - d - 1)) := by
    have hcomm : 2 * s * (a - d - 1) = s * (2 * (a - d - 1)) := by ring
    omega
  have hle := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

private lemma sum_filter_pos {α : Type*} (S : Finset α) (w : α → ℕ) :
    ∑ i ∈ S.filter (fun i => 0 < w i), w i = ∑ i ∈ S, w i := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

/-- Every tree with `k > a * (a - 1)` leaves and at least two nonleaves embeds in a
`(2*n-2)`-vertex tournament of minimum semidegree at least `n-1-a`, provided `1 ≤ a ≤ k`. -/
theorem embeds_of_hall_weighted_cutoff {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hak : a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hk : a * (a - 1) < (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  classical
  let L := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let C := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp (x : W) := (L.filter (fun l => D.Adj x l)).card
  let km (x : W) := (L.filter (fun l => D.Adj l x)).card
  let w (p : W × Bool) := if p.2 = true then kp p.1 else km p.1
  let S := (C ×ˢ (Finset.univ : Finset Bool)).filter (fun p => 0 < w p)
  have hpart : L.card = ∑ x ∈ C, (kp x + km x) := leaf_partition_sum D hW hD hcore2
  have hsum : ∑ x ∈ S, w x = L.card := by
    dsimp only [S]
    rw [sum_filter_pos, Finset.sum_product, hpart]
    apply Finset.sum_congr rfl
    intro p _
    simp [w, Fintype.univ_bool]
  obtain ⟨⟨p, s⟩, hp, hpin⟩ := SumnerHallWeighted.exists_heavy_anchor_excluding
    S Prod.snd w (fun x hx => (Finset.mem_filter.mp hx).2) hak ha hsum hk
  have hpC : p ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hp_core : (Finset.univ.filter (fun z : W => D.Adj p z ∨ D.Adj z p)).card ≠ 1 :=
    (Finset.mem_filter.mp hpC).2
  apply embeds_of_master_hall_criterion hn ha D hW hD G hV hG hSemi hak hcore2 p hp_core s
  dsimp only
  intro d hd _ Aplus Aminus hp_sub hm_sub _ hp_avoid hm_avoid _ _ hp_score hm_score
  change Aplus ⊆ C at hp_sub
  change Aminus ⊆ C at hm_sub
  change (∑ x ∈ Aplus, kp x) + (∑ x ∈ Aminus, km x) < L.card - d
  let Bplus := Aplus ×ˢ ({true} : Finset Bool)
  let Bminus := Aminus ×ˢ ({false} : Finset Bool)
  let B := (Bplus ∪ Bminus).filter (fun p => 0 < w p)
  have hp_embed : Bplus ⊆ C ×ˢ Finset.univ :=
    Finset.product_subset_product hp_sub (Finset.subset_univ _)
  have hm_embed : Bminus ⊆ C ×ˢ Finset.univ :=
    Finset.product_subset_product hm_sub (Finset.subset_univ _)
  have hB : B ⊆ S.erase (p, s) := by
    intro q hq
    have ⟨hside, hweight⟩ := Finset.mem_filter.mp hq
    have hqs : q ∈ S := Finset.mem_filter.mpr
      ⟨(Finset.mem_union.mp hside).elim (fun h => hp_embed h) (fun h => hm_embed h), hweight⟩
    apply Finset.mem_erase.mpr ⟨?_, hqs⟩
    rintro rfl
    rcases Finset.mem_union.mp hside with h | h
    · have ⟨hqA, hqsign⟩ := Finset.mem_product.mp h
      exact hp_avoid (by simpa using hqsign) hqA
    · have ⟨hqA, hqsign⟩ := Finset.mem_product.mp h
      exact hm_avoid (by simpa using hqsign) hqA
  have hp_card : (B.filter (fun q => q.2 = true)).card ≤ Aplus.card := by
    calc
      (B.filter (fun q => q.2 = true)).card ≤ Bplus.card := by
        apply Finset.card_le_card
        intro q hq
        have ⟨hqB, hqsign⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hqB).1 with h | h
        · exact h
        · have := (Finset.mem_product.mp h).2
          simp [hqsign] at this
      _ = Aplus.card := by simp [Bplus]
  have hm_card : (B.filter (fun q => q.2 = false)).card ≤ Aminus.card := by
    calc
      (B.filter (fun q => q.2 = false)).card ≤ Bminus.card := by
        apply Finset.card_le_card
        intro q hq
        have ⟨hqB, hqsign⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hqB).1 with h | h
        · have := (Finset.mem_product.mp h).2
          simp [hqsign] at this
        · exact h
      _ = Aminus.card := by simp [Bminus]
  have hweights : ∑ q ∈ B, w q = (∑ x ∈ Aplus, kp x) + (∑ x ∈ Aminus, km x) := by
    have hdisj : Disjoint Bplus Bminus :=
      Finset.disjoint_product.mpr (Or.inr (by simp))
    dsimp only [B]
    rw [sum_filter_pos, Finset.sum_union hdisj]
    dsimp only [Bplus, Bminus]
    rw [Finset.sum_product, Finset.sum_product]
    simp [w]
  rw [← hweights]
  exact hpin d hd B hB (hp_card.trans (card_bound_of_hall_score hd hp_score))
    (hm_card.trans (card_bound_of_hall_score hd hm_score))

end SumnerHallMaster

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R2
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

/-- The cyclic three - part host case for the remaining leaf range. -/
def H1 : Prop :=
  ∀ n, 10 ≤ n → (∀ m, 2 ≤ m → m < n → ∀ {U X : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
    (T : Digraph U) [DecidableRel T.Adj] (H : Digraph X) [DecidableRel H.Adj],
    Fintype.card U = m → IsOrientedTree T → Fintype.card X = 2 * m - 2 → H.IsTournament → Embeds T H) → ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card W = n → IsOrientedTree D → Fintype.card V = 2 * n - 2 → G.IsTournament →
    let k := #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
    n + 4 ≤ 3 * k → (∃ g : V → Fin 3, Function.Surjective g ∧ ∀ x y, g y = g x + 1 → G.Adj x y) → Embeds D G

/-- The unbalanced residual, after the growing band and cyclic cases. -/
def H2 : Prop :=
  ∀ n, 10 ≤ n → (∀ m, 2 ≤ m → m < n → ∀ {U X : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
    (T : Digraph U) [DecidableRel T.Adj] (H : Digraph X) [DecidableRel H.Adj],
    Fintype.card U = m → IsOrientedTree T → Fintype.card X = 2 * m - 2 → H.IsTournament → Embeds T H) → ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card W = n → IsOrientedTree D → Fintype.card V = 2 * n - 2 → G.IsTournament →
    let k := #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
    let o := fun v => #{u | G.Adj v u}
    let d := fun v => #{u | G.Adj u v}
    4 < k → n + 4 ≤ 3 * k → 5 ≤ n - k →
    (¬ ∃ u : Fin 4 ↪ W, (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧
      (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧ ∃ A : Finset W,
      (∀ i, u i ∉ A) ∧ (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
      (∀ y, (∀ i, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
      ∀ x ∈ A, ∀ y, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x) →
    (∀ S P : Finset V, S.card ≤ 1 → Disjoint S P → P.Nonempty → S ∪ P ≠ univ →
      ∃ u ∈ P, ∃ v, v ∉ S ∧ v ∉ P ∧ G.Adj v u) →
    (¬ ∃ t : W, ∃ v : V, ∃ f : W → ℤ, (∀ w, f w = 0 ↔ w = t) ∧
      (∀ x y, D.Adj x y → (x = t → 0 < f y) ∧ (y = t → f x < 0) ∧ (x ≠ t → y ≠ t → f x = f y)) ∧
      ∀ i, (0 < i → #{w | 0 < f w ∧ f w < i} + 2 * #{w | f w = i} ≤ o v + 2 ∧ #{w | 0 < f w ∧ f w ≤ i} ≤ o v) ∧
      (i < 0 → #{w | i < f w ∧ f w < 0} + 2 * #{w | f w = i} ≤ d v + 2 ∧ #{w | i ≤ f w ∧ f w < 0} ≤ d v)) →
    (∃ x, o x + 4 < n ∨ n + 1 < o x) → (¬ ∃ g : V → Fin 3, Function.Surjective g ∧ ∀ x y, g y = g x + 1 → G.Adj x y) →
    (∀ a, 1 ≤ a → a ≤ k → a * (a - 1) < k → ∃ v, min (o v) (d v) < n - 1 - a) → Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1.H2 := by
  classical
  intro cyclic residual n hn ih W _ _ D _ hW hD noheart hk hk3 hcore V _ _ G _ hV hG hstrong _ hsplit hout
  have smaller : ∀ m, 2 ≤ m → m < n → ∀ {U X : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
    (T : Digraph U) [DecidableRel T.Adj] (H : Digraph X) [DecidableRel H.Adj],
    Fintype.card U = m → IsOrientedTree T → Fintype.card X = 2 * m - 2 → H.IsTournament → Embeds T H := by
    intro m hm hmn U X _ _ _ _ T _ H _ hU hT hX hH
    exact ih m hm hmn T hU hT H hX hH
  by_cases hc : ∃ g : V → Fin 3, Function.Surjective g ∧ ∀ x y, g y = g x + 1 → G.Adj x y
  · exact cyclic n hn smaller D G hW hD hV hG hk3 hc
  let k := #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  by_cases band : ∃ a, 1 ≤ a ∧ a ≤ k ∧ a * (a - 1) < k ∧ ∀ v,
      n - 1 - a ≤ #{u | G.Adj v u} ∧ n - 1 - a ≤ #{u | G.Adj u v}
  · obtain ⟨a,ha,hak,hk,hs⟩ := band
    exact SumnerHallMaster.embeds_of_hall_weighted_cutoff (by omega) ha D hW hD G hV hG hs hak (by omega) hk
  apply residual n hn smaller D G hW hD hV hG hk hk3 hcore
  · rintro ⟨u,hu,hA⟩
    exact noheart ⟨u,u.injective,hu,hA⟩
  · exact fun S P hS => hstrong S hS P
  · exact hsplit
  · exact hout
  · exact hc
  · intro a ha hak hka
    by_contra! hh
    apply band
    exact ⟨a, ha, hak, hka, fun v => by have := hh v; omega⟩
end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R2
