import OMAStatements.S_mo_243358
import Mathlib

/-!
For a bipartite graph, a proper edge labeling with no repeated opposite
colors on a four-cycle is equivalent, after refining labels if necessary,
to a partition into nearly induced matchings. A bipartite cut keeps at least
half the edges. Its four-cycle edges form a subgraph in which each edge
still belongs to a four-cycle; the other edges form a four-cycle-free graph.

A locally linear graph (each edge belongs to exactly one triangle) gives
an induced-matching labeling by the third vertex of the triangle. Thus
Mathlib's extremal graph for the Ruzsa–Szemerédi triangle count supplies
three times that count in edges, at exactly the original order; there is
also a singleton-label fallback. This transfers the quantitative Behrend
lower bound to the exact-class convention of the question.
-/

-- Credit: @Deldor14
namespace OMA.R_mo_243358_R1
open SimpleGraph

private def cut {V : Type*} (G : SimpleGraph V) (b : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ b x ≠ b y
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem cut_le {V : Type*} (G : SimpleGraph V) (b : V → Bool) : cut G b ≤ G :=
  fun _ _ h => h.1

private theorem half_cut {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ b : Fin n → Bool, Nat.card G.edgeSet ≤ 2 * Nat.card (cut G b).edgeSet := by
  classical
  let B := Fin n → Bool
  let hit (b : B) (e : Sym2 (Fin n)) : ℕ := if e ∈ (cut G b).edgeSet then 1 else 0
  have oneEdge (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) :
      2 * ∑ b : B, hit b e = Fintype.card B := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := he
      let flip (b : B) : B := Function.update b x (!(b x))
      have invol : Function.Involutive flip := by
        intro b
        funext z
        by_cases hz : z = x
        · subst z; simp [flip]
        · simp [flip, Function.update_of_ne hz]
      let p := invol.toPerm flip
      have same : (∑ b : B, hit (flip b) s(x,y)) = ∑ b : B, hit b s(x,y) :=
        Equiv.sum_comp p (fun b => hit b s(x,y))
      rw [two_mul] 
      calc
        _ = ∑ b : B, (hit (flip b) s(x,y) + hit b s(x,y)) := by
          rw [Finset.sum_add_distrib, same]
        _ = ∑ _ : B, 1 := by
          apply Finset.sum_congr rfl
          intro b _
          simp only [hit, SimpleGraph.mem_edgeSet, cut, hxy, true_and, flip,
            Function.update_self, Function.update_of_ne hxy.ne.symm]
          cases b x <;> cases b y <;> decide
        _ = _ := by simp
  have oneCut (b : B) : (∑ e ∈ G.edgeFinset, hit b e) = Nat.card (cut G b).edgeSet := by
    unfold hit
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← Finset.card_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Set.mem_toFinset]
    exact and_iff_right_of_imp (fun he => SimpleGraph.edgeSet_mono (cut_le G b) he)
  have total : ∑ b : B, 2 * Nat.card (cut G b).edgeSet =
      ∑ _ : B, Nat.card G.edgeSet := by
    simp_rw [← oneCut, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card B := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.mul_sum, oneEdge e (SimpleGraph.mem_edgeFinset.mp he)]
      _ = _ := by simp [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Nat.mul_comm, B]
  by_contra! h
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => h b)).ne total

/-- Refine a labeling with at most n labels to one using all n when there are
at least n objects. Existing separation constraints survive refinement. -/
private theorem refine_labels {E : Type*} [Fintype E] {n : ℕ} (c : E → Fin n)
    (hn : n ≤ Fintype.card E) :
    ∃ d : E → Fin n, Function.Surjective d ∧ ∀ x y, d x = d y → c x = c y := by
  classical
  let R := Set.range c
  let rep (i : R) : E := i.property.choose
  have rep_spec (i : R) : c (rep i) = i.val := i.property.choose_spec
  let S := Finset.univ.image rep
  have small : S.card ≤ n := calc
    _ ≤ Fintype.card R := Finset.card_image_le.trans (by simp)
    _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := Fintype.card_fin n
  obtain ⟨T,inc,_,ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using hn : n ≤ (Finset.univ : Finset E).card)
  let pick (x : E) : T := if hx : x ∈ T then ⟨x,hx⟩ else
    ⟨rep ⟨c x,⟨x,rfl⟩⟩,inc (Finset.mem_image_of_mem rep (Finset.mem_univ _))⟩
  have key (x : E) : c (pick x).val = c x := by
    by_cases hx : x ∈ T
    · simp [pick,hx]
    · simpa only [pick,dif_neg hx] using rep_spec ⟨c x,⟨x,rfl⟩⟩
  let e := T.equivFin.trans (finCongr ht)
  refine ⟨fun x => e (pick x), e.surjective.comp ?_, ?_⟩
  · intro t
    exact ⟨t.val,Subtype.ext (by simp [pick,t.property])⟩
  · intro x y heq
    simpa only [key] using congrArg (fun t : T => c t.val) (e.injective heq)

private def edge {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} (h : G.Adj x y) : G.edgeSet :=
  ⟨s(x,y), h⟩

private def ProperRainbow {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : G.EdgeLabeling (Fin n),
    (∀ e f : G.edgeSet, e ≠ f → c e = c f → ∀ x ∈ e.val, x ∉ f.val) ∧
    ∀ x y z w : Fin n, x ≠ z → y ≠ w →
      ∀ (hxy : G.Adj x y) (_ : G.Adj y z) (hzw : G.Adj z w) (_ : G.Adj w x),
        c (edge hxy) ≠ c (edge hzw)

private def OnFour {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  ∃ z w, x ≠ z ∧ y ≠ w ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x

private theorem onFour_symm {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (h : OnFour G x y) : OnFour G y x := by
  obtain ⟨z,w,hxz,hyw,hyz,hzw,hwx⟩ := h
  exact ⟨w,z,hyw,hxz,hwx.symm,hzw.symm,hyz.symm⟩

private def part {n : ℕ} (G : SimpleGraph (Fin n)) (cycles : Bool) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ (cycles = true ↔ OnFour G x y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.trans ⟨onFour_symm,onFour_symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem part_le {n : ℕ} (G : SimpleGraph (Fin n)) (b : Bool) : part G b ≤ G :=
  fun _ _ h => h.1

private theorem no_four {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ x y, (part G false).Adj x y → ¬ OnFour (part G false) x y := by
  rintro x y h ⟨z,w,hxz,hyw,hyz,hzw,hwx⟩
  exact Bool.false_ne_true (h.2.mpr ⟨z,w,hxz,hyw,hyz.1,hzw.1,hwx.1⟩)

private theorem all_four {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ x y, (part G true).Adj x y → OnFour (part G true) x y := by
  intro x y h
  obtain ⟨z,w,hxz,hyw,hyz,hzw,hwx⟩ := h.2.mp rfl
  refine ⟨z,w,hxz,hyw,⟨hyz,iff_of_true (by rfl) ?_⟩,
    ⟨hzw,iff_of_true (by rfl) ?_⟩,⟨hwx,iff_of_true (by rfl) ?_⟩⟩
  · exact ⟨w,x,hyw,hxz.symm,hzw,hwx,h.1⟩
  · exact ⟨x,y,hxz.symm,hyw.symm,hwx,h.1,hyz⟩
  · exact ⟨y,z,hyw.symm,hxz,h.1,hyz,hzw⟩

private theorem rainbow_mono {n : ℕ} {H G : SimpleGraph (Fin n)} (h : H ≤ G)
    (hc : ProperRainbow G) : ProperRainbow H := by
  obtain ⟨c,proper,rainbow⟩ := hc
  let up (e : H.edgeSet) : G.edgeSet := ⟨e.val, SimpleGraph.edgeSet_mono h e.property⟩
  refine ⟨fun e => c (up e), ?_, ?_⟩
  · intro e f hef heq
    exact proper (up e) (up f) (fun eq => hef (Subtype.ext (congrArg (fun t : G.edgeSet => t.val) eq))) heq
  · intro x y z w hx hy hxy hyz hzw hwx
    exact rainbow x y z w hx hy (h hxy) (h hyz) (h hzw) (h hwx)

private theorem partition_rainbow {n : ℕ} {G : SimpleGraph (Fin n)}
    (c : G.EdgeLabeling (Fin n))
    (h : ∀ e f : G.edgeSet, e ≠ f → c e = c f →
      (∀ v, v ∈ e.val → v ∉ f.val) ∧
      Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ G.Adj xy.1 xy.2} ≤ 1) :
    ProperRainbow G := by
  classical
  refine ⟨c,fun e f a b => (h e f a b).1,?_⟩
  intro x y z w hx hy hxy hyz hzw hwx heq
  have hef : edge hxy ≠ edge hzw := by
    intro eq
    have mem : x ∈ (edge hzw).val := eq ▸ Sym2.mem_mk_left x y
    rcases (Sym2.mem_iff.mp mem) with h' | h'
    · exact hx h'
    · exact hwx.ne h'.symm
  let Cross := {p : Fin n × Fin n // p.1 ∈ (edge hxy).val ∧ p.2 ∈ (edge hzw).val ∧ G.Adj p.1 p.2}
  let a : Cross := ⟨(x,w),Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,hwx.symm⟩
  let b : Cross := ⟨(y,z),Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _,hyz⟩
  have bound : Fintype.card Cross ≤ 1 := by
    classical
    simpa only [Nat.card_eq_fintype_card] using (h _ _ hef heq).2
  have sub : Subsingleton Cross := Fintype.card_le_one_iff_subsingleton.mp bound
  exact hxy.ne (congrArg (fun t : Cross => t.val.1) (sub.elim a b))

private theorem sum_parts {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card G.edgeSet = Nat.card (part G false).edgeSet + Nat.card (part G true).edgeSet := by
  classical
  have hu : (part G false).edgeFinset ∪ (part G true).edgeFinset = G.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_union,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      change (G.Adj x y ∧ (false = true ↔ OnFour G x y)) ∨
        (G.Adj x y ∧ (true = true ↔ OnFour G x y)) ↔ G.Adj x y
      by_cases h : OnFour G x y <;> simp [h]
  have hd : Disjoint (part G false).edgeFinset (part G true).edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h1 h2
      have a : (part G false).Adj x y := SimpleGraph.mem_edgeFinset.mp h1
      have b : (part G true).Adj x y := SimpleGraph.mem_edgeFinset.mp h2
      exact Bool.false_ne_true (a.2.mpr (b.2.mp rfl))
  have card (J : SimpleGraph (Fin n)) : J.edgeFinset.card = Nat.card J.edgeSet := by
    rw [Nat.card_eq_fintype_card]; exact Set.toFinset_card _
  simp only [← card,← hu,Finset.card_union_of_disjoint hd]

private theorem joined {n : ℕ} {G : SimpleGraph (Fin n)} {e : G.edgeSet} {x y : Fin n}
    (hne : x ≠ y) (hx : x ∈ e.val) (hy : y ∈ e.val) : G.Adj x y := by
  have he := (Sym2.mem_and_mem_iff hne).mp ⟨hx,hy⟩
  exact (show s(x,y) ∈ G.edgeSet from he ▸ e.property)

theorem rainbow_partition {n : ℕ} {G : SimpleGraph (Fin n)}
    (b : Fin n → Bool) (hb : ∀ x y, G.Adj x y → b x ≠ b y)
    (hc : ProperRainbow G) (hn : n ≤ Nat.card G.edgeSet) :
    ∃ c : G.EdgeLabeling (Fin n), Function.Surjective c ∧
      ∀ e f : G.edgeSet, e ≠ f → c e = c f → (∀ v ∈ e.val, v ∉ f.val) ∧
        Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ G.Adj xy.1 xy.2} ≤ 1 := by
  classical
  obtain ⟨col,proper,rainbow⟩ := hc
  obtain ⟨c,sur,refines⟩ := refine_labels col (by simpa only [Nat.card_eq_fintype_card] using hn)
  refine ⟨c,sur,?_⟩
  intro e f hef heq
  have ce := refines _ _ heq
  have dis := proper e f hef ce
  refine ⟨dis,?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff]
  rintro ⟨⟨x,y⟩,hx,hy,hxy⟩ ⟨⟨z,w⟩,hz,hw,hzw⟩
  change G.Adj x y at hxy
  change G.Adj z w at hzw
  have same {u v t : Fin n} (hu : G.Adj t u) (hv : G.Adj t v) : b u = b v := by
    have bit : ∀ a i j : Bool, a ≠ i → a ≠ j → i = j := by decide
    exact bit _ _ _ (hb _ _ hu) (hb _ _ hv)
  by_cases hxz : x = z
  · subst z
    have hyw : y = w := by
      by_contra h
      exact hb _ _ (joined h hy hw) (same hxy hzw)
    subst w; rfl
  by_cases hyw : y = w
  · subst w
    exact False.elim (hb _ _ (joined hxz hx hz) (same hxy.symm hzw.symm))
  have h1 := joined hxz hx hz
  have h2 := joined (Ne.symm hyw) hw hy
  have hxe : edge h1 = e := Subtype.ext ((Sym2.mem_and_mem_iff hxz).mp ⟨hx,hz⟩).symm
  have hyf : edge h2 = f := Subtype.ext ((Sym2.mem_and_mem_iff (Ne.symm hyw)).mp ⟨hw,hy⟩).symm
  have hxw : x ≠ w := fun eq => dis x hx (eq ▸ hw)
  have hzy : z ≠ y := fun eq => dis z hz (eq ▸ hy)
  exact False.elim ((rainbow x z w y hxw hzy h1 hzw h2 hxy.symm)
    (by simpa only [hxe,hyf] using ce))

private theorem singleton_graph {n : ℕ} {G : SimpleGraph (Fin n)} (hn : n ≤ Nat.card G.edgeSet) :
    ∃ H : SimpleGraph (Fin n), Nat.card H.edgeSet = n ∧
      ∃ c : H.EdgeLabeling (Fin n), Function.Bijective c := by
  classical
  have hc : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card]; exact Set.toFinset_card _
  obtain ⟨T,ht,hcard⟩ := Finset.exists_subset_card_eq (hc.symm ▸ hn)
  let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))
  have diff : H.edgeSet = (T : Set (Sym2 (Fin n))) := by
    dsimp only [H]
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨And.left,fun he => ⟨he,G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (ht he))⟩⟩
  have cnt : Fintype.card H.edgeSet = n := by
    rw [← Set.toFinset_card]; simpa only [diff,Finset.toFinset_coe] using hcard
  exact ⟨H,(Nat.card_eq_fintype_card.trans cnt),(fun t => Fintype.equivFinOfCardEq cnt t),
    (Fintype.equivFinOfCardEq cnt).bijective⟩

private theorem unique_third {n : ℕ} {G : SimpleGraph (Fin n)} (linear : G.LocallyLinear)
    {a b c d : Fin n} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ad : G.Adj a d) (bd : G.Adj b d) : c = d := by
  classical
  have t : G.IsNClique 3 {a,b,c} := is3Clique_iff.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  have u : G.IsNClique 3 {a,b,d} := is3Clique_iff.mpr ⟨a,b,d,ab,ad,bd,rfl⟩
  have eq : ({a,b,c} : Finset _) = {a,b,d} := by
    by_contra h
    exact ab.ne ((linear.1 t u h) (x := a) (y := b) (by simp) (by simp))
  have mem : c ∈ ({a,b,d} : Finset _) := eq ▸ (by simp : c ∈ ({a,b,c} : Finset _))
  simpa [Ne.symm ac.ne,Ne.symm bc.ne] using mem

theorem opposite_partition {n : ℕ} {G : SimpleGraph (Fin n)}
    (linear : G.LocallyLinear) (hn : n ≤ Nat.card G.edgeSet) :
    ∃ c : G.EdgeLabeling (Fin n), Function.Surjective c ∧
      ∀ e f : G.edgeSet, e ≠ f → c e = c f → (∀ v ∈ e.val, v ∉ f.val) ∧
        Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ G.Adj xy.1 xy.2} ≤ 0 := by
  classical
  have center : ∀ e : G.edgeSet, ∃ t, ∀ x ∈ e.val, G.Adj t x := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab : G.Adj a b := he
      obtain ⟨s,hs,ha,hb⟩ := linear.2 ab
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm ab.ne,hb⟩
      have hcard : ((s.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha,hs.2]
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
      obtain ⟨htb,hta,hts⟩ := (show t ≠ b ∧ t ≠ a ∧ t ∈ s by simpa only [Finset.mem_erase] using ht)
      refine ⟨t,?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hs.1 hts ha hta
      · exact hs.1 hts hb htb
  choose t ht using center
  obtain ⟨col,sur,ref⟩ := refine_labels t (by simpa only [Nat.card_eq_fintype_card] using hn)
  refine ⟨col,sur,?_⟩
  intro e f hef heq
  have teq := ref _ _ heq
  have htf (z) (hz : z ∈ f.val) : G.Adj (t e) z := teq ▸ ht f z hz
  have dis (x) (hx : x ∈ e.val) (hz : x ∈ f.val) : False := by
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,fz⟩ := Sym2.mem_iff_exists.mp hz
    have hy : y ∈ e.val := ey ▸ Sym2.mem_mk_right _ _
    have hz' : z ∈ f.val := fz ▸ Sym2.mem_mk_right _ _
    have xy : G.Adj x y := (show s(x,y) ∈ G.edgeSet from ey ▸ e.property)
    have xz : G.Adj x z := (show s(x,z) ∈ G.edgeSet from fz ▸ f.property)
    have eq := unique_third linear (ht e x hx) (ht e y hy) xy (htf z hz') xz
    exact hef (Subtype.ext (ey.trans (eq ▸ fz.symm)))
  refine ⟨dis,?_⟩
  have empty : IsEmpty {p : Fin n × Fin n // p.1 ∈ e.val ∧ p.2 ∈ f.val ∧ G.Adj p.1 p.2} := by
    constructor
    rintro ⟨⟨x,z⟩,hx,hz,xz⟩
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hx
    have hy : y ∈ e.val := ey ▸ Sym2.mem_mk_right _ _
    have xy : G.Adj x y := (show s(x,y) ∈ G.edgeSet from ey ▸ e.property)
    have eq := unique_third linear (ht e x hx) (ht e y hy) xy (htf z hz) xz
    exact dis z (eq ▸ hy) hz
  simp [Nat.card_eq_zero, empty]

theorem extremal_witness {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : n ≤ Nat.card G.edgeSet) :
    ∃ H : SimpleGraph (Fin n),
      (∃ c : H.EdgeLabeling (Fin n), Function.Surjective c ∧
        ∀ e f : H.edgeSet, e ≠ f → c e = c f → (∀ v ∈ e.val, v ∉ f.val) ∧
          Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ H.Adj xy.1 xy.2} ≤ 0) ∧
      max n (3 * ruzsaSzemerediNumberNat n) ≤ Nat.card H.edgeSet := by
  classical
  obtain ⟨J,inst,ct,lin⟩ := ruzsaSzemerediNumber_spec (α := Fin n)
  have size : Nat.card J.edgeSet = 3 * ruzsaSzemerediNumberNat n := by
    rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
    change J.edgeFinset.card = _
    rw [lin.card_edgeFinset]
    change 3 * _ = 3 * ruzsaSzemerediNumber (Fin n)
    congr 1
  by_cases h : n ≤ Nat.card J.edgeSet
  · exact ⟨J,opposite_partition lin h,max_le h size.ge⟩
  · obtain ⟨H,eq,c,hc⟩ := singleton_graph hn
    refine ⟨H,⟨c,hc.2,fun e f ne same => False.elim (ne (hc.1 same))⟩,?_⟩
    omega

/-- Compare the bipartite four-cycle-free extremal problem with the locally
linear extremum. This branch has no edge-coloring assumption. -/
def H1 : Prop := ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
  (∃ b : Fin n → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
  (∀ x y, G.Adj x y → ¬ ∃ z w, x ≠ z ∧ y ≠ w ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  Nat.card G.edgeSet ≤ C * max n (3 * ruzsaSzemerediNumberNat n)

/-- The remaining bipartite edge-colored hosts have a rainbow rectangle
through every edge and exceed the locally linear construction at the same order. -/
def H2 : Prop := ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
  (∃ b : Fin n → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
  (∃ c : G.EdgeLabeling (Fin n),
    (∀ e f : G.edgeSet, e ≠ f → c e = c f → ∀ x ∈ e.val, x ∉ f.val) ∧
    ∀ x y z w : Fin n, x ≠ z → y ≠ w →
      ∀ (hxy : G.Adj x y) (_ : G.Adj y z) (hzw : G.Adj z w) (_ : G.Adj w x),
        c ⟨s(x,y),hxy⟩ ≠ c ⟨s(z,w),hzw⟩) →
  (∀ x y, G.Adj x y → ∃ z w, x ≠ z ∧ y ≠ w ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  max n (3 * ruzsaSzemerediNumberNat n) < Nat.card G.edgeSet →
  ∃ H : SimpleGraph (Fin n), OMA.S_mo_243358.HasMatchingPartition H 0 ∧
    Nat.card G.edgeSet ≤ C * Nat.card H.edgeSet

theorem main : H1 → H2 → type_of% @OMA.S_mo_243358.main := by
  classical
  rintro ⟨A,M,hA,free⟩ ⟨B,N,hB,covered⟩
  let C := max A B
  have ale : A ≤ C := le_max_left _ _
  have ble : B ≤ C := le_max_right _ _
  have pos : 0 < C := hA.trans_le ale
  refine ⟨4*C,max M N,by positivity,?_⟩
  rintro n hn G ⟨col,sur,hcol⟩
  have enough : n ≤ Nat.card G.edgeSet := by
    simpa only [Fintype.card_fin,Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective col sur
  obtain ⟨J,hJ,hsize⟩ := extremal_witness enough
  obtain ⟨b,hcut⟩ := half_cut G
  let K := cut G b
  let F := part K false
  let R := part K true
  have cutBound : Nat.card G.edgeSet ≤ 2 * Nat.card K.edgeSet := hcut
  have eq : Nat.card K.edgeSet = Nat.card F.edgeSet + Nat.card R.edgeSet := sum_parts K
  have sides (c : Bool) : ∀ x y, (part K c).Adj x y → b x ≠ b y :=
    fun _ _ h => h.1.2
  have hfree := free n (le_trans (le_max_left _ _) hn) F ⟨b,sides false⟩ (no_four K)
  have fJ : Nat.card F.edgeSet ≤ C * Nat.card J.edgeSet := hfree.trans (Nat.mul_le_mul ale hsize)
  by_cases large : Nat.card F.edgeSet < Nat.card R.edgeSet
  · have cutR : Nat.card G.edgeSet ≤ 4 * Nat.card R.edgeSet := by omega
    by_cases bigger : max n (3 * ruzsaSzemerediNumberNat n) < Nat.card R.edgeSet
    · have hR : ProperRainbow R :=
        rainbow_mono ((part_le K true).trans (cut_le G b)) (partition_rainbow col hcol)
      obtain ⟨H,hH,hcnt⟩ := covered n (le_trans (le_max_right _ _) hn) R
        ⟨b,sides true⟩ hR (all_four K) bigger
      refine ⟨H,hH,cutR.trans ?_⟩
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (hcnt.trans (Nat.mul_le_mul_right _ ble))
    · have rJ : Nat.card R.edgeSet ≤ Nat.card J.edgeSet := (le_of_not_gt bigger).trans hsize
      refine ⟨J,hJ,cutR.trans ?_⟩
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (rJ.trans <| Nat.le_mul_of_pos_left _ pos)
  · refine ⟨J,hJ,?_⟩
    have cutF : Nat.card G.edgeSet ≤ 4 * Nat.card F.edgeSet := by omega
    rw [Nat.mul_assoc]
    exact cutF.trans (Nat.mul_le_mul_left 4 fJ)

end OMA.R_mo_243358_R1
