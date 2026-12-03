import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1
import Mathlib

/-!
# Signed cyclic differences and the double-star case

Credit: @pRizz

Rosa's criterion follows by counting the two orientations of every edge.
The double-star labelling places its hubs at b and n, its leaves of the
second hub below b, and the other leaves above b. Increasing edge
differences run through 1,...,n, so signed differences run through every
nonzero residue modulo 2n+1. This removes all double stars from the step
and leaves two degree classes of signed-difference labellings.
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1

open SimpleGraph

private lemma diff_surjective {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hn : G.edgeSet.ncard = n) (e : V ↪ Fin (2*n+1))
    (hi : Function.Injective (fun d : G.Dart => e d.snd - e d.fst)) :
    ∀ δ : Fin (2*n+1), δ ≠ 0 → ∃ d : G.Dart, e d.snd - e d.fst = δ := by
  classical
  let := Fintype.ofFinite V
  let f (d : G.Dart) : {δ : Fin (2*n+1) // δ ≠ 0} :=
    ⟨e d.snd - e d.fst, fun h => d.snd_ne_fst (e.injective (sub_eq_zero.mp h))⟩
  have hfi : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  have h0 : Fintype.card {δ : Fin (2*n+1) // δ = 0} = 1 :=
    Fintype.card_subtype_eq _
  have hc : Fintype.card G.Dart = Fintype.card {δ : Fin (2*n+1) // δ ≠ 0} := by
    have he : G.edgeFinset.card = n := by
      change G.edgeSet.toFinset.card = n
      simpa only [Set.ncard_eq_toFinset_card'] using hn
    rw [G.dart_card_eq_twice_card_edges, he, Fintype.card_subtype_compl (fun δ : Fin (2*n+1) => δ=0),
      Fintype.card_fin, h0]
    omega
  let e' := Fintype.equivOfCardEq hc
  have hs : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv e').mp hfi
  intro δ hδ
  obtain ⟨d, hd⟩ := hs ⟨δ,hδ⟩
  exact ⟨d, congrArg Subtype.val hd⟩

/-- Distinct signed differences suffice for the cyclic edge decomposition. -/
theorem decompose_of_darts {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (e : V ↪ Fin (2*n+1))
    (hi : Function.Injective (fun d : G.Dart => e d.snd - e d.fst))
    (hs : ∀ δ : Fin (2*n+1), δ ≠ 0 → ∃ d : G.Dart, e d.snd-e d.fst=δ) :
    ∃ f : Fin (2*n+1) → (V ↪ Fin (2*n+1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (G.map (f i)).edgeSet (G.map (f j)).edgeSet) ∧
      ⨆ i, G.map (f i) = (⊤ : SimpleGraph (Fin (2*n+1))) := by
  let f (i : Fin (2*n+1)) : V ↪ Fin (2*n+1) :=
    ⟨fun v => e v+i, fun _ _ h => e.injective (add_right_cancel h)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i v
    change e v+i = (e v+0)+i
    simp
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi' hj'
    induction z with
    | _ uv =>
      obtain ⟨u,v⟩ := uv
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at hi' hj'
      obtain ⟨x,y,hxy,hxu,hyv⟩ := hi'
      obtain ⟨a,b,hab,hau,hbv⟩ := hj'
      have hu : e x+i=e a+j := hxu.trans hau.symm
      have hv : e y+i=e b+j := hyv.trans hbv.symm
      have hd : e y-e x = e b-e a := by
        calc
          _ = (e y+i)-(e x+i) := by abel
          _ = (e b+j)-(e a+j) := by rw [hu,hv]
          _ = _ := by abel
      have he := hi (a₁ := ⟨(x,y),hxy⟩) (a₂ := ⟨(a,b),hab⟩) hd
      have hx : x=a := congrArg (fun d : G.Dart => d.fst) he
      rw [hx] at hu
      exact hij (add_left_cancel hu)
  · ext u v
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨i,h⟩
      exact h.ne
    · intro h
      have hδ : v-u ≠ 0 := fun hz => h ((sub_eq_zero.mp hz).symm)
      obtain ⟨d, hd⟩ := hs (v-u) hδ
      let i := u-e d.fst
      refine ⟨i, (SimpleGraph.map_adj _ _ _ _).mpr ⟨d.fst,d.snd,d.adj, ?_,?_⟩⟩
      · change e d.fst + (u-e d.fst) = u
        abel
      · change e d.snd + (u-e d.fst) = v
        calc _ = (e d.snd-e d.fst)+u := by abel
             _ = v := by rw [hd]; abel

theorem decompose {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (hn : G.edgeSet.ncard = n) (e : V ↪ Fin (2*n+1))
    (hi : Function.Injective (fun d : G.Dart => e d.snd-e d.fst)) :
    ∃ f : Fin (2*n+1) → (V ↪ Fin (2*n+1)),
      (∀ i v, f i v = f 0 v+i) ∧
      Pairwise (fun i j => Disjoint (G.map (f i)).edgeSet (G.map (f j)).edgeSet) ∧
      ⨆ i, G.map (f i) = (⊤ : SimpleGraph (Fin (2*n+1))) :=
  decompose_of_darts G n e hi (diff_surjective hn e hi)

private lemma increasing_edge {n b : ℕ} {u v : Fin (n+1)}
    (h : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Adj u v) (hlt : u.val < v.val) :
    (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n) := by
  obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · exact h
  · rcases h with h | h
    · omega
    · have hv := v.isLt
      omega

private lemma increasing_unique {n b : ℕ} {u v x y : Fin (n+1)}
    (huv : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Adj u v) (hxy : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Adj x y)
    (huv' : u.val < v.val) (hxy' : x.val < y.val)
    (hd : v.val-u.val = y.val-x.val) : u=x ∧ v=y := by
  have hv := v.isLt
  have hy := y.isLt
  rcases increasing_edge huv huv' with h1 | h1 <;>
    rcases increasing_edge hxy hxy' with h2 | h2
  · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma pos_diff {n : ℕ} {u v : Fin (n+1)} (h : u.val < v.val) :
    ((Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) v-(Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) u).val = v.val-u.val := by
  have hh : (Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) u ≤ (Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) v := h.le
  exact Fin.sub_val_of_le hh

private lemma neg_diff {n : ℕ} {u v : Fin (n+1)} (h : v.val < u.val) :
    ((Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) v-(Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) u).val = (2*n+1)-u.val+v.val := by
  rw [Fin.val_sub]
  have hu := u.isLt
  exact Nat.mod_eq_of_lt (by change (2*n+1)-u.val+v.val < 2*n+1; omega)

private theorem double_star_diff_injective (n b : ℕ) :
    Function.Injective (fun d : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Dart => (Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d.snd-(Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d.fst) := by
  intro d d' h
  have hv := congrArg Fin.val h
  change ((Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d.snd-(Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d.fst).val =
    ((Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d'.snd-(Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d'.fst).val at hv
  have h1 : d.fst.val ≠ d.snd.val := fun h => d.fst_ne_snd (Fin.ext h)
  have h2 : d'.fst.val ≠ d'.snd.val := fun h => d'.fst_ne_snd (Fin.ext h)
  have hdU := d.fst.isLt
  have hdV := d.snd.isLt
  have hd'U := d'.fst.isLt
  have hd'V := d'.snd.isLt
  rcases lt_or_gt_of_ne h1 with hlt | hgt <;> rcases lt_or_gt_of_ne h2 with hlt' | hgt'
  · rw [pos_diff hlt, pos_diff hlt'] at hv
    obtain ⟨hA,hB⟩ := increasing_unique d.adj d'.adj hlt hlt' hv
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hA hB)
  · rw [pos_diff hlt, neg_diff hgt'] at hv
    omega
  · rw [neg_diff hgt, pos_diff hlt'] at hv
    omega
  · rw [neg_diff hgt, neg_diff hgt'] at hv
    have he : d.fst.val-d.snd.val = d'.fst.val-d'.snd.val := by omega
    obtain ⟨hA,hB⟩ := increasing_unique d.adj.symm d'.adj.symm hgt hgt' he
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hB hA)

private lemma positive_dart {n b ℓ : ℕ} (hb : b ≤ n) (h1 : 1 ≤ ℓ) (hl : ℓ ≤ n) :
    ∃ d : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Dart, d.fst.val < d.snd.val ∧ d.snd.val-d.fst.val = ℓ := by
  by_cases hs : ℓ ≤ n-b
  · let u : Fin (n+1) := ⟨b, by omega⟩
    let v : Fin (n+1) := ⟨b+ℓ, by omega⟩
    have hv : u.val < v.val := by change b<b+ℓ; omega
    have ha : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Adj u v :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hv.ne (congrArg Fin.val h),
        Or.inl (Or.inl ⟨rfl, hv⟩)⟩
    exact ⟨⟨(u,v),ha⟩, hv, by change b+ℓ-b=ℓ; omega⟩
  · let u : Fin (n+1) := ⟨n-ℓ, by omega⟩
    let v : Fin (n+1) := ⟨n, by omega⟩
    have hv : u.val < v.val := by change n-ℓ<n; omega
    have ha : ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).Adj u v :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hv.ne (congrArg Fin.val h),
        Or.inl (Or.inr ⟨by change n-ℓ<b; omega, rfl⟩)⟩
    exact ⟨⟨(u,v),ha⟩, hv, by change n-(n-ℓ)=ℓ; omega⟩

/-- The canonical double stars admit cyclic decompositions. -/
theorem double_star_decompose (n b : ℕ) (hb : b≤n) :
    ∃ f : Fin (2*n+1) → (Fin (n+1) ↪ Fin (2*n+1)),
      (∀ i v, f i v=f 0 v+i) ∧
      Pairwise (fun i j => Disjoint (((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).map (f i)).edgeSet
        (((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).map (f j)).edgeSet) ∧
      ⨆ i, ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))).map (f i) = (⊤ : SimpleGraph (Fin (2*n+1))) := by
  apply decompose_of_darts ((SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n)))) n ((Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega))) (double_star_diff_injective n b)
  intro δ hδ
  have hd0 : δ.val ≠ 0 := fun h => hδ (Fin.ext h)
  have hdlt := δ.isLt
  by_cases hlow : δ.val ≤ n
  · obtain ⟨d,inc,hd⟩ := positive_dart hb (by omega) hlow
    exact ⟨d, Fin.ext ((pos_diff inc).trans hd)⟩
  · obtain ⟨d,inc,hd⟩ := positive_dart (ℓ := (2*n+1)-δ.val) hb (by omega) (by omega)
    refine ⟨d.symm, Fin.ext ?_⟩
    change ((Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d.fst-(Fin.castLEEmb (show n+1 ≤ 2*n+1 by omega)) d.snd).val = δ.val
    rw [neg_diff inc]
    have hu := d.fst.isLt
    have hv := d.snd.isLt
    omega

/-- The cyclic decomposition property is invariant under graph isomorphism. -/
theorem transport {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (n : ℕ) (e : G ≃g H)
    (hex : ∃ f : Fin (2*n+1) → (W ↪ Fin (2*n+1)),
      (∀ i v, f i v=f 0 v+i) ∧
      Pairwise (fun i j => Disjoint (H.map (f i)).edgeSet (H.map (f j)).edgeSet) ∧
      ⨆ i, H.map (f i) = (⊤ : SimpleGraph (Fin (2*n+1)))) :
    ∃ f : Fin (2*n+1) → (V ↪ Fin (2*n+1)),
      (∀ i v, f i v=f 0 v+i) ∧
      Pairwise (fun i j => Disjoint (G.map (f i)).edgeSet (G.map (f j)).edgeSet) ∧
      ⨆ i, G.map (f i) = (⊤ : SimpleGraph (Fin (2*n+1))) := by
  obtain ⟨f, hf, hd, ht⟩ := hex
  let g (i : Fin (2*n+1)) : V ↪ Fin (2*n+1) := e.toEquiv.toEmbedding.trans (f i)
  have hmap (i : Fin (2*n+1)) : G.map (g i) = H.map (f i) := by
    ext u v
    rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
    constructor
    · rintro ⟨x,y,hxy,hx,hy⟩
      exact ⟨e x,e y,e.map_adj_iff.mpr hxy,hx,hy⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      refine ⟨e.symm x,e.symm y,e.symm.map_adj_iff.mpr hxy,?_,?_⟩
      · change f i (e (e.symm x))=u
        simpa using hx
      · change f i (e (e.symm y))=v
        simpa using hy
  refine ⟨g, fun i v => hf i (e v), ?_, ?_⟩
  · intro i j hij
    rw [hmap i, hmap j]
    exact hd hij
  · simpa only [hmap] using ht

/-- Subcubic trees outside the double-star case. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (∃ v, 2 < (T.neighborSet v).ncard) →
    (¬ ∃ c : V, ∀ v, v ≠ c → T.Adj c v) →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    (¬ ∃ b ≤ n, Nonempty (T ≃g (SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n))))) →
    (∀ v, (T.neighborSet v).ncard ≤ 3) →
    ∃ e : V ↪ Fin (2*n+1), Function.Injective (fun d : T.Dart => e d.snd-e d.fst)

/-- Trees with a degree at least four outside the double-star case. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (∃ v, 2 < (T.neighborSet v).ncard) →
    (¬ ∃ c : V, ∀ v, v ≠ c → T.Adj c v) →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    (¬ ∃ b ≤ n, Nonempty (T ≃g (SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n))))) →
    (∃ v, 3 < (T.neighborSet v).ncard) →
    ∃ e : V ↪ Fin (2*n+1), Function.Injective (fun d : T.Dart => e d.snd-e d.fst)

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ T ht hbranch hstar n hn
  classical
  by_cases hdouble : ∃ b ≤ n, Nonempty (T ≃g (SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n))))
  · obtain ⟨b, hb, ⟨e⟩⟩ := hdouble
    exact transport n e (double_star_decompose n b hb)
  · by_cases hc : ∀ v, (T.neighborSet v).ncard ≤ 3
    · obtain ⟨e, he⟩ := h1 T ht hbranch hstar n hn hdouble hc
      exact decompose T n hn e he
    · have hd : ∃ v, 3 < (T.neighborSet v).ncard := by simpa only [not_forall, not_le] using hc
      obtain ⟨e, he⟩ := h2 T ht hbranch hstar n hn hdouble hd
      exact decompose T n hn e he

end OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1
