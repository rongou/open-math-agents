import OMAStatements.S_opg_double_critical_graph_conjecture

/-!
Prescribed colour paths in double-critical graphs, after Kawarabayashi,
Pedersen and Toft, Double-Critical Graphs and Complete Minors (2010).
The two open cases distinguish a tight common neighborhood from uniform surplus.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R3
open SimpleGraph Function OMA.S_opg_double_critical_graph_conjecture
open scoped Classical

section
variable {V : Type} {G : SimpleGraph V} {x y : V} {k : ℕ}

private theorem restore (xy : G.Adj x y) (a : Fin k)
    (f : ↥(({x,y} : Set V)ᶜ) → Option (Fin k))
    (valid : ∀ u v, G.Adj u.val v.val → f u ≠ f v)
    (hx : ∀ u, G.Adj x u.val → f u ≠ some a)
    (hy : ∀ u, G.Adj u.val y → f u ≠ none) : G.Colorable (k+1) := by
  let g := fun z : V => if h : z ∈ ({x,y} : Set V)ᶜ then f ⟨z,h⟩
      else if z = x then some a else none
  have gx : g x = some a := by simp [g]
  have gy : g y = none := by simp [g,xy.ne.symm]
  have gz : ∀ u : ↥(({x,y} : Set V)ᶜ), g u.val = f u := fun u => dif_pos u.property
  have casesV : ∀ z : V, z = x ∨ z = y ∨ ∃ u : ↥(({x,y} : Set V)ᶜ), z = u.val := by
    intro z
    by_cases h : z ∈ ({x,y} : Set V)ᶜ
    · exact .inr (.inr ⟨⟨z,h⟩,rfl⟩)
    simp at h
    exact or_iff_not_imp_left.mpr fun hn => .inl (h hn)
  have proper : ∀ {u v}, G.Adj u v → g u ≠ g v := by
    intro u v e
    rcases casesV u with rfl|rfl|⟨b,rfl⟩ <;> rcases casesV v with rfl|rfl|⟨c,rfl⟩
    · exact (e.ne rfl).elim
    · rw [gx,gy]; simp
    · rw [gx,gz]; exact (hx c e).symm
    · rw [gy,gx]; simp
    · exact (e.ne rfl).elim
    · rw [gy,gz]; exact (hy c e.symm).symm
    · rw [gz,gx]; exact hx b e.symm
    · rw [gz,gy]; exact hy b e
    · rw [gz,gz]; exact valid b c e
  simpa using (Coloring.mk (G := G) g proper).colorable

-- A vertex reached by a prescribed prefix can be shifted to the next
-- colour. The last colour shifts to the fresh colour used at y.
private theorem prescribed (xy : G.Adj x y) (gap : ¬ G.Colorable (k+1))
    (C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k))
    (m : ℕ) (s : Fin (m+1) ↪ Fin k) :
    ∃ p : Fin (m+1) → ↥(({x,y} : Set V)ᶜ), Injective p ∧ (∀ i, C (p i) = s i) ∧
      G.Adj x (p 0).val ∧ G.Adj (p (Fin.last m)).val y ∧
      ∀ i : Fin m, G.Adj (p i.castSucc).val (p i.succ).val := by
  let D := ↥(({x,y} : Set V)ᶜ)
  let L := fun i : ℕ => if h : i ≤ m then some (s ⟨i,Nat.lt_succ_of_le h⟩) else none
  have lab (i : ℕ) (h : i ≤ m) : L i = some (s ⟨i,Nat.lt_succ_of_le h⟩) := dif_pos h
  have eqLab : ∀ i j, i ≤ m+1 → j ≤ m+1 → L i = L j → i = j := by
    intro i j hi hj e
    unfold L at e
    split at e <;> split at e
    · exact congrArg Fin.val (s.injective (Option.some.inj e))
    · contradiction
    · contradiction
    · omega
  let R := fun (i : ℕ) (z : D) => i ≤ m ∧ ∃ p : ℕ → D, p i = z ∧
    G.Adj x (p 0).val ∧ (∀ j ≤ i, some (C (p j)) = L j) ∧
    (∀ j < i, G.Adj (p j).val (p (j+1)).val)
  have col : ∀ i z, R i z → some (C z) = L i := by
    rintro i z ⟨_,p,rfl,_,h,_⟩
    exact h i le_rfl
  have start : ∀ z : D, G.Adj x z.val → C z = s 0 → R 0 z := by
    intro z adj c
    refine ⟨Nat.zero_le _,fun _ => z,rfl,adj,?_,?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      rw [lab _ (Nat.zero_le m),c]
      rfl
    · intro j hj
      omega
  have step : ∀ i z w, R i z → G.Adj z.val w.val → L (i+1) = some (C w) → R (i+1) w := by
    rintro i z w ⟨hi,p,rfl,hx,hc,he⟩ adj next
    have le : i+1 ≤ m := by
      by_contra h
      rw [show L (i+1) = none from dif_neg h] at next
      contradiction
    let q := update p (i+1) w
    have old : ∀ j ≤ i, q j = p j := fun j hj => update_of_ne (by omega) _ _
    have last : q (i+1) = w := update_self _ _ _
    refine ⟨le,q,last,by rw [old 0 (Nat.zero_le _)]; exact hx,?_,?_⟩
    · intro j hj
      by_cases ji : j = i+1
      · subst j; rw [last,next]
      · rw [old j (by omega)]; exact hc _ (by omega)
    · intro j hj
      by_cases ji : j = i
      · subst j; rw [old i le_rfl,last]; exact adj
      · rw [old j (by omega),old (j+1) (by omega)]; exact he _ (by omega)
  suffices last : ∃ z : D, R m z ∧ G.Adj z.val y by
    obtain ⟨z,⟨_,p,rfl,hx,hc,he⟩,hy⟩ := last
    have colors : ∀ i : Fin (m+1), C (p i.val) = s i := by
      intro i
      exact Option.some.inj ((hc _ (Nat.le_of_lt_succ i.isLt)).trans
        (lab _ (Nat.le_of_lt_succ i.isLt)))
    refine ⟨fun i => p i.val,?_,colors,hx,hy,fun i => he i.val i.isLt⟩
    intro i j e
    exact s.injective ((colors i).symm.trans ((congrArg C e).trans (colors j)))
  by_contra miss
  have choice : ∀ z : D, ∃ d : Option (Fin k),
      ((∀ i, ¬ R i z) ∧ d = some (C z)) ∨ (∃ i, R i z ∧ d = L (i+1)) := by
    intro z
    by_cases h : ∃ i, R i z
    · obtain ⟨i,hi⟩ := h
      exact ⟨_,Or.inr ⟨i,hi,rfl⟩⟩
    · exact ⟨_,Or.inl ⟨fun i hi => h ⟨i,hi⟩,rfl⟩⟩
  choose f hf using choice
  apply gap
  apply restore xy (s 0) f
  · intro z w adj e
    have ne : C z ≠ C w := C.valid (induce_adj.mpr adj)
    rcases hf z with ⟨nz,ez⟩|⟨i,ri,ez⟩ <;> rcases hf w with ⟨nw,ew⟩|⟨j,rj,ew⟩
    · exact ne (Option.some.inj (ez.symm.trans (e.trans ew)))
    · exact nz _ (step _ _ _ rj adj.symm (ew.symm.trans (e.symm.trans ez)))
    · exact nw _ (step _ _ _ ri adj (ez.symm.trans (e.trans ew)))
    · have h := eqLab _ _ (Nat.succ_le_succ ri.1) (Nat.succ_le_succ rj.1)
        (ez.symm.trans (e.trans ew))
      have ij : i = j := Nat.succ.inj h
      subst j
      exact ne (Option.some.inj ((col _ _ ri).trans (col _ _ rj).symm))
  · intro z adj e
    rcases hf z with ⟨nz,ez⟩|⟨i,ri,ez⟩
    · exact nz 0 (start z adj (Option.some.inj (ez.symm.trans e)))
    · have h := eqLab (i+1) 0 (Nat.succ_le_succ ri.1) (Nat.zero_le _)
        (ez.symm.trans (e.trans (lab 0 (Nat.zero_le _)).symm))
      omega
  · intro z adj e
    rcases hf z with ⟨_,ez⟩|⟨i,ri,ez⟩
    · rw [ez] at e; contradiction
    · have h := eqLab (i+1) (m+1) (Nat.succ_le_succ ri.1) le_rfl
        (ez.symm.trans (e.trans (show none = L (m+1) from (show L (m+1) = none from dif_neg (Nat.not_succ_le_self m)).symm)))
      exact miss ⟨z,Nat.succ.inj h ▸ ri,adj⟩


private theorem gapOf (chi : G.chromaticNumber = (↑k : ℕ∞) + 2) :
    ¬ G.Colorable (k+1) := by
  intro c
  have h := c.chromaticNumber_le
  rw [chi] at h
  have e : (↑k : ℕ∞) + 2 = ↑(k+2 : ℕ) := by simp
  rw [e] at h
  exact Nat.not_succ_le_self (k+1) (ENat.natCast_le_natCast.mp h)

private theorem edgeColor (dc : IsDoubleCritical G)
    (chi : G.chromaticNumber = (↑k : ℕ∞) + 2) (xy : G.Adj x y) :
    (G.induce ({x,y} : Set V)ᶜ).Colorable k := by
  apply chromaticNumber_le_iff_colorable.mp
  apply (ENat.add_le_add_iff_right (k := 2) (by simp)).mp
  rw [dc.2 x y xy,chi]

-- Every clique on k+1 vertices meets every edge. Its complement is
-- therefore independent and can be coloured using the clique unless
-- there is one more vertex complete to the clique.
private theorem freeLarge [Fintype V] (dc : IsDoubleCritical G)
    (chi : G.chromaticNumber = (↑k : ℕ∞) + 2) (nt : G ≠ ⊤) :
    G.CliqueFree (k+1) := by
  classical
  have meets : ∀ s : Finset V, G.IsClique s → k < s.card →
      ∀ a b, G.Adj a b → a ∈ s ∨ b ∈ s := by
    intro s h size a b adj
    by_contra! no
    obtain ⟨C⟩ := edgeColor dc chi adj
    have away : ∀ z : s, z.val ∈ ({a,b} : Set V)ᶜ := by
      intro z
      simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact fun e => e.elim (fun f => no.1 (f ▸ z.property)) (fun f => no.2 (f ▸ z.property))
    let f := fun z : s => C ⟨z.val,away z⟩
    have inj : Injective f := by
      intro u v e
      by_contra ne
      exact C.valid (induce_adj.mpr (h u.property v.property
        (fun eq => ne (Subtype.ext eq)))) e
    have bnd := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,Fintype.card_fin] at bnd
    exact (Nat.not_le.mpr size) bnd
  intro s hs
  have cl := hs.isClique
  have sz := hs.card_eq
  have touch := meets s cl (by omega)
  have full : ∃ z, z ∉ s ∧ ∀ u ∈ s, G.Adj z u := by
    by_contra! no
    have choice : ∀ z, ∃ u : s, (z ∈ s → z = u.val) ∧ (z ∉ s → ¬ G.Adj z u.val) := by
      intro z
      by_cases hz : z ∈ s
      · exact ⟨⟨z,hz⟩,fun _ => rfl,fun n => (n hz).elim⟩
      obtain ⟨u,hu,nu⟩ := no z hz
      exact ⟨⟨u,hu⟩,fun m => (hz m).elim,fun _ => nu⟩
    choose f hf using choice
    have proper : ∀ {u v}, G.Adj u v → f u ≠ f v := by
      intro u v e eq
      rcases touch u v e with hu|hv
      · have ue := ((hf u).1 hu).trans (congrArg Subtype.val eq)
        by_cases m : v ∈ s
        · exact e.ne (ue.trans ((hf v).1 m).symm)
        · exact (hf v).2 m (ue ▸ e.symm)
      · have ve := ((hf v).1 hv).trans (congrArg Subtype.val eq.symm)
        by_cases m : u ∈ s
        · exact e.ne (((hf u).1 m).trans ve.symm)
        · exact (hf u).2 m (ve ▸ e)
    have c := (Coloring.mk (G := G) f proper).colorable
    rw [Fintype.card_coe,sz] at c
    exact gapOf chi c
  obtain ⟨z,nz,hz⟩ := full
  let T := insert z s
  have tsize : T.card = k+2 := by rw [show T = insert z s from rfl,Finset.card_insert_of_notMem nz,sz]
  have tc : G.IsClique T := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|a' <;> rcases Finset.mem_insert.mp hb with rfl|b'
    · exact (ne rfl).elim
    · exact hz b b'
    · exact (hz _ a').symm
    · exact cl a' b' ne
  have all : ∀ a, a ∈ T := by
    intro a
    by_contra na
    have az : a ≠ z := fun e => na (e.symm ▸ (show z ∈ T from Finset.mem_insert_self _ _))
    obtain ⟨b,hb⟩ := (dc.1.preconnected a z).nonempty_neighborSet_left az
    have adj : G.Adj a b := hb
    have c : G.IsClique (T.erase b) :=
      fun _ hu _ hv => tc (Finset.erase_subset _ _ hu) (Finset.erase_subset _ _ hv)
    have count : k < (T.erase b).card := by rw [Finset.card_erase_eq_ite];split <;> omega
    rcases meets _ c count a b adj with h|h
    · exact na (Finset.erase_subset _ _ h)
    · exact Finset.notMem_erase _ _ h
  apply nt
  apply top_unique
  intro a b e
  exact tc (all a) (all b) e.ne

private theorem structureOf [Fintype V] (dc : IsDoubleCritical G)
    (chi : G.chromaticNumber = (↑k : ℕ∞) + 2) :
    (∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val) := by
  intro x y xy
  have gap := gapOf chi
  constructor
  · obtain ⟨C⟩ := edgeColor dc chi xy
    let one : Fin k → (Fin (0+1) ↪ Fin k) :=
      fun c => ⟨fun _ => c, fun a b _ => Fin.ext (by omega)⟩
    choose p hp using fun c => prescribed xy gap C 0 (one c)
    let f : Fin k → {z : V // G.Adj x z ∧ G.Adj z y} :=
      fun c => ⟨(p c 0).val,(hp c).2.2.1,(hp c).2.2.2.1⟩
    have inj : Injective f := by
      intro c d e
      have v := congrArg Subtype.val e
      have eq : p c 0 = p d 0 := Subtype.ext v
      exact ((hp c).2.1 0).symm.trans ((congrArg C eq).trans ((hp d).2.1 0))
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj
  · intro C m
    choose P hP using prescribed xy gap C m
    refine ⟨P,?_,hP⟩
    intro s t e
    apply Function.Embedding.ext
    intro i
    exact ((hP s).2.1 i).symm.trans ((congrArg (fun p => C (p i)) e).trans ((hP t).2.1 i))

end

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    IsDoubleCritical G → G.chromaticNumber = (↑k : ℕ∞) + 2 → G.CliqueFree (k+1) →
    (∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val) →
    (∃ x y, G.Adj x y ∧ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    IsDoubleCritical G → G.chromaticNumber = (↑k : ℕ∞) + 2 → G.CliqueFree (k+1) →
    (∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val) →
    (∀ x y, G.Adj x y → k < Nat.card {z : V // G.Adj x z ∧ G.Adj z y}) →
    False

theorem main : H1 → H2 → type_of% @OMA.S_opg_double_critical_graph_conjecture.main := by
  intro tight surplus V _ G dc
  by_contra nt
  have edge : ∃ u v, G.Adj u v := by
    by_contra bad
    apply nt
    apply top_unique
    intro u v e
    obtain ⟨w,hw⟩ := (dc.1.preconnected u v).nonempty_neighborSet_left e.ne
    exact (bad ⟨u,w,hw⟩).elim
  obtain ⟨u,v,uv⟩ := edge
  let D := G.induce ({u,v} : Set V)ᶜ
  let k := D.chromaticNumber.toNat
  have coe : (↑k : ℕ∞) = D.chromaticNumber :=
    ENat.natCast_toNat (lt_of_le_of_lt (chromaticNumber_le_card (G := D)) (by simp)).ne
  have chi : G.chromaticNumber = (↑k : ℕ∞) + 2 := by
    rw [coe]
    exact (dc.2 u v uv).symm
  have free := freeLarge dc chi nt
  have paths := structureOf dc chi
  by_cases eq : ∃ x y, G.Adj x y ∧ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k
  · exact tight V G k dc chi free paths eq
  · apply surplus V G k dc chi free paths
    intro x y xy
    exact lt_of_le_of_ne (paths x y xy).1 (fun e => eq ⟨x,y,xy,e.symm⟩)

end OMA.R_opg_double_critical_graph_conjecture_R3
