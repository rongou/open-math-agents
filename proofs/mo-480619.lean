import OMAStatements.S_mo_480619

/-
Crux. There are regressive codes on a club for the tree values and the
parts of each graph supported by earlier conditions.

filtrationCodes {κ μ : Cardinal.{u}} {X T : Type u}
    (hκ : ℵ₀ ≤ κ) (hμ : μ = Order.succ κ) (hpow : (2 : Cardinal.{u}) ^ κ = μ)
    (hT : #T ≤ μ) (A G : Index (Order.succ μ) → Set X) (t : Index (Order.succ μ) → T)
    (hA : ∀ i, #(A i) ≤ κ) (hG : ∀ i, G i ⊆ A i) :
    ∃ r : Index (Order.succ μ) → Index (Order.succ μ),
      (∀ i, (∃ j, j < i) → r i < i) ∧
      ∃ C : Set (Index (Order.succ μ)), IsClub C ∧
        ∀ i j, i ∈ C → j ∈ C → Order.cof (Iio i) = μ → Order.cof (Iio j) = μ →
          r i = r j →
          t i = t j ∧ (G i ∩ (⋃ a : Iio i, A a)) = (G j ∩ (⋃ a : Iio j, A a))
-/

universe u

open Cardinal Set
open OMA.S_mo_480619 (Index Node Tree Condition StationaryLinked)

namespace Mo480619

private theorem mk_index (κ : Cardinal.{u}) : #(Index κ) = κ :=
  Cardinal.mk_ord_toType κ

private theorem mk_iic_index {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (i : Index κ) :
    #(Iic i) < κ := by
  simpa only [mk_index] using
    (Cardinal.mk_Iic_lt i (by rw [mk_index, Ordinal.type_toType]) (by rwa [mk_index]))

private theorem mul_le_infinite {a b c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (ha : a ≤ c) (hb : b ≤ c) : a * b ≤ c := by
  simpa only [mul_eq_self hc] using (mul_le_mul' ha hb)

private theorem strict_bound {I : Type u} [LinearOrder I] {S : Set I}
    (h : #S < Order.cof I) : ∃ b : I, ∀ x ∈ S, x < b := by
  exact not_isCofinal_iff.mp fun hS => h.not_ge (Order.cof_le hS)

private theorem closureClub {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : ℵ₀ < Order.cof I) (hinit : ∀ i : I, #(Iic i) < Order.cof I)
    (f : I → I) : IsClub {i | ∀ a < i, f a < i} := by
  classical
  have aboveLUB {S : Set I} {i a : I} (hi : IsLUB S i) (ha : a < i) :
      ∃ b ∈ S, a < b := by
    by_contra! h
    exact ha.not_ge (hi.2 h)
  refine ⟨?_, ?_⟩
  · intro S hS _ _ i hi a ha
    obtain ⟨b, hbS, hab⟩ := aboveLUB hi ha
    exact (hS hbS a hab).trans_le (hi.1 hbS)
  · intro x
    have step (y : I) : ∃ z : I, y < z ∧ ∀ a ≤ y, f a < z := by
      obtain ⟨z, hz⟩ := strict_bound
        (mk_range_le.trans_lt (hinit y) :
          #(range fun a : Iic y => max y (f a)) < Order.cof I)
      exact ⟨z, (le_max_left y _).trans_lt (hz _ ⟨⟨y, le_rfl⟩, rfl⟩),
        fun a ha => (le_max_right y _).trans_lt (hz _ ⟨⟨a, ha⟩, rfl⟩)⟩
    choose next hn using step
    let g : ℕ → I := Nat.rec x fun _ y => next y
    have hgb : BddAbove (range g) := by
      have hcard : #(range g) ≤ ℵ₀ :=
        le_aleph0_iff_set_countable.mpr (countable_range g)
      obtain ⟨b, hb⟩ := strict_bound (hcard.trans_lt hI)
      exact ⟨b, fun _ hy => (hb _ hy).le⟩
    obtain ⟨sup, hs, hmin⟩ := wellFounded_lt.has_min (upperBounds (range g)) hgb
    have hsup : IsLUB (range g) sup := ⟨hs, fun b hb => le_of_not_gt (hmin b hb)⟩
    refine ⟨sup, ?_, hsup.1 ⟨0, rfl⟩⟩
    intro a ha
    obtain ⟨_, ⟨n, rfl⟩, han⟩ := aboveLUB hsup ha
    exact ((hn (g n)).2 a han.le).trans_le (hsup.1 ⟨n + 1, rfl⟩)

private def SmallSubsets {X : Type u} (κ : Cardinal.{u}) (E : Set X) : Set (Set X) :=
  {s | s ⊆ E ∧ #s ≤ κ}

private theorem mk_smallSubsets {X : Type u} {κ μ : Cardinal.{u}} {E : Set X}
    (hμ : ℵ₀ ≤ μ) (hE : #E ≤ μ) (hpow : μ ^ κ = μ) :
    #(SmallSubsets κ E) ≤ μ := by
  classical
  let F (f : Index κ → Option E) : Set X := Subtype.val '' (Option.some ⁻¹' range f)
  have hsub : SmallSubsets κ E ⊆ range F := by
    intro s hs
    have hsE : s ⊆ E := hs.1
    obtain ⟨e⟩ := (Cardinal.le_def s (Index κ)).mp (hs.2.trans (mk_index κ).ge)
    let v (a : s) : Option E := some ⟨a.1, hsE a.2⟩
    let f : Index κ → Option E := Function.extend e v fun _ => none
    refine ⟨f, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, ⟨i, hi⟩, rfl⟩
      change f i = some y at hi
      by_cases hi' : ∃ a : s, e a = i
      · obtain ⟨a, rfl⟩ := hi'
        rw [show f (e a) = v a from e.injective.extend_apply v _ a] at hi
        have hy : (⟨a.1, hsE a.2⟩ : E) = y := Option.some.inj hi
        exact (congrArg Subtype.val hy) ▸ a.2
      · have hn : f i = none := Function.extend_apply' v _ i hi'
        rw [hn] at hi
        contradiction
    · intro hx
      let a : s := ⟨x, hx⟩
      exact ⟨⟨x, hsE hx⟩, ⟨e a, e.injective.extend_apply v _ a⟩, rfl⟩
  have hopt : #(Option E) ≤ μ := by
    rw [mk_option, ← add_one_eq hμ]
    gcongr
  calc
    #(SmallSubsets κ E) ≤ #(range F) := mk_le_mk_of_subset hsub
    _ ≤ #(Index κ → Option E) := mk_range_le
    _ ≤ μ := by
      simpa only [mk_arrow, lift_id, mk_index, hpow] using
        (power_le_power_right (c := κ) hopt)

private theorem filtrationCodes {κ μ : Cardinal.{u}} {X T : Type u}
    (hκ : ℵ₀ ≤ κ) (hμ : μ = Order.succ κ) (hpow : (2 : Cardinal.{u}) ^ κ = μ)
    (hT : #T ≤ μ) (A G : Index (Order.succ μ) → Set X) (t : Index (Order.succ μ) → T)
    (hA : ∀ i, #(A i) ≤ κ) (hG : ∀ i, G i ⊆ A i) :
    ∃ r : Index (Order.succ μ) → Index (Order.succ μ),
      (∀ i, (∃ j, j < i) → r i < i) ∧
      ∃ C : Set (Index (Order.succ μ)), IsClub C ∧
        ∀ i j, i ∈ C → j ∈ C → Order.cof (Iio i) = μ → Order.cof (Iio j) = μ →
          r i = r j →
          t i = t j ∧ (G i ∩ (⋃ a : Iio i, A a)) = (G j ∩ (⋃ a : Iio j, A a)) := by
  classical
  let ν := Order.succ μ
  let I := Index ν
  have hκμ : κ < μ := hμ ▸ Order.lt_succ κ
  have hμν : μ < ν := Order.lt_succ μ
  have hωμ := hκ.trans hκμ.le
  have hων := hωμ.trans hμν.le
  have hcof : Order.cof I = ν := by
    change Order.cof ν.ord.ToType = ν
    rw [Ordinal.cof_toType, (Cardinal.isRegular_succ hωμ).cof_ord]
  let _ : Nonempty I := Cardinal.nonempty_ord_toType (aleph0_pos.trans_le hων).ne'
  let _ : OrderBot I := WellFoundedLT.toOrderBot I
  have hpower : μ ^ κ = μ := by
    rw [← hpow, ← power_mul, mul_eq_self hκ]
  let E (i : I) : Set X := ⋃ a : Iio i, A a
  let lower (i : I) : Set X := G i ∩ E i
  let Codes (i : I) := T × SmallSubsets κ (E i)
  have hE (i : I) : #(E i) ≤ μ := by
    have hsub : Iio i ⊆ Iic i := Iio_subset_Iic_self
    have hinit : #(Iio i) ≤ μ :=
      Order.le_of_lt_succ ((mk_le_mk_of_subset hsub).trans_lt (mk_iic_index hων i))
    exact (mk_iUnion_le (fun a : Iio i => A a)).trans
      (mul_le_infinite hωμ hinit (ciSup_le' fun a : Iio i => (hA a).trans hκμ.le))
  have hCodes (i : I) : #(Codes i) ≤ μ := by
    change #(T × SmallSubsets κ (E i)) ≤ μ
    simp only [mk_prod, lift_id]
    exact mul_le_infinite hωμ hT (mk_smallSubsets hωμ (hE i) hpower)
  obtain ⟨encode⟩ : Nonempty ((Σ i : I, Codes i) ↪ I) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_index, mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans (mul_le_infinite hων (mk_index ν).le
      ((ciSup_le' hCodes).trans hμν.le))
  have hrow (i : I) : ∃ b : I, ∀ c : Codes i, encode ⟨i, c⟩ < b := by
    let f (c : Codes i) : I := encode ⟨i, c⟩
    have hsize : #(range f) < Order.cof I := by
      rw [hcof]
      exact mk_range_le.trans_lt ((hCodes i).trans_lt hμν)
    obtain ⟨b, hb⟩ := strict_bound hsize
    exact ⟨b, fun c => hb (f c) ⟨c, rfl⟩⟩
  choose bound hbound using hrow
  let C : Set I := {i | ∀ a < i, bound a < i}
  have hC : IsClub C := by
    apply closureClub _ _ bound
    · rw [hcof]
      exact hωμ.trans_lt hμν
    · intro i
      rw [hcof]
      exact mk_iic_index hων i
  have hLower (i : I) : #(lower i) ≤ κ :=
    (mk_le_mk_of_subset (fun _ hx => hG i hx.1 : lower i ⊆ A i)).trans (hA i)
  have hcut (i : I) (hi : Order.cof (Iio i) = μ) :
      ∃ b : I, b < i ∧ lower i ⊆ E b := by
    have hearlier (x : lower i) : ∃ a : Iio i, (x : X) ∈ A a :=
      mem_iUnion.mp x.2.2
    choose earlier he using hearlier
    have hsize : #(range earlier) < Order.cof (Iio i) := by
      rw [hi]
      exact mk_range_le.trans_lt ((hLower i).trans_lt hκμ)
    obtain ⟨b, hb⟩ := strict_bound hsize
    refine ⟨b, b.2, ?_⟩
    intro x hx
    have hlt := hb (earlier ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
    exact mem_iUnion.mpr ⟨⟨earlier ⟨x, hx⟩, hlt⟩, he ⟨x, hx⟩⟩
  choose cut hcutLt hcutSub using hcut
  let code (i : I) (hi : Order.cof (Iio i) = μ) : Σ b : I, Codes b :=
    ⟨cut i hi, t i, ⟨lower i, hcutSub i hi, hLower i⟩⟩
  let r (i : I) : I := if hi : i ∈ C ∧ Order.cof (Iio i) = μ then encode (code i hi.2) else ⊥
  have hr (i : I) (hi : i ∈ C) (hci : Order.cof (Iio i) = μ) :
      r i = encode (code i hci) := dif_pos ⟨hi, hci⟩
  refine ⟨r, ?_, C, hC, ?_⟩
  · intro i hpositive
    by_cases hi : i ∈ C ∧ Order.cof (Iio i) = μ
    · rw [hr i hi.1 hi.2]
      exact (hbound _ _).trans (hi.1 _ (hcutLt i hi.2))
    · rw [show r i = ⊥ from dif_neg hi]
      obtain ⟨j, hj⟩ := hpositive
      exact bot_le.trans_lt hj
  · intro i j hi hj hci hcj heq
    rw [hr i hi hci, hr j hj hcj] at heq
    exact Prod.mk.inj (congrArg (fun c : Σ b : I, Codes b => (c.2.1, c.2.2.1))
      (encode.injective heq))

private theorem tree_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #(Tree κ) ≤ (2 : Cardinal.{u}) ^ κ := by
  let μ := Order.succ κ
  have hκμ : κ < μ := Order.lt_succ κ
  have hpow : μ ≤ (2 : Cardinal.{u}) ^ κ := Order.succ_le_of_lt (Cardinal.cantor κ)
  have hf (i : Index μ) : #(Tree.lastLevel ⁻¹' {i}) ≤ (2 : Cardinal.{u}) ^ κ := by
    let E : Set (Node κ) := Iic i ×ˢ (univ : Set (Index κ))
    have hE : #E ≤ κ := by
      change #((Iic i) ×ˢ (univ : Set (Index κ))) ≤ κ
      rw [mk_setProd, mk_univ, mk_index]
      exact mul_le_infinite hκ (Order.le_of_lt_succ (mk_iic_index (hκ.trans hκμ.le) i)) le_rfl
    have hEE : #(E ×ˢ E) ≤ κ := by
      rw [mk_setProd]
      exact mul_le_infinite hκ hE hE
    let enc (s : (Tree.lastLevel ⁻¹' {i} : Set (Tree κ))) :
        (𝒫 E : Set (Set (Node κ))) × (𝒫 (E ×ˢ E) : Set (Set (Node κ × Node κ))) := by
      have hi : s.1.lastLevel = i := s.2
      have hnode (x : Node κ) (hx : x ∈ s.1.nodes) : x ∈ E :=
        ⟨show x.1 ≤ i from hi ▸ s.1.levels x hx, mem_univ _⟩
      exact (⟨s.1.nodes, hnode⟩,
        ⟨s.1.below, fun _ h => ⟨hnode _ (s.1.below_levels h).1,
          hnode _ (s.1.below_levels h).2.1⟩⟩)
    have hinj : Function.Injective enc := by
      intro s t hst
      apply Subtype.ext
      have hs : s.1.lastLevel = i := s.2
      have ht : t.1.lastLevel = i := t.2
      have hlevel := hs.trans ht.symm
      have hnodes := congrArg (fun e => e.1.val) hst
      have hbelow := congrArg (fun e => e.2.val) hst
      change s.1.nodes = t.1.nodes at hnodes
      change s.1.below = t.1.below at hbelow
      rcases s with ⟨⟨ls, ns, bs, hs₁, hs₂, hs₃, hs₄, hs₅⟩, _⟩
      rcases t with ⟨⟨lt, nt, bt, ht₁, ht₂, ht₃, ht₄, ht₅⟩, _⟩
      change ls = lt at hlevel
      change ns = nt at hnodes
      change bs = bt at hbelow
      cases hlevel
      cases hnodes
      cases hbelow
      rfl
    refine (mk_le_of_injective hinj).trans ?_
    simp only [mk_prod, lift_id, mk_powerset]
    exact mul_le_infinite (hκ.trans (Cardinal.cantor κ).le)
      (power_le_power_left two_ne_zero hE) (power_le_power_left two_ne_zero hEE)
  refine (mk_le_mk_mul_of_mk_preimage_le (Tree.lastLevel : Tree κ → Index μ) hf).trans ?_
  exact mul_le_infinite (hκ.trans (Cardinal.cantor κ).le) ((mk_index μ).le.trans hpow) le_rfl

private theorem compatible {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {p q : Condition κ lam} (ht : p.tree = q.tree)
    (ha : ∀ ⦃δ i j⦄, i ∈ p.labels δ → j ∈ q.labels δ → i = j) :
    ∃ s : Condition κ lam, s ≤ p ∧ s ≤ q := by
  classical
  let f : PFun (Index lam) (Index κ) :=
    fun δ => if δ ∈ p.labels.Dom then p.labels δ else q.labels δ
  have hf (δ : Index lam) (i : Index κ) :
      i ∈ f δ ↔ i ∈ p.labels δ ∨ i ∈ q.labels δ := by
    by_cases h : δ ∈ p.labels.Dom
    · simp only [f, if_pos h]
      refine ⟨Or.inl, ?_⟩
      rintro (hi | hi)
      · exact hi
      obtain ⟨j, hj⟩ := (PFun.mem_dom _ _).mp h
      exact ha hj hi ▸ hj
    · simp only [f, if_neg h]
      refine ⟨Or.inr, ?_⟩
      rintro (hi | hi)
      · exact (h ((PFun.mem_dom _ _).mpr ⟨i, hi⟩)).elim
      · exact hi
  have hdom : f.Dom = p.labels.Dom ∪ q.labels.Dom := by
    ext δ
    simp only [mem_union, PFun.mem_dom, hf, exists_or]
  have hsize : #f.Dom = κ := by
    rw [hdom]
    apply le_antisymm
    · exact (mk_union_le _ _).trans (by rw [p.dom_card, q.dom_card, add_eq_self hκ])
    · calc
        κ = #p.labels.Dom := p.dom_card.symm
        _ ≤ #(p.labels.Dom ∪ q.labels.Dom : Set (Index lam)) :=
          mk_le_mk_of_subset subset_union_left
  have hran : f.ran = p.tree.top := by
    have heq : f.ran = p.labels.ran ∪ q.labels.ran := by
      ext i
      simp only [PFun.ran, mem_ofPred_eq, mem_union, hf, exists_or]
    rw [heq, p.ran_eq_top, q.ran_eq_top, ← ht, union_self]
  let s : Condition κ lam := ⟨p.tree, f, hsize, hran⟩
  have hle (v : Condition κ lam) (hv : v.tree = p.tree)
      (hmem : ∀ ⦃δ i⦄, i ∈ v.labels δ → i ∈ f δ) : s ≤ v := by
    change v.tree.IsInitialSegment p.tree ∧ v.labels.Dom ⊆ f.Dom ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hv]
      exact ⟨le_rfl, fun x => ⟨fun h => ⟨h, p.tree.levels x h⟩, And.left⟩,
        fun x y => ⟨fun h => ⟨h, p.tree.levels x (p.tree.below_levels h).1,
          p.tree.levels y (p.tree.below_levels h).2.1⟩, And.left⟩⟩
    · intro δ hδ
      obtain ⟨i, hi⟩ := (PFun.mem_dom _ _).mp hδ
      exact (PFun.mem_dom _ _).mpr ⟨i, hmem hi⟩
    · intro δ i j hi hj
      have hh : v.tree.lastLevel = s.tree.lastLevel := congrArg Tree.lastLevel hv
      rw [if_pos hh]
      exact Part.mem_unique (hmem hi) hj
  exact ⟨s, hle p rfl (fun {δ i} h => (hf δ i).mpr (Or.inl h)),
    hle q ht.symm (fun {δ i} h => (hf δ i).mpr (Or.inr h))⟩

private theorem linked {κ μ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hμ : μ = Order.succ κ) (hpow : (2 : Cardinal.{u}) ^ κ = μ) :
    StationaryLinked μ (Condition κ lam) := by
  intro p
  let I := Index (Order.succ μ)
  let A (i : I) := (p i).labels.Dom ×ˢ (univ : Set (Index κ))
  let G (i : I) := (p i).labels.graph
  have hA (i : I) : #(A i) ≤ κ := by
    change #((p i).labels.Dom ×ˢ (univ : Set (Index κ))) ≤ κ
    rw [mk_setProd, (p i).dom_card, mk_univ, mk_index, mul_eq_self hκ]
  have hG (i : I) : G i ⊆ A i := fun x hx =>
    ⟨(PFun.mem_dom _ _).mpr ⟨x.2, hx⟩, mem_univ _⟩
  obtain ⟨r, hr, C, hC, hcodes⟩ :=
    filtrationCodes hκ hμ hpow ((tree_card hκ).trans hpow.le) A G (fun i => (p i).tree) hA hG
  refine ⟨r, hr, C, hC, ?_⟩
  intro i j hi hj hci hcj hr'
  obtain ⟨ht, hs⟩ := hcodes i j hi hj hci hcj hr'
  apply compatible hκ ht
  have agree {a b : I} (hab : a < b)
      (heq : G a ∩ (⋃ k : Iio a, A k) = G b ∩ (⋃ k : Iio b, A k))
      {δ : Index lam} {x y : Index κ} (hx : x ∈ (p a).labels δ) (hy : y ∈ (p b).labels δ) :
      x = y := by
    have hpair : (δ, y) ∈ G b ∩ (⋃ k : Iio b, A k) :=
      ⟨hy, mem_iUnion.mpr ⟨⟨a, hab⟩, ⟨(PFun.mem_dom _ _).mpr ⟨x, hx⟩, mem_univ _⟩⟩⟩
    rw [← heq] at hpair
    exact Part.mem_unique hx hpair.1
  intro δ x y hx hy
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact agree hij hs hx hy
  · exact Part.mem_unique hx hy
  · exact (agree hji hs.symm hy hx).symm

end Mo480619

theorem OMA.solution : type_of% @OMA.S_mo_480619.main := by
  intro α lam _ hpow _ _
  exact Mo480619.linked (aleph0_le_aleph α) (succ_aleph α).symm hpow
