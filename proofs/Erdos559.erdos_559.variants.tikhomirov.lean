import FormalConjectures.ErdosProblems.«559»

/-! Streamlined proof of Tikhomirov's size-Ramsey lower bound for graphs of maximum degree 3. -/

open Filter Finset Real SimpleGraph
open scoped BigOperators Classical

namespace Erdos559Tikhomirov

noncomputable section

private lemma exists_sparse_choices {J Ω : Type*} [Fintype J] [Fintype Ω] [Nonempty Ω]
    (h r D : ℕ) (hr : r ≤ h) (good : J → Finset Ω) (hgood : ∀ j, (good j).card ≤ D)
    (hm : Fintype.card J * h ^ r * D ^ r < (Fintype.card Ω) ^ r) :
    ∃ a : Fin h → Ω, ∀ j, (univ.filter fun i => a i ∈ good j).card < r := by
  let subsets := (univ : Finset (Fin h)).powersetCard r
  let pairs := (univ : Finset J) ×ˢ subsets
  let assign (j : J) (s : Finset (Fin h)) : Finset (Fin h → Ω) :=
    Fintype.piFinset fun i => if i ∈ s then good j else univ
  let bad := pairs.biUnion fun p => assign p.1 p.2
  have hsub : subsets.card ≤ h ^ r := by simpa [subsets] using Nat.choose_le_pow h r
  have hpairs : pairs.card ≤ Fintype.card J * h ^ r := by
    simpa [pairs, card_product] using Nat.mul_le_mul_left (Fintype.card J) hsub
  have hass (j : J) (s : Finset (Fin h)) (hs : s.card = r) :
      (assign j s).card ≤ D ^ r * (Fintype.card Ω) ^ (h - r) := by
    have hdiff : ((univ : Finset (Fin h)) \ s).card = h - r := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hs]
    rw [Fintype.card_piFinset]
    have hprod : (∏ i : Fin h, (if i ∈ s then good j else univ).card) =
        (good j).card ^ r * (Fintype.card Ω) ^ (h - r) := by
      simpa only [piecewise, apply_ite Finset.card, card_univ, univ_inter, prod_const, hs, hdiff] using
        prod_piecewise (univ : Finset (Fin h)) s (fun _ => (good j).card) (fun _ => Fintype.card Ω)
    rw [hprod]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hgood j) _)
  have hbad : bad.card < (Fintype.card Ω) ^ h := calc
    bad.card ≤ pairs.card * (D ^ r * (Fintype.card Ω) ^ (h - r)) :=
      card_biUnion_le_card_mul _ _ _ fun p hp => hass p.1 p.2 (mem_powersetCard.mp (mem_product.mp hp).2).2
    _ ≤ (Fintype.card J * h ^ r) * (D ^ r * (Fintype.card Ω) ^ (h - r)) := Nat.mul_le_mul_right _ hpairs
    _ = (Fintype.card J * h ^ r * D ^ r) * (Fintype.card Ω) ^ (h - r) := by ac_rfl
    _ < (Fintype.card Ω) ^ r * (Fintype.card Ω) ^ (h - r) :=
        Nat.mul_lt_mul_of_pos_right hm (pow_pos Fintype.card_pos _)
    _ = (Fintype.card Ω) ^ h := by rw [← pow_add, Nat.add_sub_of_le hr]
  obtain ⟨a, ha⟩ : ∃ a : Fin h → Ω, a ∉ bad := by
    by_contra! hall
    have hle : (univ : Finset (Fin h → Ω)).card ≤ bad.card := card_le_card fun a _ => hall a
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hle; omega
  refine ⟨a, fun j => ?_⟩
  by_contra! hlarge
  obtain ⟨s, hss, hs⟩ := exists_subset_card_eq hlarge
  refine ha (mem_biUnion.mpr ⟨(j, s), mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, hs⟩⟩,
    Fintype.mem_piFinset.mpr fun i => ?_⟩)
  split_ifs with hi
  · exact (mem_filter.mp (hss hi)).2
  · exact mem_univ _

private def ParentMap {V : Type*} (G : SimpleGraph V) (v : V) {n : ℕ}
    (parent : Fin n → Fin (n + 1)) :=
  {f : Fin (n + 1) → V // f 0 = v ∧ ∀ i : Fin n, G.Adj (f (parent i)) (f i.succ)}

private instance {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) {n : ℕ}
    (parent : Fin n → Fin (n + 1)) : Fintype (ParentMap G v parent) := by
  unfold ParentMap; infer_instance

private lemma parentMap_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) {n d : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val < i.succ.val) (hd : G.maxDegree ≤ d) :
    Fintype.card (ParentMap G v parent) ≤ d ^ n := by
  have hex (x : V) : Nonempty (G.neighborSet x ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [G.card_neighborSet_eq_degree, Fintype.card_fin]; exact (G.degree_le_maxDegree x).trans hd)
  let choice (x : V) : G.neighborSet x ↪ Fin d := Classical.choice (hex x)
  let code (f : ParentMap G v parent) (i : Fin n) : Fin d :=
    choice (f.1 (parent i)) ⟨f.1 i.succ, f.2.2 i⟩
  have hcode : Function.Injective code := by
    intro f g hfg; apply Subtype.ext; funext i
    suffices same : ∀ k (i : Fin (n + 1)), i.val = k → f.1 i = g.1 i from same i.val i rfl
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i; refine Fin.cases (fun _ => f.2.1.trans g.2.1.symm) (fun j hj => ?_) i
      have he : f.1 (parent j) = g.1 (parent j) := ih _ ((hp j).trans_eq hj) _ rfl
      have htr : ∀ {u w z : V} (h : u = w) (hz : G.Adj w z),
          choice u ⟨z, h.symm ▸ hz⟩ = choice w ⟨z, hz⟩ := by rintro _ _ _ rfl _; rfl
      have hc : choice (f.1 (parent j)) ⟨f.1 j.succ, f.2.2 j⟩ =
          choice (f.1 (parent j)) ⟨g.1 j.succ, he.symm ▸ g.2.2 j⟩ :=
        (congrFun hfg j).trans (htr he (g.2.2 j)).symm
      exact congrArg Subtype.val ((choice _).injective hc)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hcode

private def leafOrder {m : ℕ} (σ : Equiv.Perm (Fin m)) : Fin (m + 1) → Fin (m + 1) :=
  Fin.cases 0 fun i => (σ i).succ

private lemma leafOrder_injective {m : ℕ} (σ : Equiv.Perm (Fin m)) : Function.Injective (leafOrder σ) := by
  intro i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · exact fun _ => rfl
  · intro h; exact absurd (congrArg Fin.val h) (by simp [leafOrder])
  · intro h; exact absurd (congrArg Fin.val h) (by simp [leafOrder])
  · intro h; exact congrArg Fin.succ (σ.injective (Fin.succ_injective _ h))

private def rootedChoices {V Ω : Type*} [Fintype Ω] {n : ℕ}
    (U : Ω → SimpleGraph (Fin (n + 1))) (G : SimpleGraph V) (v : V) : Finset Ω :=
  univ.filter fun σ => ∃ f : (U σ).Copy G, f 0 = v

private lemma mem_rootedChoices {V Ω : Type*} [Fintype Ω] {n : ℕ}
    {U : Ω → SimpleGraph (Fin (n + 1))} {G : SimpleGraph V} {v : V} {σ : Ω} :
    σ ∈ rootedChoices U G v ↔ ∃ f : (U σ).Copy G, f 0 = v := by
  simp only [rootedChoices, mem_filter, mem_univ, true_and]

private lemma card_compatible_components {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {n m d : ℕ} (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val < i.succ.val)
    (leaf : Fin (m + 1) ↪ Fin (n + 1)) (U : Equiv.Perm (Fin m) → SimpleGraph (Fin (n + 1)))
    (htree : ∀ σ i, (U σ).Adj (parent i) i.succ)
    (hpath : ∀ σ (i : Fin m), (U σ).Adj (leaf (leafOrder σ i.castSucc)) (leaf (leafOrder σ i.succ)))
    (hd : G.maxDegree ≤ d) :
    (rootedChoices U G v).card ≤ d ^ (n + m) := by
  let P := ParentMap G v parent
  let good (f : P) : Finset (Equiv.Perm (Fin m)) :=
    if Function.Injective f.1 then
      univ.filter fun σ => ∀ i : Fin m, G.Adj (f.1 (leaf (leafOrder σ i.castSucc))) (f.1 (leaf (leafOrder σ i.succ)))
    else ∅
  let S := rootedChoices U G v
  let emb (σ : S) : (U σ.1).Copy G := Classical.choose (mem_rootedChoices.mp σ.2)
  have hroot (σ : S) : emb σ 0 = v := Classical.choose_spec (mem_rootedChoices.mp σ.2)
  let pref (σ : S) : P := ⟨emb σ, hroot σ, fun i => (emb σ).toHom.map_rel' (htree σ.1 i)⟩
  have hmem (σ : S) : σ.1 ∈ good (pref σ) := by
    have hinj : Function.Injective (pref σ).1 := (emb σ).injective
    simp only [good, if_pos hinj, mem_filter, mem_univ, true_and]
    exact fun i => (emb σ).toHom.map_rel' (hpath σ.1 i)
  let code (σ : S) : Σ f : P, ↥(good f) := ⟨pref σ, ⟨σ.1, hmem σ⟩⟩
  have hi : Function.Injective code := fun _ _ he => Subtype.ext (congrArg (fun z => z.2.1) he)
  have hcount (f : P) : (good f).card ≤ d ^ m := by
    by_cases hf : Function.Injective f.1
    · let e (σ : good f) : ParentMap (n := m) G (f.1 (leaf 0)) Fin.castSucc :=
        ⟨f.1 ∘ leaf ∘ leafOrder σ.1, rfl, by
          have := (mem_filter.mp (by simpa only [good, if_pos hf] using σ.2)).2; exact this⟩
      have he : Function.Injective e := fun σ τ h => Subtype.ext <| Equiv.ext fun i => by
        have := congrArg (fun p : ParentMap (n := m) G (f.1 (leaf 0)) Fin.castSucc => p.1 i.succ) h
        exact Fin.succ_injective _ (leaf.injective (hf this))
      have hc : (good f).card ≤ Fintype.card (ParentMap (n := m) G (f.1 (leaf 0)) Fin.castSucc) := by
        simpa using Fintype.card_le_of_injective e he
      exact hc.trans (parentMap_card G _ Fin.castSucc (fun i => by simp) hd)
    · simp [good, hf]
  calc S.card ≤ Fintype.card (Σ f : P, ↥(good f)) := by simpa using Fintype.card_le_of_injective code hi
    _ = ∑ f : P, (good f).card := by simp [Fintype.card_sigma]
    _ ≤ ∑ _f : P, d ^ m := sum_le_sum fun f _ => hcount f
    _ = Fintype.card P * d ^ m := by simp [Nat.mul_comm]
    _ ≤ d ^ n * d ^ m := Nat.mul_le_mul_right _ (parentMap_card G v parent hp hd)
    _ = d ^ (n + m) := (pow_add _ _ _).symm

private def BallVertex {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) :=
  {w : V // ∃ i : Fin (k + 1), ∃ f : ParentMap (n := i.1) G v Fin.castSucc, f.1 (Fin.last i.1) = w}

private instance {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ) :
    Fintype (BallVertex G v k) := by
  unfold BallVertex; infer_instance

private lemma card_ball {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (k d : ℕ) (hd : 2 ≤ d) (hG : G.maxDegree ≤ d) :
    Fintype.card (BallVertex G v k) ≤ d ^ (k + 1) := by
  let P (i : Fin (k + 1)) := ParentMap (n := i.1) G v Fin.castSucc
  let code (w : BallVertex G v k) : Σ i, P i :=
    ⟨w.2.choose, w.2.choose_spec.choose⟩
  have hcode : Function.Injective code := fun u w he => Subtype.ext <| by
    have := congrArg (fun z : Σ i, P i => z.2.1 (Fin.last z.1.1)) he
    simpa only [code, u.2.choose_spec.choose_spec, w.2.choose_spec.choose_spec] using this
  have hsum : ∀ j, (∑ i ∈ range (j + 1), d ^ i) ≤ d ^ (j + 1) := fun j => by
    induction j with
    | zero => simpa using (show 1 ≤ d by omega)
    | succ j ih =>
      rw [sum_range_succ, pow_succ]
      calc (∑ i ∈ range (j + 1), d ^ i) + d ^ (j + 1) ≤ d ^ (j + 1) * 2 := by omega
        _ ≤ d ^ (j + 1) * d := Nat.mul_le_mul_left _ hd
  calc _ ≤ Fintype.card (Σ i, P i) := Fintype.card_le_of_injective code hcode
    _ = ∑ i, Fintype.card (P i) := Fintype.card_sigma
    _ ≤ ∑ i : Fin (k + 1), d ^ i.1 := sum_le_sum fun i _ => parentMap_card G v Fin.castSucc (fun _ => by simp) hG
    _ ≤ d ^ (k + 1) := by rw [Fin.sum_univ_eq_sum_range]; exact hsum k

private def treeParent {n : ℕ} (i : Fin n) : Fin (n + 1) :=
  ⟨i.1 / 2, by have := Nat.div_le_self i.1 2; omega⟩

private def binaryTree (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (∃ i : Fin n, u = treeParent i ∧ v = i.succ) ∨ (∃ i : Fin n, v = treeParent i ∧ u = i.succ)
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by
    rcases h with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;>
    · have h12 := congrArg Fin.val (h1.symm.trans h2)
      have hdiv := Nat.div_le_self i.1 2; dsimp [treeParent] at h12; omega

private def treeLeaves (k : ℕ) : Fin ((2 ^ k - 1) + 1) ↪ Fin ((2 ^ (k + 1) - 2) + 1) :=
  ⟨fun i => ⟨2 ^ k - 1 + i.1, by
    have : 0 < (2 : ℕ) ^ k := by positivity
    have := i.2; rw [pow_succ]; omega⟩,
   fun _ _ h => Fin.ext <| by have := congrArg Fin.val h; dsimp at this; omega⟩

private def treeWithLeafCycle (k : ℕ) (σ : Equiv.Perm (Fin (2 ^ k - 1))) :
    SimpleGraph (Fin ((2 ^ (k + 1) - 2) + 1)) :=
  binaryTree (2 ^ (k + 1) - 2) ⊔
    (cycleGraph ((2 ^ k - 1) + 1)).map (fun i => treeLeaves k (leafOrder σ i))

private lemma degree_map_emb {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (e : V ↪ W) (x : V)
    [DecidableRel G.Adj] [DecidableRel (G.map e).Adj] :
    (G.map e).degree (e x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have he : (G.map e).neighborFinset (e x) = (G.neighborFinset x).map e := by
    ext y; simp only [mem_neighborFinset, map_adj, Finset.mem_map]
    exact ⟨fun ⟨_, v, huv, hu, hvy⟩ => ⟨v, e.injective hu ▸ huv, hvy⟩,
      fun ⟨v, hv, hvy⟩ => ⟨x, v, hv, rfl, hvy⟩⟩
  rw [he, card_map]

private lemma treeWithLeafCycle_props (k : ℕ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin (2 ^ k - 1))) :
    let U := treeWithLeafCycle k σ
    U.maxDegree ≤ 3 ∧ (∃ v, U.Adj 0 v) ∧ (∀ v, ∃ p : U.Walk 0 v, p.length ≤ k) ∧
      ∃ f g : Fin (2 ^ (k - 1)) ↪ Fin ((2 ^ (k + 1) - 2) + 1),
        Disjoint (Set.range f) (Set.range g) ∧ ∀ j, U.Adj (f j) (g j) := by
  let n := 2 ^ (k + 1) - 2; let m := 2 ^ k - 1
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  have hpow1 : 4 ≤ (2 : ℕ) ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + 1)
  have htree_nb {x y : Fin (n + 1)} (h : (binaryTree n).Adj x y) :
      y.1 = (x.1 - 1) / 2 ∨ y.1 = 2 * x.1 + 1 ∨ y.1 = 2 * x.1 + 2 := by
    rcases h with ⟨i, hi, hj⟩ | ⟨i, hi, hj⟩
    · have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp [treeParent] at *; omega
    · left; have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp [treeParent] at *; omega
  have htree_deg (x : Fin (n + 1)) (c : Finset ℕ) (hc : ∀ y, (binaryTree n).Adj x y → y.1 ∈ c) :
      (binaryTree n).degree x ≤ c.card := by
    rw [← card_neighborFinset_eq_degree, ← card_image_of_injective _ Fin.val_injective]
    exact card_le_card fun _ hy => by
      obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
      exact hc y (((binaryTree n).mem_neighborFinset x y).mp hy')
  refine ⟨?_, ?_, ?_, ?_⟩
  · let f : Fin (m + 1) ↪ Fin (n + 1) := ⟨fun i => treeLeaves k (leafOrder σ i),
      (treeLeaves k).injective.comp (leafOrder_injective σ)⟩
    let C := (cycleGraph (m + 1)).map f
    let eiso : treeWithLeafCycle k σ ≃g (binaryTree n ⊔ C) := ⟨Equiv.refl _, fun {_ _} => Iff.rfl⟩
    rw [eiso.maxDegree_eq]
    refine (binaryTree n ⊔ C).maxDegree_le_of_forall_degree_le 3 fun x => ?_
    have hsup : (binaryTree n ⊔ C).degree x ≤ (binaryTree n).degree x + C.degree x := by
      simp only [← card_neighborFinset_eq_degree, neighborFinset_sup]; exact card_union_le _ _
    by_cases hl : ∃ y, f y = x
    · obtain ⟨y, rfl⟩ := hl
      have h1 : (binaryTree n).degree (f y) ≤ 1 := by
        simpa using htree_deg (f y) {((f y).1 - 1) / 2} fun z hz => by
          have := z.2
          have hx : 2 ^ k - 1 ≤ (f y).1 := by change 2 ^ k - 1 ≤ 2 ^ k - 1 + (leafOrder σ y).1; omega
          have hn1 : n + 1 = 2 * 2 ^ k - 1 := by dsimp [n]; rw [pow_succ]; omega
          rcases htree_nb hz with h | h | h
          · exact mem_singleton.mpr h
          · omega
          · omega
      have h2 : C.degree (f y) ≤ 2 := by
        rw [degree_map_emb]
        have hcyc : ∀ {q : ℕ} (_ : 2 ≤ q) (v : Fin q), (cycleGraph q).degree v ≤ 2 := fun {q} hq v => by
          obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
          rw [cycleGraph_degree_two_le]; exact card_le_two
        exact hcyc (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; dsimp [m]; omega) y
      omega
    · have h2 : C.degree x = 0 := (degree_eq_zero_iff_notMem_support C x).mpr fun ⟨_, hy⟩ =>
        let ⟨u, _, _, hu, _⟩ := (map_adj f _ _ _).mp hy; hl ⟨u, hu⟩
      have h1 : (binaryTree n).degree x ≤ 3 :=
        (htree_deg x {(x.1 - 1) / 2, 2 * x.1 + 1, 2 * x.1 + 2} fun _ hy => by simpa using htree_nb hy).trans card_le_three
      omega
  · have hi : treeParent (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by change 0 / 2 = 0; rfl)
    exact ⟨⟨1, by omega⟩, Or.inl (Or.inl ⟨⟨0, by omega⟩, hi.symm, Fin.ext rfl⟩)⟩
  · have hwalk : ∀ j (v : Fin (n + 1)), v.1 < 2 ^ (j + 1) - 1 → ∃ p : (binaryTree n).Walk 0 v, p.length ≤ j := by
      intro j; induction j with
      | zero => intro v hv; obtain rfl : v = 0 := Fin.ext (by norm_num at hv; omega); exact ⟨.nil, le_rfl⟩
      | succ j ih =>
        intro v hv
        by_cases hz : v = 0
        · subst hz; exact ⟨.nil, Nat.zero_le _⟩
        · have hv0 : 0 < v.1 := Nat.pos_of_ne_zero fun h => hz (Fin.ext h)
          let i : Fin n := ⟨v.1 - 1, by have := v.2; omega⟩
          have hp : (treeParent i).1 < 2 ^ (j + 1) - 1 := by
            have : 0 < (2 : ℕ) ^ (j + 1) := by positivity
            rw [pow_succ] at hv; dsimp [treeParent, i]; omega
          obtain ⟨p, hpl⟩ := ih (treeParent i) hp
          have hadj : (binaryTree n).Adj (treeParent i) v :=
            Or.inl ⟨i, rfl, Fin.ext (by change v.1 = v.1 - 1 + 1; omega)⟩
          exact ⟨p.concat hadj, by rw [Walk.length_concat]; omega⟩
    intro v
    obtain ⟨p, hp⟩ := hwalk k v (by have := v.2; omega)
    exact ⟨p.mapLe le_sup_left, (Walk.length_mapLe le_sup_left p).trans_le hp⟩
  · let M := 2 ^ (k - 1)
    have hM : 0 < M := by positivity
    have h1 : (2 : ℕ) ^ k = M * 2 := by dsimp [M]; rw [← pow_succ, Nat.sub_add_cancel hk]
    have h2 : n + 1 = 4 * M - 1 := by dsimp [n]; rw [pow_succ, h1]; omega
    let f : Fin M ↪ Fin (n + 1) := ⟨fun j => ⟨M - 1 + j.1, by rw [h2]; have := j.2; omega⟩,
      fun _ _ h => Fin.ext <| by have := congrArg Fin.val h; dsimp at this; omega⟩
    let g : Fin M ↪ Fin (n + 1) := ⟨fun j => ⟨2 * (M - 1 + j.1) + 1, by rw [h2]; have := j.2; omega⟩,
      fun _ _ h => Fin.ext <| by have := congrArg Fin.val h; dsimp at this; omega⟩
    refine ⟨f, g, Set.disjoint_left.mpr ?_, fun j => ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, he⟩
      have hval : 2 * (M - 1 + b.1) + 1 = M - 1 + a.1 := congrArg Fin.val he
      have := a.2; omega
    · let i : Fin n := ⟨2 * (M - 1 + j.1), by have := j.2; omega⟩
      exact Or.inl (Or.inl ⟨i, Fin.ext (by change M - 1 + j.1 = (2 * (M - 1 + j.1)) / 2; omega), rfl⟩)

private def BoundedHost (N d : ℕ) := {G : SimpleGraph (Fin N) // G.maxDegree ≤ d}

private instance (N d : ℕ) : Fintype (BoundedHost N d) := by
  unfold BoundedHost; exact Fintype.ofFinite _

private lemma card_boundedHost (N d : ℕ) : Fintype.card (BoundedHost N d) ≤ (N + 1) ^ (d * N) := by
  have ex (G : BoundedHost N d) (v : Fin N) : Nonempty (G.1.neighborSet v ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [G.1.card_neighborSet_eq_degree, Fintype.card_fin]; exact (G.1.degree_le_maxDegree v).trans G.2)
  let slot (G : BoundedHost N d) (v : Fin N) := Classical.choice (ex G v)
  let table (G : BoundedHost N d) (v : Fin N) (j : Fin d) : Option (Fin N) :=
    if hj : ∃ u : G.1.neighborSet v, slot G v u = j then some hj.choose.1 else none
  have adj_iff (G : BoundedHost N d) (v w : Fin N) : G.1.Adj v w ↔ ∃ j, table G v j = some w := by
    refine ⟨fun hw => ?_, fun ⟨j, hj⟩ => ?_⟩
    · let u : G.1.neighborSet v := ⟨w, hw⟩
      have h : ∃ u', slot G v u' = slot G v u := ⟨u, rfl⟩
      exact ⟨slot G v u, by simp only [table, dif_pos h, (slot G v).injective h.choose_spec, u]⟩
    · by_cases h : ∃ u : G.1.neighborSet v, slot G v u = j
      · have he : h.choose.1 = w := by simpa only [table, dif_pos h, Option.some.injEq] using hj
        exact he ▸ h.choose.2
      · simp only [table, dif_neg h] at hj; cases hj
  have htab : Function.Injective table := fun G H h => Subtype.ext <| SimpleGraph.ext <| funext fun v =>
    funext fun w => propext <| by rw [adj_iff G, adj_iff H, h]
  simpa [Fintype.card_fun, Fintype.card_option, ← pow_mul] using Fintype.card_le_of_injective table htab

private lemma reduce_to_test_host {η w : ℕ} {Ω : Type*} (U : Ω → SimpleGraph (Fin (w + 1)))
    (k d : ℕ) (hd : 2 ≤ d) (radius : ∀ σ u, ∃ p : (U σ).Walk 0 u, p.length ≤ k)
    (G : SimpleGraph (Fin η)) (x : Fin η) (hG : G.maxDegree ≤ d) :
    ∃ (J : BoundedHost (d ^ (k + 1)) d) (y : Fin (d ^ (k + 1))),
      ∀ σ, (∃ f : (U σ).Copy G, f 0 = x) → ∃ f : (U σ).Copy J.1, f 0 = y := by
  let B : Set (Fin η) := {v | ∃ i : Fin (k + 1), ∃ f : ParentMap (n := i.1) G x Fin.castSucc, f.1 (Fin.last i.1) = v}
  let _ : Fintype B := (inferInstance : Fintype (BallVertex G x k))
  let H := G.induce B
  have ex : Nonempty (B ↪ Fin (d ^ (k + 1))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact card_ball G x k d hd hG)
  let e := Classical.choice ex
  let H' := H.map e
  let _ : DecidableRel H'.Adj := fun a b => Classical.propDecidable (H'.Adj a b)
  have hH : H.maxDegree ≤ d := (Copy.induce G B).isContained.maxDegree_mono.trans hG
  have hH' : H'.maxDegree ≤ d := H'.maxDegree_le_of_forall_degree_le d fun v => by
    by_cases hv : ∃ w, e w = v
    · obtain ⟨w, rfl⟩ := hv
      rw [degree_map_emb H e w]
      exact (H.degree_le_maxDegree w).trans hH
    · have : H'.degree v = 0 := (degree_eq_zero_iff_notMem_support H' v).mpr fun ⟨_, hw⟩ =>
        let ⟨a, _, _, ha, _⟩ := (map_adj e H _ _).mp hw; hv ⟨a, ha⟩
      omega
  have ball_of_walk {u v : Fin η} (p : G.Walk u v) (hp : p.length ≤ k) (hu : u = x) : v ∈ B :=
    ⟨⟨p.length, by omega⟩, ⟨fun j => p.getVert j.1, p.getVert_zero.trans hu, fun j => p.adj_getVert_succ j.2⟩, p.getVert_length⟩
  refine ⟨⟨H', hH'⟩, e ⟨x, ball_of_walk .nil (Nat.zero_le _) rfl⟩, fun σ ⟨f, hf⟩ => ?_⟩
  let g (u : Fin (w + 1)) : B := ⟨f u, by
    obtain ⟨p, hp⟩ := radius σ u
    exact ball_of_walk (p.map f.toHom) ((Walk.length_map f.toHom p).trans_le hp) hf⟩
  exact ⟨⟨⟨e ∘ g, fun {_ _} h => (map_adj_apply (f := e)).mpr (f.toHom.map_rel' h)⟩,
    e.injective.comp fun _ _ h => f.injective (congrArg Subtype.val h)⟩, congrArg e (Subtype.ext hf)⟩

private def disjointTarget {h w : ℕ} (U : Fin h → SimpleGraph (Fin (w + 1))) :
    SimpleGraph (Fin h × Fin (w + 1)) where
  Adj x y := x.1 = y.1 ∧ (U x.1).Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.1 ▸ h.2.symm⟩
  loopless.irrefl _ h := h.2.ne rfl

private def lowHost {V : Type*} [Fintype V] (H : SimpleGraph V) (d : ℕ) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ H.degree u ≤ d ∧ H.degree v ≤ d
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

private def redHost {V : Type*} [Fintype V] (H : SimpleGraph V) (d : ℕ) (A : Set V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ((d < H.degree u ∨ u ∈ A) ∨ (d < H.degree v ∨ v ∈ A))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

private lemma ramseyHost_exists {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), ∀ R : SimpleGraph (Fin N), R ≤ H → G ⊑ R ∨ G ⊑ (H \ R) := by
  let n := Fintype.card W; let N := (n + n).choose n
  refine ⟨N, ⊤, fun R _ => ?_⟩
  let col (e : Finset (Fin N)) := decide (R.IsClique (e : Set (Fin N)))
  have hGtop : G ⊑ (⊤ : SimpleGraph (Fin n)) :=
    (G.overFinIso rfl).isContained.trans (IsContained.of_le le_top)
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose n n col (univ : Finset (Fin N)) (by simp [N]) with
      ⟨S, _, hs, h⟩ | ⟨S, _, hs, h⟩
  · right
    have hnc : ¬ Rᶜ.CliqueFree n := fun hcf => hcf S ⟨fun x hx y hy hxy => ⟨hxy, fun hadj => by
      have hp := h {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [hxy])
      simp [col, hxy, hadj] at hp⟩, hs⟩
    have htop : (⊤ : SimpleGraph (Fin n)) ⊑ Rᶜ := by
      simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained n).mp hnc
    have hdiff : (⊤ \ R : SimpleGraph (Fin N)) = Rᶜ := by ext; simp [compl_adj]
    exact hdiff ▸ hGtop.trans htop
  · left
    have hnc : ¬ R.CliqueFree n := fun hcf => hcf S ⟨fun x hx y hy hxy => by
      have hp := h {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [hxy])
      simpa [col, hxy] using hp, hs⟩
    exact hGtop.trans (by simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained n).mp hnc)

private lemma red_copy_high_count {V : Type*} [Fintype V] {h w M : ℕ}
    (H : SimpleGraph V) (d : ℕ) (A : Finset V) (U : Fin h → SimpleGraph (Fin (w + 1)))
    (hm : ∀ i, ∃ u v : Fin M ↪ Fin (w + 1), Disjoint (Set.range u) (Set.range v) ∧ ∀ j, (U i).Adj (u j) (v j))
    (f : (disjointTarget U).Copy (redHost H d A)) :
    (h - A.card) * M ≤ (univ.filter fun v => d < H.degree v).card := by
  let B := univ.filter fun i : Fin h => ∃ x : Fin (w + 1), f (i, x) ∈ A
  let C := (univ : Finset (Fin h)) \ B
  let high := univ.filter fun v => d < H.degree v
  have hB : B.card ≤ A.card := by
    let tm (i : B) : A := ⟨f (i.1, (mem_filter.mp i.2).2.choose), (mem_filter.mp i.2).2.choose_spec⟩
    simpa using Fintype.card_le_of_injective tm fun _ _ he =>
      Subtype.ext (congrArg Prod.fst (f.injective (congrArg Subtype.val he)))
  have hC : h - A.card ≤ C.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  choose u v huv hAdj using hm
  have hunt (i : C) (x : Fin (w + 1)) : f (i.1, x) ∉ A := fun hx =>
    (mem_sdiff.mp i.2).2 (mem_filter.mpr ⟨mem_univ _, x, hx⟩)
  let e (i : C) (j : Fin M) := if d < H.degree (f (i.1, u i.1 j)) then u i.1 j else v i.1 j
  have he (i : C) (j : Fin M) : f (i.1, e i j) ∈ high := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hr := (f.toHom.map_rel' (⟨rfl, hAdj i.1 j⟩ : (disjointTarget U).Adj (i.1, u i.1 j) (i.1, v i.1 j))).2
    by_cases hl : d < H.degree (f (i.1, u i.1 j))
    · have hch : e i j = u i.1 j := if_pos hl
      rw [hch]; exact hl
    · have hch : e i j = v i.1 j := if_neg hl
      rw [hch]
      rcases hr with (h | h) | (h | h)
      · exact absurd h hl
      · exact absurd h (hunt i _)
      · exact h
      · exact absurd h (hunt i _)
  have hinj (i : C) : Function.Injective (e i) := fun j j' h => by
    dsimp only [e] at h; split_ifs at h
    · exact (u i.1).injective h
    · exact absurd ⟨j', h.symm⟩ (Set.disjoint_left.mp (huv i.1) ⟨j, rfl⟩)
    · exact absurd ⟨j, h⟩ (Set.disjoint_left.mp (huv i.1) ⟨j', rfl⟩)
    · exact (v i.1).injective h
  let code (p : C × Fin M) : high := ⟨f (p.1.1, e p.1 p.2), he p.1 p.2⟩
  have hc : Function.Injective code := fun ⟨i, j⟩ ⟨i', j'⟩ h => by
    have heq := f.injective (congrArg Subtype.val h)
    obtain rfl : i = i' := Subtype.ext (congrArg Prod.fst heq)
    exact Prod.ext rfl (hinj i (congrArg Prod.snd heq))
  exact (Nat.mul_le_mul_right M hC).trans (by simpa [Fintype.card_prod] using Fintype.card_le_of_injective code hc)

private lemma size_of_sparse {h w d r M t : ℕ} (hhpos : 0 < h)
    (U : Fin h → SimpleGraph (Fin (w + 1)))
    (hroot : ∀ i, ∃ v, (U i).Adj 0 v)
    (hSparse : ∀ (η : ℕ) (H : SimpleGraph (Fin η)) (v : Fin η), H.maxDegree ≤ d → (rootedChoices U H v).card < r)
    (hmatch : ∀ i, ∃ u v : Fin M ↪ Fin (w + 1), Disjoint (Set.range u) (Set.range v) ∧ ∀ j, (U i).Adj (u j) (v j))
    (hroots : 4 * (w + 1) * 2 ^ t * r < h) (hM : 4 * (w + 1) * 2 ^ t < d * M) :
    h * (w + 1) * 2 ^ t ≤ sizeRamsey (disjointTarget U) (disjointTarget U) := by
  let T := disjointTarget U
  let S : Set ℕ := {e | ∃ (η : ℕ) (H : SimpleGraph (Fin η)),
    H.edgeSet.ncard = e ∧ ∀ R, R ≤ H → T ⊑ R ∨ T ⊑ (H \ R)}
  have hS : S.Nonempty := let ⟨η, H, hH⟩ := ramseyHost_exists T; ⟨_, η, H, rfl, hH⟩
  obtain ⟨η, H, hcount, hRamsey⟩ := Nat.sInf_mem hS
  have hEeq : H.edgeFinset.card = sInf S := by rw [← hcount, Set.ncard_eq_toFinset_card']; rfl
  change h * (w + 1) * 2 ^ t ≤ sInf S; by_contra! hL
  have hE : H.edgeFinset.card ≤ h * (w + 1) * 2 ^ t := hEeq ▸ hL.le
  let Q := lowHost H d
  have hQd : Q.maxDegree ≤ d := Q.maxDegree_le_of_forall_degree_le d fun v => by
    by_cases hv : H.degree v ≤ d
    · rw [← card_neighborFinset_eq_degree]
      exact (card_le_card fun _ hw => (H.mem_neighborFinset ..).mpr ((Q.mem_neighborFinset ..).mp hw).1).trans hv
    · have : Q.neighborFinset v = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hw => hv ((Q.mem_neighborFinset ..).mp hw).2.1
      simp [← card_neighborFinset_eq_degree, this]
  let rootSet (i : Fin h) := univ.filter fun v : Fin η => ∃ f : (U i).Copy Q, f 0 = v
  have hsum : (∑ i : Fin h, (rootSet i).card) ≤ 2 * Q.edgeFinset.card * r := by
    let pc (p : Σ i : Fin h, rootSet i) : Σ v : Q.support, rootedChoices U Q v.1 :=
      let hr : ∃ f : (U p.1).Copy Q, f 0 = p.2.1 := by simpa only [rootSet, mem_filter, mem_univ, true_and] using p.2.2
      ⟨⟨p.2.1, let ⟨f, hf⟩ := hr; let ⟨u, hu⟩ := hroot p.1; ⟨f u, hf ▸ f.toHom.map_rel' hu⟩⟩,
       ⟨p.1, mem_rootedChoices.mpr hr⟩⟩
    have hpc : Function.Injective pc := fun ⟨i, p⟩ ⟨j, q⟩ he => by
      obtain rfl : i = j := congrArg (fun z : Σ v : Q.support, rootedChoices U Q v.1 => z.2.1) he
      exact Sigma.ext rfl (heq_of_eq <| Subtype.ext <| congrArg (fun z => z.1.1) he)
    have hsup : Q.support.toFinset.card ≤ 2 * Q.edgeFinset.card := calc
      Q.support.toFinset.card = ∑ _v ∈ Q.support, 1 := by simp
      _ ≤ ∑ v ∈ Q.support, Q.degree v := sum_le_sum fun v hv => (Q.degree_pos_iff_mem_support v).mpr (by simpa using hv)
      _ = 2 * Q.edgeFinset.card := Q.sum_degrees_support_eq_twice_card_edges
    calc (∑ i : Fin h, (rootSet i).card) = Fintype.card (Σ i : Fin h, rootSet i) := by simp [Fintype.card_sigma]
      _ ≤ Fintype.card (Σ v : Q.support, rootedChoices U Q v.1) := Fintype.card_le_of_injective pc hpc
      _ = ∑ v : Q.support, (rootedChoices U Q v.1).card := by simp [Fintype.card_sigma]
      _ ≤ ∑ _v : Q.support, r := sum_le_sum fun v _ => (hSparse η Q v.1 hQd).le
      _ = Fintype.card Q.support * r := by simp [Nat.mul_comm]
      _ ≤ 2 * Q.edgeFinset.card * r := Nat.mul_le_mul_right r (by simpa only [Set.toFinset_card] using hsup)
  obtain ⟨j, hj⟩ : ∃ j : Fin h, h * (rootSet j).card ≤ 2 * Q.edgeFinset.card * r := by
    by_contra! hall
    have hlt : ∑ _i : Fin h, (2 * Q.edgeFinset.card * r) < ∑ i : Fin h, h * (rootSet i).card :=
      sum_lt_sum_of_nonempty ⟨⟨0, hhpos⟩, mem_univ _⟩ fun i _ => hall i
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hlt
    exact absurd hlt (not_lt_of_ge (Nat.mul_le_mul_left h hsum))
  let A := rootSet j; let R := redHost H d A
  have hQE : Q.edgeFinset.card ≤ H.edgeFinset.card := card_le_card (edgeFinset_mono fun _ _ e => e.1)
  have h2A : 2 * A.card < h := Nat.lt_of_mul_lt_mul_left (a := h) <| calc
    h * (2 * A.card) = 2 * (h * A.card) := by ring
    _ ≤ 2 * (2 * Q.edgeFinset.card * r) := Nat.mul_le_mul_left 2 hj
    _ ≤ 2 * (2 * (h * (w + 1) * 2 ^ t) * r) := by gcongr; exact hQE.trans hE
    _ = h * (4 * (w + 1) * 2 ^ t * r) := by ring
    _ < h * h := Nat.mul_lt_mul_of_pos_left hroots hhpos
  have hblue : ¬ T ⊑ (H \ R) := fun hx => by
    have hUsub : U j ⊑ T := ⟨⟨⟨fun x => (j, x), fun {_ _} e => ⟨rfl, e⟩⟩, fun _ _ h => congrArg Prod.snd h⟩⟩
    obtain ⟨f⟩ := hUsub.trans hx
    have hsub : H \ R ≤ Q := fun _ _ hadj => by
      rw [sdiff_adj] at hadj
      exact ⟨hadj.1, not_lt.mp fun h => hadj.2 ⟨hadj.1, Or.inl (Or.inl h)⟩,
        not_lt.mp fun h => hadj.2 ⟨hadj.1, Or.inr (Or.inl h)⟩⟩
    have hf0 : f 0 ∈ A := by
      simp only [A, rootSet, mem_filter, mem_univ, true_and]
      exact ⟨⟨⟨f, fun {_ _} h => hsub (f.toHom.map_rel' h)⟩, f.injective⟩, rfl⟩
    obtain ⟨v, hv⟩ := hroot j
    have he := (sdiff_adj H R _ _).mp (f.toHom.map_rel' hv)
    exact he.2 ⟨he.1, Or.inl (Or.inr hf0)⟩
  have hred : ¬ T ⊑ R := fun ⟨red⟩ => by
    let high := univ.filter fun v : Fin η => d < H.degree v
    have hlow := red_copy_high_count H d A U hmatch red
    have hhi : d * high.card ≤ 2 * H.edgeFinset.card := calc
      d * high.card = ∑ _v ∈ high, d := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ high, H.degree v := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v : Fin η, H.degree v := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have hup : d * (h * M) ≤ 4 * H.edgeFinset.card := calc
      d * (h * M) ≤ d * (2 * ((h - A.card) * M)) := by
        have : h ≤ 2 * (h - A.card) := by omega
        have := Nat.mul_le_mul_right M this; nlinarith
      _ ≤ d * (2 * high.card) := by gcongr
      _ = 2 * (d * high.card) := by ring
      _ ≤ 2 * (2 * H.edgeFinset.card) := Nat.mul_le_mul_left 2 hhi
      _ = 4 * H.edgeFinset.card := by ring
    have hst : 4 * H.edgeFinset.card < d * (h * M) := calc
      4 * H.edgeFinset.card ≤ 4 * (h * (w + 1) * 2 ^ t) := Nat.mul_le_mul_left 4 hE
      _ = h * (4 * (w + 1) * 2 ^ t) := by ring
      _ < h * (d * M) := Nat.mul_lt_mul_of_pos_left hM hhpos
      _ = d * (h * M) := by ring
    omega
  exact (hRamsey R fun _ _ e => e.1).elim hred hblue

set_option maxHeartbeats 800000 in
private lemma finite_family_bound (t : ℕ) (ht : 1 ≤ t) :
    ∃ n : ℕ, t ≤ n ∧ n ≤ 2 ^ (4096 * t * t) ∧
      ∃ G : SimpleGraph (Fin n), G.maxDegree ≤ 3 ∧ n * 2 ^ t ≤ sizeRamsey G G := by
  let k := 100 * t; let b := 1024 * t * t; let h := 2 ^ b
  let w := 2 ^ (k + 1) - 2; let m := 2 ^ k - 1; let d := 2 ^ (8 * t)
  let r := d ^ (k + 2); let N := d ^ (k + 1); let a := 8 * t * (k + 1); let B := 2 ^ (k - 1)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hd2 : 2 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 8 * t)
  have hBpos : 0 < B := by positivity
  have hrpos : 0 < r := by positivity
  have hhpos : 0 < h := by positivity
  have ht2 : t ≤ t * t := by nlinarith
  have hrle : r ≤ h := by
    dsimp only [r, d, h, b, k]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hmargin : Fintype.card (BoundedHost N d × Fin N) * h ^ r * (d ^ (w + m)) ^ r <
      (Fintype.card (Equiv.Perm (Fin m))) ^ r := by
    have hB : 2048 * t ≤ B := calc
      2048 * t ≤ 2048 * 2 ^ t := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := t)).le
      _ = 2 ^ (t + 11) := by rw [pow_add]; norm_num; ac_rfl
      _ ≤ B := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
    have hBt : 2048 * t * t ≤ t * B := by simpa [Nat.mul_comm t B] using Nat.mul_le_mul_right t hB
    have hscale := Nat.mul_le_mul (show 96 * t ≤ k - 1 by dsimp [k]; omega) (show 3 * B ≤ 4 * (B - 1) by omega)
    have hpower : a + 2 + b + 48 * t * B < (k - 1) * (B - 1) := by
      have : 0 < t * B := Nat.mul_pos (by omega) hBpos
      dsimp only [a, b, k] at *; nlinarith only [hBt, ht2, ht, hscale, this]
    have hN : N = 2 ^ a := by simp [N, d, a, pow_mul]
    have hrN : d * N = r := by simp [N, r, pow_succ']
    have har : a ≤ r := (Nat.lt_two_pow_self (n := a)).le.trans <| hN.symm.trans_le <|
      (Nat.le_mul_of_pos_left N (by omega)).trans_eq hrN
    have hNpos : 0 < N := by positivity
    have hNp : N + 1 ≤ 2 ^ (a + 1) := by rw [pow_succ, ← hN]; omega
    have hcount : Fintype.card (BoundedHost N d × Fin N) ≤ 2 ^ ((a + 2) * r) := calc
      Fintype.card (BoundedHost N d × Fin N) = Fintype.card (BoundedHost N d) * N := by simp
      _ ≤ (N + 1) ^ (d * N) * N := Nat.mul_le_mul_right _ (card_boundedHost N d)
      _ ≤ (2 ^ (a + 1)) ^ r * 2 ^ a := by rw [hrN, ← hN]; gcongr
      _ = 2 ^ ((a + 1) * r + a) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((a + 2) * r) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hkB : (2 : ℕ) ^ k = 2 * B := by dsimp [B]; rw [← pow_succ', Nat.sub_add_cancel hk]
    have hwm : w + m ≤ 6 * B := by dsimp [w, m]; rw [pow_succ, hkB]; omega
    have hD : d ^ (w + m) ≤ 2 ^ (48 * t * B) := by
      dsimp only [d]; rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by have := Nat.mul_le_mul_left (8 * t) hwm; nlinarith)
    have hfac : B ^ (B - 1) ≤ m.factorial := by
      have hBm : B ≤ m := by dsimp [m]; omega
      have hF := Nat.factorial_mul_pow_sub_le_factorial hBm
      rw [show m - B = B - 1 by dsimp [m]; omega] at hF
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos B)).trans hF
    calc Fintype.card (BoundedHost N d × Fin N) * h ^ r * (d ^ (w + m)) ^ r
        ≤ 2 ^ ((a + 2) * r) * h ^ r * (2 ^ (48 * t * B)) ^ r :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcount) (Nat.pow_le_pow_left hD _)
      _ = 2 ^ ((a + 2 + b + 48 * t * B) * r) := by
          dsimp only [h]; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ < 2 ^ (((k - 1) * (B - 1)) * r) := Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right hpower hrpos)
      _ = (B ^ (B - 1)) ^ r := by simp [B, pow_mul]
      _ ≤ (Fintype.card (Equiv.Perm (Fin m))) ^ r := by
          simpa only [Fintype.card_perm, Fintype.card_fin] using Nat.pow_le_pow_left hfac r
  let U0 (σ : Equiv.Perm (Fin m)) := treeWithLeafCycle k σ
  have hpath (σ : Equiv.Perm (Fin m)) (i : Fin m) :
      (U0 σ).Adj (treeLeaves k (leafOrder σ i.castSucc)) (treeLeaves k (leafOrder σ i.succ)) := Or.inr <|
    map_adj_apply' (cycleGraph_adj'.mpr <| Or.inr <| by
      rw [Fin.sub_val_of_le (show i.castSucc ≤ i.succ by change i.1 ≤ i.1 + 1; omega)]; simp)
      ((treeLeaves k).injective.ne <| (leafOrder_injective σ).ne fun h => by simpa using congrArg Fin.val h)
  have hgood (j : BoundedHost N d × Fin N) : (rootedChoices U0 j.1.1 j.2).card ≤ d ^ (w + m) :=
    card_compatible_components (n := w) (m := m) j.1.1 j.2 treeParent
      (fun i => Nat.lt_succ_of_le (Nat.div_le_self i.1 2)) (treeLeaves k) U0
      (fun _ i => Or.inl (Or.inl ⟨i, rfl, rfl⟩)) hpath j.1.2
  obtain ⟨φ, hφ⟩ := exists_sparse_choices h r (d ^ (w + m)) hrle (fun j => rootedChoices U0 j.1.1 j.2) hgood hmargin
  let U := U0 ∘ φ
  let T := disjointTarget U
  have hprops (i : Fin h) := treeWithLeafCycle_props k hk (φ i)
  have hSparse : ∀ (η : ℕ) (H : SimpleGraph (Fin η)) (v : Fin η), H.maxDegree ≤ d →
      (rootedChoices U H v).card < r := fun η H v hH => by
    obtain ⟨J, y, hy⟩ := reduce_to_test_host U0 k d hd2 (fun σ => (treeWithLeafCycle_props k hk σ).2.2.1) H v hH
    have hsub : rootedChoices U H v ⊆ univ.filter fun i : Fin h => φ i ∈ rootedChoices U0 J.1 y := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,
        (mem_rootedChoices (U := U0) (v := y)).mpr (hy (φ i) ((mem_rootedChoices (U := U)).mp hi))⟩
    have hlt : (univ.filter fun i : Fin h => φ i ∈ rootedChoices U0 J.1 y).card < r := by
      simpa only using hφ (J, y)
    exact (card_le_card hsub).trans_lt hlt
  have hw : w + 1 ≤ 2 ^ (k + 1) := by
    have : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    dsimp [w]; omega
  have hroots : 4 * (w + 1) * 2 ^ t * r < h := calc
    4 * (w + 1) * 2 ^ t * r ≤ 4 * 2 ^ (k + 1) * 2 ^ t * r := by gcongr
    _ = 2 ^ (2 + (k + 1) + t + 8 * t * (k + 2)) := by simp [r, d, pow_add, pow_mul]
    _ < h := Nat.pow_lt_pow_right (by decide) (by dsimp [b, k]; nlinarith)
  have hM : 4 * (w + 1) * 2 ^ t < d * B := calc
    4 * (w + 1) * 2 ^ t ≤ 4 * 2 ^ (k + 1) * 2 ^ t := by gcongr
    _ = 2 ^ (2 + (k + 1) + t) := by simp [pow_add]
    _ < 2 ^ (8 * t + (k - 1)) := Nat.pow_lt_pow_right (by decide) (by dsimp [k]; omega)
    _ = d * B := by simp [d, B, pow_add]
  have hsize : h * (w + 1) * 2 ^ t ≤ sizeRamsey T T :=
    size_of_sparse hhpos U (fun i => (hprops i).2.1) hSparse (fun i => (hprops i).2.2.2) hroots hM
  let n := h * (w + 1)
  have hncard : Fintype.card (Fin h × Fin (w + 1)) = n := by simp [n]
  let G := T.overFin hncard
  have hG : T ≃g G := T.overFinIso hncard
  have hdegT : T.maxDegree ≤ 3 := T.maxDegree_le_of_forall_degree_le 3 fun x => by
    let code (y : T.neighborSet x) : (U x.1).neighborSet x.2 := ⟨y.1.2, y.2.2⟩
    have hc : Function.Injective code := fun y z he => Subtype.ext <| Prod.ext
      (y.2.1.symm.trans z.2.1) (congrArg Subtype.val he)
    have hcard := Fintype.card_le_of_injective code hc
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree] at hcard
    exact hcard.trans (((U x.1).degree_le_maxDegree x.2).trans (hprops x.1).1)
  have hiso : sizeRamsey T T = sizeRamsey G G := by
    unfold sizeRamsey; congr 1; ext m
    exact ⟨fun ⟨j, H, hm, hH⟩ => ⟨j, H, hm, fun R hR => (hH R hR).imp hG.isContained'.trans hG.isContained'.trans⟩,
      fun ⟨j, H, hm, hH⟩ => ⟨j, H, hm, fun R hR => (hH R hR).imp hG.isContained.trans hG.isContained.trans⟩⟩
  refine ⟨n, ?_, ?_, G, hG.isContained'.maxDegree_mono.trans hdegT, hiso ▸ hsize⟩
  · exact ((Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp [b]; nlinarith))).trans
      (Nat.le_mul_of_pos_right h (Nat.succ_pos w))
  · calc n ≤ h * 2 ^ (k + 1) := Nat.mul_le_mul_left h hw
      _ = 2 ^ (b + (k + 1)) := by simp only [h, pow_add]
      _ ≤ 2 ^ (4096 * t * t) := Nat.pow_le_pow_right (by decide) (by dsimp [b, k]; nlinarith)

end

end Erdos559Tikhomirov

theorem OMA.solution : type_of% @Erdos559.erdos_559.variants.tikhomirov := by
  refine ⟨Real.log 2 / 64, by positivity, 1, by norm_num, Filter.frequently_atTop.mpr fun N => ?_⟩
  let t := N + 1
  obtain ⟨n, htn, hn, G, hdeg, hsize⟩ := Erdos559Tikhomirov.finite_family_bound t (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hlog : Real.log (n : ℝ) ≤ (64 * (t : ℝ)) ^ 2 := by
    have hl := Real.log_le_log hnpos (by exact_mod_cast hn : (n : ℝ) ≤ (2 : ℝ) ^ (4096 * t * t))
    rw [Real.log_pow] at hl; push_cast at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hnn : (0 : ℝ) ≤ 4096 * (t : ℝ) * (t : ℝ) := mul_nonneg (mul_nonneg (by norm_num) ht0) ht0
    nlinarith only [hl, mul_le_mul_of_nonneg_left hlog2 hnn]
  have hroot : √(Real.log (n : ℝ)) ≤ 64 * (t : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) ht0, hlog⟩
  have hexp : Real.exp (Real.log 2 / 64 * √(Real.log (n : ℝ))) ≤ (2 : ℝ) ^ t := by
    have h1 : Real.log 2 / 64 * √(Real.log (n : ℝ)) ≤ (t : ℝ) * Real.log 2 := by
      have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith only [hroot, hpos]
    exact (Real.exp_le_exp.mpr h1).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)])
  have hsize' : (n : ℝ) * (2 : ℝ) ^ t ≤ sizeRamsey G G := by exact_mod_cast hsize
  exact ⟨n, by omega, G, hdeg, by simpa only [one_mul] using (mul_le_mul_of_nonneg_left hexp hnpos.le).trans hsize'⟩
