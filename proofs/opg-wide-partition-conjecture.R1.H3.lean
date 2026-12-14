import OMAReductions.R_opg_wide_partition_conjecture_R1

-- Step opg-wide-partition-conjecture.R1.H3: hypothesis H3 of reduction opg-wide-partition-conjecture.R1
-- Credit: @zepedroc
-- Two sizes: Chow, Fan, Goemans and Vondrák (2003), Theorem 3; three sizes: Allsop, Kotlar and Wanless, arXiv:2511.10548.

/-!
The block allocations follow Allsop, Kotlar and Wanless, arXiv:2511.10548.
Hall's marriage theorem refines the row, column and symbol blocks into individual labels.
-/

open OMA.S_opg_wide_partition_conjecture
open Finset
open scoped BigOperators Classical

namespace WidePart

private noncomputable def degree {E A : Type} [Fintype E] (f : E → A) (a : A) : ℕ :=
  (univ.filter fun e => f e = a).card

private theorem card_filter_endpoints {E A : Type} [Fintype E] (f : E → A) (S : Finset A) :
    (univ.filter fun e => f e ∈ S).card = ∑ a ∈ S, degree f a := by
  classical
  exact (sum_card_fiberwise_eq_card_filter univ S f).symm

private theorem sum_degree {E A : Type} [Fintype E] [Fintype A] (f : E → A) :
    (∑ a, degree f a) = Fintype.card E := by
  classical
  rw [← card_filter_endpoints]
  simp

private theorem removed_degree {E A : Type} [Fintype E] (f : E → A)
    (Q : Finset E) (e : A → E) (he : ∀ a, f (e a) = a)
    (hQ : ∀ x, x ∈ Q ↔ ∃ a, e a = x) (a : A) :
    degree (fun x : {x : E // x ∉ Q} => f x.val) a = degree f a - 1 := by
  classical
  have hEq : ((univ.filter fun x => f x = a).erase (e a) : Finset E) =
      univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [mem_erase, mem_filter, mem_univ, true_and, hQ, not_exists]
    constructor
    · rintro ⟨hne, ha⟩
      refine ⟨fun b hb => hne ?_, ha⟩
      have hab : b = a := (he b).symm.trans ((congrArg f hb).trans ha)
      subst b
      exact hb.symm
    · rintro ⟨hn, ha⟩
      exact ⟨fun h => hn a h.symm, ha⟩
  let S : Finset {x : E // x ∉ Q} := univ.filter fun x => f x.val = a
  have himage : S.image Subtype.val = univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [S, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, hy, ha, rfl⟩
      exact ⟨hy, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨x, hx, ha, rfl⟩
  change S.card = degree f a - 1
  rw [← card_image_of_injective S Subtype.val_injective, himage, ← hEq, card_erase_of_mem]
  · rfl
  · exact mem_filter.mpr ⟨mem_univ _, he a⟩

-- A regular bipartite multigraph has a perfect matching by Hall's theorem.
-- Removing one chosen edge per vertex reduces the common degree by one.
private theorem regularColor {E A B : Type} [Fintype E] [Fintype A] [Fintype B]
    (l : E → A) (r : E → B) (d : ℕ)
    (hl : ∀ a, degree l a = d) (hr : ∀ b, degree r b = d) :
    ∃ c : E → Fin d, Function.Injective (fun e => (l e, c e)) ∧
      Function.Injective (fun e => (r e, c e)) := by
  classical
  induction d generalizing E with
  | zero =>
    have hcard : Fintype.card E = 0 := by rw [← sum_degree l]; simp [hl]
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  | succ d ih =>
    let rel (a : A) (b : B) : Prop := ∃ e, l e = a ∧ r e = b
    have hHall (S : Finset A) :
        S.card ≤ (univ.filter fun b => ∃ a ∈ S, rel a b).card := by
      let N : Finset B := univ.filter fun b => ∃ a ∈ S, rel a b
      have hsub : (univ.filter fun e => l e ∈ S) ⊆ (univ.filter fun e => r e ∈ N) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and, N] at he ⊢
        exact ⟨l e, he, e, rfl, rfl⟩
      have hcards := card_le_card hsub
      rw [card_filter_endpoints l S, card_filter_endpoints r N] at hcards
      simp only [hl, hr, sum_const, smul_eq_mul] at hcards
      exact Nat.le_of_mul_le_mul_right hcards (by omega)
    obtain ⟨g, hg, heg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hHall
    have hL : Fintype.card E = Fintype.card A * (d + 1) := by
      rw [← sum_degree l]; simp [hl]
    have hR : Fintype.card E = Fintype.card B * (d + 1) := by
      rw [← sum_degree r]; simp [hr]
    have hAB : Fintype.card A = Fintype.card B :=
      Nat.eq_of_mul_eq_mul_right (by omega) (hL.symm.trans hR)
    have hgs := hg.surjective_of_finite (Fintype.equivOfCardEq hAB)
    let eqv := Equiv.ofBijective g ⟨hg, hgs⟩
    choose edge hleft hright using heg
    let Q : Finset E := univ.image edge
    have hQ (e : E) : e ∈ Q ↔ ∃ a, edge a = e := by simp [Q]
    let edge' (b : B) := edge (eqv.symm b)
    have hright' (b : B) : r (edge' b) = b := by
      exact (hright (eqv.symm b)).trans (eqv.apply_symm_apply b)
    have hQ' (e : E) : e ∈ Q ↔ ∃ b, edge' b = e := by
      rw [hQ]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨eqv a, by simp [edge']⟩
      · rintro ⟨b, hb⟩
        exact ⟨eqv.symm b, hb⟩
    obtain ⟨c, hcL, hcR⟩ := ih
      (fun e : {e : E // e ∉ Q} => l e.val) (fun e : {e : E // e ∉ Q} => r e.val)
      (fun a => by rw [removed_degree l Q edge hleft hQ, hl]; omega)
      (fun b => by rw [removed_degree r Q edge' hright' hQ', hr]; omega)
    let color (e : E) : Fin (d + 1) := if he : e ∈ Q then 0 else (c ⟨e, he⟩).succ
    have hinj {D : Type} (f : E → D) (ed : D → E)
        (hf : ∀ a, f (ed a) = a)
        (hmem : ∀ x, x ∈ Q ↔ ∃ a, ed a = x)
        (hc : Function.Injective (fun e : {e : E // e ∉ Q} => (f e.val, c e))) :
        Function.Injective (fun e => (f e, color e)) := by
      intro x y heq
      obtain ⟨hxy, hcol⟩ := Prod.mk.inj heq
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
      · obtain ⟨a, rfl⟩ := (hmem x).mp hx
        obtain ⟨b, rfl⟩ := (hmem y).mp hy
        simpa [hf] using congrArg ed (show a = b by simpa [hf] using hxy)
      · have hv := congrArg Fin.val hcol
        simp [color, hx, hy] at hv
      · simp [color, hx, hy] at hcol
      · have hcc : c ⟨x, hx⟩ = c ⟨y, hy⟩ := Fin.succ_injective _ (by simpa [color, hx, hy] using hcol)
        exact congrArg Subtype.val (hc (Prod.ext hxy hcc))
    exact ⟨color, hinj l edge hleft hQ hcL, hinj r edge' hright' hQ' hcR⟩

private theorem degree_eq_card {E A : Type} [Fintype E] (f : E → A) (a : A) :
    degree f a = Nat.card {e // f e = a} := by
  simp [degree, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem degree_equiv {E D A : Type} [Fintype E] [Fintype D]
    (e : D ≃ E) (f : E → A) (a : A) : degree (f ∘ e) a = degree f a := by
  rw [degree_eq_card, degree_eq_card]
  exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

private theorem degree_fst {U : Type} [Fintype U] (d : ℕ) (u : U) :
    degree (Prod.fst : U × Fin d → U) u = d := by
  rw [degree_eq_card]
  let e : {p : U × Fin d // p.1 = u} ≃ Fin d :=
    { toFun := fun p => p.val.2
      invFun := fun k => ⟨(u, k), rfl⟩
      left_inv := fun ⟨⟨a, k⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
      right_inv := fun _ => rfl }
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr e

private theorem extend_perm {E U : Type} [Fintype E] [Fintype U] (l r : E ↪ U) :
    ∃ p : Equiv.Perm U, ∀ e, p (l e) = r e := by
  classical
  let el := Equiv.ofInjective l l.injective
  let er := Equiv.ofInjective r r.injective
  have hc : Fintype.card ((Set.range l)ᶜ : Set U) =
      Fintype.card ((Set.range r)ᶜ : Set U) := by
    change Fintype.card {x : U // x ∉ Set.range l} = Fintype.card {x : U // x ∉ Set.range r}
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      ← Fintype.card_congr el, ← Fintype.card_congr er]
  let eqc := Fintype.equivOfCardEq hc
  let p := (Equiv.Set.sumCompl (Set.range l)).symm.trans
    ((Equiv.sumCongr (el.symm.trans er) eqc).trans (Equiv.Set.sumCompl (Set.range r)))
  refine ⟨p, fun e => ?_⟩
  change p ((Equiv.Set.sumCompl (Set.range l)) (Sum.inl (el e))) = r e
  simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  simp [er]

private noncomputable def pack {E A : Type} [Fintype E] (f : E → A) (p : A → ℕ) (d : ℕ)
    (h : ∀ a, degree f a ≤ p a * d) : E ↪ (Σ a, Fin (p a)) × Fin d := by
  classical
  let enc (a : A) : {e // f e = a} ↪ Fin (p a) × Fin d :=
    ((Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by rw [← Nat.card_eq_fintype_card, ← degree_eq_card]; exact h a))).trans finProdFinEquiv.symm.toEmbedding
  exact ((Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    ((Function.Embedding.refl A).sigmaMap enc)).trans
    (Equiv.sigmaProdDistrib (fun a => Fin (p a)) (Fin d)).symm.toEmbedding

private theorem color_bound {E A : Type} [Fintype E] {p : A → ℕ} {d : ℕ}
    (f : E → A) (c : E → Fin d) (label : E → Σ a, Fin (p a))
    (hlabel : ∀ e, (label e).1 = f e)
    (hinj : Function.Injective (fun e => (label e, c e))) (a : A) (k : Fin d) :
    degree (fun e => (f e,c e)) (a,k) ≤ p a := by
  classical
  rw [degree_eq_card, Nat.card_eq_fintype_card, ← Fintype.card_fin (p a)]
  let X := {e : E // (f e,c e) = (a,k)}
  let eq (e : X) : (label e.val).1 = a := (hlabel _).trans (congrArg Prod.fst e.property)
  let val (e : X) : Fin (p a) := Fin.cast (congrArg p (eq e)) (label e.val).2
  have castPair (x : Σ i, Fin (p i)) (j : A) (hx : x.1 = j) :
      x = ⟨j, Fin.cast (congrArg p hx) x.2⟩ := by
    rcases x with ⟨i,u⟩
    change i = j at hx
    subst j
    rfl
  have H (e : X) : label e.val = ⟨a, val e⟩ := castPair _ _ (eq e)
  apply Fintype.card_le_of_injective val
  intro e e' he
  apply Subtype.ext
  apply hinj
  exact Prod.ext ((H e).trans ((congrArg (Sigma.mk a) he).trans (H e').symm))
    ((congrArg Prod.snd e.property).trans (congrArg Prod.snd e'.property).symm)

-- Split each vertex into copies with degree at most d, then complete the two
-- sets of d incident slots to a bijection. Each color uses a copy at most once.
private theorem balancedColor {E A B : Type} [Fintype E] [Fintype A] [Fintype B]
    (l : E → A) (r : E → B) (p : A → ℕ) (q : B → ℕ) (d : ℕ)
    (hl : ∀ a, degree l a ≤ p a * d) (hr : ∀ b, degree r b ≤ q b * d) :
    ∃ c : E → Fin d, (∀ a k, degree (fun e => (l e, c e)) (a,k) ≤ p a) ∧
      (∀ b k, degree (fun e => (r e, c e)) (b,k) ≤ q b) := by
  classical
  let U := (Σ a, Fin (p a)) ⊕ (Σ b, Fin (q b))
  let left : E ↪ U × Fin d := (pack l p d hl).trans
    (Function.Embedding.prodMap ⟨Sum.inl, Sum.inl_injective⟩ (Function.Embedding.refl _))
  let right : E ↪ U × Fin d := (pack r q d hr).trans
    (Function.Embedding.prodMap ⟨Sum.inr, Sum.inr_injective⟩ (Function.Embedding.refl _))
  obtain ⟨π, hπ⟩ := extend_perm left right
  obtain ⟨C, hCleft, hCright⟩ := regularColor (Prod.fst : U × Fin d → U) (Prod.fst ∘ π) d
    (degree_fst d) (fun u => (degree_equiv π Prod.fst u).trans (degree_fst d u))
  refine ⟨C ∘ left, ?_, ?_⟩
  · apply color_bound l (C ∘ left) (fun e => (pack l p d hl e).1) (fun _ => rfl)
    intro e e' he
    apply left.injective
    apply hCleft
    have hg := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    refine Prod.ext ?_ hc
    exact congrArg (Sum.inl : (Σ a, Fin (p a)) → U) hg
  · apply color_bound r (C ∘ left) (fun e => (pack r q d hr e).1) (fun _ => rfl)
    intro e e' he
    apply left.injective
    apply hCright
    have hg := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    refine Prod.ext ?_ hc
    simp only [Function.comp_apply, hπ]
    exact congrArg (Sum.inr : (Σ b, Fin (q b)) → U) hg

-- Refine one class into individual labels, balancing both sets of incidences at once.
private theorem detach {E I A B : Type} [Fintype E] [Fintype I] [Fintype A] [Fintype B]
    (f : E → I) (l : E → A) (r : E → B) (size : I → ℕ)
    (p : I → A → ℕ) (q : I → B → ℕ)
    (hl : ∀ i a, degree (fun e => (f e, l e)) (i,a) ≤ size i * p i a)
    (hr : ∀ i b, degree (fun e => (f e, r e)) (i,b) ≤ size i * q i b) :
    ∃ F : E → Σ i, Fin (size i), (∀ e, (F e).1 = f e) ∧
      (∀ i a, degree (fun e => (F e, l e)) (i,a) ≤ p i.1 a) ∧
      (∀ i b, degree (fun e => (F e, r e)) (i,b) ≤ q i.1 b) := by
  classical
  have restrictDegree {D : Type} (g : E → D) (i : I) (a : D) :
      degree (fun x : {e // f e = i} => g x.val) a = degree (fun e => (f e,g e)) (i,a) := by
    rw [degree_eq_card, degree_eq_card]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.val.val, Prod.ext x.val.property x.property⟩
        invFun := fun x => ⟨⟨x.val, congrArg Prod.fst x.property⟩, congrArg Prod.snd x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have H (i : I) := balancedColor (fun x : {e // f e = i} => l x.val)
    (fun x : {e // f e = i} => r x.val) (p i) (q i) (size i)
    (fun a => by rw [restrictDegree, mul_comm]; exact hl i a)
    (fun b => by rw [restrictDegree, mul_comm]; exact hr i b)
  choose c hcL hcR using H
  let F (e : E) : Σ i, Fin (size i) := ⟨f e, c (f e) ⟨e, rfl⟩⟩
  have afterDegree {D : Type} (g : E → D) (i : I) (k : Fin (size i)) (a : D) :
      degree (fun e => (F e,g e)) (⟨i,k⟩,a) =
        degree (fun x : {e // f e = i} => (g x.val, c i x)) (a,k) := by
    rw [degree_eq_card, degree_eq_card]
    let makeLocal (x : {e // (F e,g e) = (⟨i,k⟩,a)}) :
        {y : {e // f e = i} // (g y.val, c i y) = (a,k)} := by
      rcases x with ⟨e, h⟩
      have hf : F e = ⟨i,k⟩ := congrArg Prod.fst h
      have hg : g e = a := congrArg Prod.snd h
      have hi : f e = i := congrArg Sigma.fst hf
      subst i
      exact ⟨⟨e,rfl⟩, Prod.ext hg (eq_of_heq (Sigma.mk.inj hf).2)⟩
    let makeGlobal (x : {y : {e // f e = i} // (g y.val, c i y) = (a,k)}) :
        {e // (F e,g e) = (⟨i,k⟩,a)} := by
      rcases x with ⟨⟨e,he⟩,h⟩
      subst i
      exact ⟨e, Prod.ext (congrArg (Sigma.mk (f e)) (congrArg Prod.snd h)) (congrArg Prod.fst h)⟩
    have hf (x) : (makeLocal x).val.val = x.val := by
      rcases x with ⟨e,h⟩
      have hi : f e = i := congrArg (fun x : (Σ i, Fin (size i)) × D => x.1.1) h
      subst i
      rfl
    have ht (x) : (makeGlobal x).val = x.val.val := by
      rcases x with ⟨⟨e,he⟩,h⟩
      subst i
      rfl
    exact Nat.card_congr
      { toFun := makeLocal, invFun := makeGlobal
        left_inv := fun x => Subtype.ext ((ht (makeLocal x)).trans (hf x))
        right_inv := fun x => Subtype.ext (Subtype.ext ((hf (makeGlobal x)).trans (ht x))) }
  refine ⟨F, fun _ => rfl, ?_, ?_⟩
  · rintro ⟨i,k⟩ a
    rw [afterDegree]
    exact hcL i a k
  · rintro ⟨i,k⟩ b
    rw [afterDegree]
    exact hcR i b k

private theorem degree_swap {E A B : Type} [Fintype E] (f : E → A) (g : E → B)
    (a : A) (b : B) : degree (fun e => (f e,g e)) (a,b) = degree (fun e => (g e,f e)) (b,a) := by
  unfold degree
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, and_comm]

private theorem inj_of_degree_le_one {E A : Type} [Fintype E] (f : E → A)
    (h : ∀ a, degree f a ≤ 1) : Function.Injective f := by
  intro e e' he
  have hf : Nat.card {x // f x = f e'} ≤ 1 := (degree_eq_card _ _).symm.trans_le (h _)
  have := Finite.card_le_one_iff_subsingleton.mp hf
  exact congrArg Subtype.val (Subsingleton.elim (⟨e, he⟩ : {x // f x = f e'}) ⟨e', rfl⟩)

private def Allocates {I : Type} [Fintype I] [LE I] (e b : I → ℕ)
    (z : I → I → I → ℕ) : Prop :=
  (∀ i j, (∑ k, z i j k) = if j ≤ i then e i * b j else 0) ∧
  (∀ i k, (∑ j, z i j k) = if k ≤ i then e i * b k else 0) ∧
  (∀ j k, (∑ i, z i j k) ≤ b j * b k)

private theorem allocationFill {I : Type} [Fintype I] [LE I] (e b : I → ℕ)
    (z : I → I → I → ℕ) (hz : Allocates e b z) :
    let R := Σ i, Fin (e i)
    let C := Σ j, Fin (b j)
    let X := {x : R × C // x.1.snd.val < e x.1.fst ∧ x.2.fst ≤ x.1.fst}
    ∃ T : X → C, (∀ x, (T x).1 ≤ x.val.1.1) ∧
      (∀ x y, x.val.1 = y.val.1 → T x = T y → x = y) ∧
      (∀ x y, x.val.2 = y.val.2 → T x = T y → x = y) := by
  classical
  rcases hz with ⟨hzRC, hzRS, hzCS⟩
  let R := Σ i, Fin (e i)
  let C := Σ j, Fin (b j)
  let X := {x : R × C // x.1.snd.val < e x.1.fst ∧ x.2.fst ≤ x.1.fst}
  change ∃ T : X → C, (∀ x, (T x).1 ≤ x.val.1.1) ∧
      (∀ x y, x.val.1 = y.val.1 → T x = T y → x = y) ∧
      (∀ x y, x.val.2 = y.val.2 → T x = T y → x = y)
  let E := Σ i : I, Σ j : I, Σ k : I, Fin (z i j k)
  let i₀ (x : E) := x.1
  let j₀ (x : E) := x.2.1
  let k₀ (x : E) := x.2.2.1
  have dRC (i j : I) : degree (fun x => (i₀ x,j₀ x)) (i,j) = ∑ k, z i j k := by
    rw [degree_eq_card]
    let eqv : {x : E // (i₀ x,j₀ x) = (i,j)} ≃ Σ k, Fin (z i j k) :=
      { toFun := by
          rintro ⟨⟨u,v,k,x⟩, h⟩
          change (u,v) = (i,j) at h
          have hu := congrArg Prod.fst h
          have hv := congrArg Prod.snd h
          dsimp at hu hv
          subst u
          subst v
          exact ⟨k,x⟩
        invFun := fun ⟨k,x⟩ => ⟨⟨i,j,k,x⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨u,v,k,x⟩, h⟩
          change (u,v) = (i,j) at h
          have hu := congrArg Prod.fst h
          have hv := congrArg Prod.snd h
          dsimp at hu hv
          subst u
          subst v
          rfl
        right_inv := by rintro ⟨_,_⟩; rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  have dRS (i k : I) : degree (fun x => (i₀ x,k₀ x)) (i,k) = ∑ j, z i j k := by
    rw [degree_eq_card]
    let eqv : {x : E // (i₀ x,k₀ x) = (i,k)} ≃ Σ j, Fin (z i j k) :=
      { toFun := by
          rintro ⟨⟨u,j,v,x⟩, h⟩
          change (u,v) = (i,k) at h
          have hu := congrArg Prod.fst h
          have hv := congrArg Prod.snd h
          dsimp at hu hv
          subst u
          subst v
          exact ⟨j,x⟩
        invFun := fun ⟨j,x⟩ => ⟨⟨i,j,k,x⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨u,j,v,x⟩, h⟩
          change (u,v) = (i,k) at h
          have hu := congrArg Prod.fst h
          have hv := congrArg Prod.snd h
          dsimp at hu hv
          subst u
          subst v
          rfl
        right_inv := by rintro ⟨_,_⟩; rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  have dCS (j k : I) : degree (fun x => (j₀ x,k₀ x)) (j,k) = ∑ i, z i j k := by
    rw [degree_eq_card]
    let eqv : {x : E // (j₀ x,k₀ x) = (j,k)} ≃ Σ i, Fin (z i j k) :=
      { toFun := by
          rintro ⟨⟨i,u,v,x⟩, h⟩
          change (u,v) = (j,k) at h
          have hu := congrArg Prod.fst h
          have hv := congrArg Prod.snd h
          dsimp at hu hv
          subst u
          subst v
          exact ⟨i,x⟩
        invFun := fun ⟨i,x⟩ => ⟨⟨i,j,k,x⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨i,u,v,x⟩, h⟩
          change (u,v) = (j,k) at h
          have hu := congrArg Prod.fst h
          have hv := congrArg Prod.snd h
          dsimp at hu hv
          subst u
          subst v
          rfl
        right_inv := by rintro ⟨_,_⟩; rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  let quota (i j : I) := if j ≤ i then b j else 0
  have hRC (i j : I) : degree (fun x => (i₀ x,j₀ x)) (i,j) = e i * quota i j := by
    rw [dRC, hzRC]; by_cases h : j ≤ i <;> simp [quota,h]
  have hRS (i k : I) : degree (fun x => (i₀ x,k₀ x)) (i,k) = e i * quota i k := by
    rw [dRS, hzRS]; by_cases h : k ≤ i <;> simp [quota,h]
  obtain ⟨r, hr, hrC, hrS⟩ := detach i₀ j₀ k₀ e quota quota
    (fun i j => (hRC i j).le) (fun i k => (hRS i k).le)
  obtain ⟨c, hc, hcR, hcS⟩ := detach j₀ r k₀ b (fun j u => if j ≤ u.1 then 1 else 0) (fun _ k => b k)
    (fun j u => by rw [degree_swap]; simpa [quota, mul_ite] using hrC u j)
    (fun j k => (dCS j k).trans_le (hzCS j k))
  obtain ⟨s, hs, hsR, hsC⟩ := detach k₀ r c b (fun _ _ => 1) (fun _ _ => 1)
    (fun k u => by
      rw [degree_swap, mul_one]
      exact (hrS u k).trans (by dsimp [quota]; split <;> omega))
    (fun k v => by rw [degree_swap,mul_one]; exact hcS v k)
  have hcfit (x : E) : (c x).1 ≤ (r x).1 := by
    by_contra hn
    have H := hcR (c x) (r x)
    simp [hn] at H
    have Hp : 0 < degree (fun x => (c x, r x)) (c x,r x) :=
      card_pos.mpr ⟨x, by simp⟩
    omega
  have hsfit (x : E) : (s x).1 ≤ (r x).1 := by
    by_contra hn
    have H := hrS (r x) (k₀ x)
    rw [← hs x] at H
    simp [quota, hn] at H
    have Hp : 0 < degree (fun x => (r x, k₀ x)) (r x,(s x).1) :=
      card_pos.mpr ⟨x, by simp [hs]⟩
    omega
  let embed (x : E) : X := ⟨(r x,c x), (r x).2.isLt, hcfit x⟩
  have hErc : Function.Injective (fun x => (c x,r x)) :=
    inj_of_degree_le_one _ (fun ⟨v,u⟩ => (hcR v u).trans (by split <;> omega))
  have hErs : Function.Injective (fun x => (s x,r x)) := inj_of_degree_le_one _ (fun ⟨v,u⟩ => hsR v u)
  have hEcs : Function.Injective (fun x => (s x,c x)) := inj_of_degree_le_one _ (fun ⟨v,u⟩ => hsC v u)
  have hemb : Function.Injective embed := by
    intro x y heq
    have H := congrArg Subtype.val heq
    exact hErc (Prod.ext (congrArg Prod.snd H) (congrArg Prod.fst H))
  let xy (x : X) := (x.val.1.1,x.val.2.1)
  have hX (i j : I) : degree xy (i,j) = e i * quota i j := by
    rw [degree_eq_card]
    by_cases h : j ≤ i
    · let eqv : {x : X // xy x = (i,j)} ≃ Fin (e i) × Fin (b j) :=
        { toFun := by
            rintro ⟨⟨⟨⟨u,k⟩,⟨v,l⟩⟩, _⟩, he⟩
            change (u,v) = (i,j) at he
            have hu := congrArg Prod.fst he
            have hv := congrArg Prod.snd he
            dsimp at hu hv
            subst u
            subst v
            exact (k,l)
          invFun := fun ⟨k,l⟩ => ⟨⟨(⟨i,k⟩,⟨j,l⟩), k.isLt,h⟩, rfl⟩
          left_inv := by
            rintro ⟨⟨⟨⟨u,k⟩,⟨v,l⟩⟩, _⟩, he⟩
            change (u,v) = (i,j) at he
            have hu := congrArg Prod.fst he
            have hv := congrArg Prod.snd he
            dsimp at hu hv
            subst u
            subst v
            rfl
          right_inv := by rintro ⟨_,_⟩; rfl }
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_prod]
      simp [quota,h]
    · have : IsEmpty {x : X // xy x = (i,j)} := ⟨by
        rintro ⟨⟨⟨⟨u,k⟩,⟨v,l⟩⟩, hv⟩, he⟩
        change (u,v) = (i,j) at he
        rcases Prod.mk.inj he with ⟨rfl,rfl⟩
        exact h hv.2⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
      simp [quota,h]
  have hcard : Fintype.card E = Fintype.card X := by
    rw [← sum_degree (fun x => (i₀ x,j₀ x)), ← sum_degree xy]
    apply sum_congr rfl
    rintro ⟨i,j⟩ -
    rw [hRC,hX]
  let eqv := Equiv.ofBijective embed ⟨hemb, hemb.surjective_of_finite (Fintype.equivOfCardEq hcard)⟩
  have hrval (x : X) : r (eqv.symm x) = x.val.1 :=
    congrArg (fun x : X => x.val.1) (eqv.apply_symm_apply x)
  have hcval (x : X) : c (eqv.symm x) = x.val.2 :=
    congrArg (fun x : X => x.val.2) (eqv.apply_symm_apply x)
  refine ⟨fun x => s (eqv.symm x), ?_, ?_, ?_⟩
  · intro x
    rw [← hrval x]
    exact hsfit _
  · intro x y heq hev
    exact eqv.symm.injective (hErs (Prod.ext hev ((hrval x).trans (heq.trans (hrval y).symm))))
  · intro x y heq hev
    exact eqv.symm.injective (hEcs (Prod.ext hev ((hcval x).trans (heq.trans (hcval y).symm))))

-- The head-count inequality is also used in reductions/opg-wide-partition-conjecture.R2.H1.R1.lean
-- by @MBimrose. The formula below computes both prefix sums for any sorted list of parts.

private theorem sorted_coe {L : List ℕ} (h : L.Pairwise (· ≥ ·)) :
    sortedParts (L : Multiset ℕ) = L := List.mergeSort_eq_self (r := (· ≥ ·)) h

private theorem conjugate_prefix (L : List ℕ) (k : ℕ) :
    ((conjugate (L : Multiset ℕ)).take k).sum = (L.map (min k)).sum := by
  classical
  let m : Multiset ℕ := L
  let w := min k m.sup
  change (((List.range m.sup).map fun j => m.countP (fun p => j < p)).take k).sum = _
  rw [← List.map_take, List.take_range]
  change ((List.range w).map fun j => m.countP (fun p => j < p)).sum = _
  have hcount (j : ℕ) : m.countP (fun p => j < p) =
      (L.map (fun p => if j < p then (1 : ℕ) else 0)).sum := by
    change L.countP (fun p => decide (j < p)) = _
    induction L with
    | nil => rfl
    | cons p L ih =>
      by_cases h : j < p <;> simp [h, ih, Nat.add_comm]
  have mapSumAdd (B : List ℕ) (f g : ℕ → ℕ) :
      (B.map (fun p => f p + g p)).sum = (B.map f).sum + (B.map g).sum := by
    induction B with
    | nil => simp
    | cons p B ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum (A B : List ℕ) :
      (A.map (fun j => (B.map (fun p => if j < p then (1 : ℕ) else 0)).sum)).sum =
      (B.map (fun p => (A.map (fun j => if j < p then (1 : ℕ) else 0)).sum)).sum := by
    induction A with
    | nil => simp
    | cons j A ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [mapSumAdd]
  simp_rw [hcount]
  rw [hsum]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hpw : p ≤ m.sup := Multiset.le_sup (show p ∈ m from hp)
  have he (u : ℕ) : ((List.range u).map (fun j => if j < p then (1 : ℕ) else 0)).sum = min u p := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      split <;> omega
  rw [he]
  dsimp [w]
  omega

private theorem prefix_dominance {L : List ℕ} (h : L.Pairwise (· ≥ ·))
    (hw : IsWide (L : Multiset ℕ)) (k : ℕ) :
    (L.map (min k)).sum ≤ (L.take k).sum := by
  simpa only [sorted_coe h, conjugate_prefix] using hw _ le_rfl k

private theorem square_count {L : List ℕ} (h : L.Pairwise (· ≥ ·))
    (hp : ∀ a ∈ L, 0 < a) (hw : IsWide (L : Multiset ℕ)) :
    L.length ≤ L.headD 0 := by
  have H := prefix_dominance h hw 1
  rw [show (L.map (min 1)).sum = L.length by
    have hm : L.map (min 1) = L.map (fun _ => 1) := by
      apply List.map_congr_left
      intro p hmem
      have := hp p hmem
      omega
    rw [hm]
    simp] at H
  cases L with
  | nil => simp
  | cons p L => simpa using H

-- The cyclic filling is described in reductions/opg-wide-partition-conjecture.R1.lean
-- by @LordMike.
private theorem latin_of_min_ge_card {m : Multiset ℕ} (h : ∀ a ∈ m, m.card ≤ a) :
    IsLatin m := by
  let L := sortedParts m
  have hcoe : (L : Multiset ℕ) = m := Multiset.sort_eq _ _
  have hsort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hshape {i j : ℕ} (hj : j < rowLen m i) : i < L.length := by
    by_contra! hi
    have he : rowLen m i = 0 := List.getD_eq_default _ _ hi
    omega
  have hrow {i j : ℕ} (hj : j < rowLen m i) : i < rowLen m i := by
    have hi := hshape hj
    have he : rowLen m i = L[i] := List.getD_eq_getElem _ _ hi
    have hm : rowLen m i ∈ m := by
      rw [he, ← hcoe]
      exact List.getElem_mem hi
    have hc : L.length = m.card := congrArg Multiset.card hcoe
    exact hi.trans_le (hc.symm ▸ h _ hm)
  have hmono {i i' : ℕ} (hi : i < L.length) (hi' : i' < L.length)
      (hlt : i < i') : rowLen m i' ≤ rowLen m i := by
    rw [show rowLen m i = L[i] from List.getD_eq_getElem _ _ hi,
      show rowLen m i' = L[i'] from List.getD_eq_getElem _ _ hi']
    exact List.pairwise_iff_getElem.mp hsort i i' hi hi' hlt
  have hmod (a b w : ℕ) (ha : a < w) (hb : b < w) :
      (a + b) % w = if a + b < w then a + b else a + b - w := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · apply Nat.mod_eq_sub_mod (by omega) |>.trans
      exact Nat.mod_eq_of_lt (by omega)
  let T (i j : ℕ) := (i + j) % rowLen m i + 1
  refine ⟨T, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      have := Nat.mod_lt (i + j) (show 0 < rowLen m i by omega)
      exact mem_Icc.mpr ⟨by simp [T], by dsimp [T]; omega⟩
    · intro j hj j' hj' he
      simp only [Set.mem_Iio] at hj hj'
      simp only [T, hmod i j _ (hrow hj) hj, hmod i j' _ (hrow hj') hj'] at he
      split at he <;> split at he <;> omega
  · suffices H : ∀ i i' j, i < i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j by
      intro i i' j hn hj hj'
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · exact H i i' j hlt hj hj'
      · exact Ne.symm (H i' i j hlt hj' hj)
    intro i i' j hlt hj hj' he
    have hlen := hmono (hshape hj) (hshape hj') hlt
    have hi0 := hrow hj
    have hi1 := hrow hj'
    simp only [T, hmod i j _ (hrow hj) hj, hmod i' j _ (hrow hj') hj'] at he
    split at he <;> split at he <;> omega


private def blockShape (a b c p q r : ℕ) : List ℕ :=
  List.replicate r (a + b + c) ++ (List.replicate q (a + b) ++ List.replicate p a)

private theorem blockShape_sorted (a b c p q r : ℕ) :
    (blockShape a b c p q r).Pairwise (· ≥ ·) := by
  simp only [blockShape, List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
  · refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro x hx y hy
    obtain rfl := (List.mem_replicate.mp hx).2
    obtain rfl := (List.mem_replicate.mp hy).2
    omega
  · intro x hx y hy
    obtain rfl := (List.mem_replicate.mp hx).2
    rcases List.mem_append.mp hy with hy | hy <;>
      obtain rfl := (List.mem_replicate.mp hy).2 <;> omega

private theorem latin_of_card_one {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hw : IsWide m) (hm : m.toFinset.card ≤ 1) : IsLatin m := by
  let L := sortedParts m
  have hcoe : (L : Multiset ℕ) = m := Multiset.sort_eq _ _
  have hs : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have H := square_count hs (fun a ha => hpos a (hcoe ▸ ha)) (hcoe.symm ▸ hw)
  apply latin_of_min_ge_card
  intro a ha
  have hLa : a ∈ L := by simpa only [← hcoe, Multiset.mem_coe] using ha
  have hh : L.headD 0 = a := by
    cases hL : L with
    | nil => rw [hL] at hLa; simp at hLa
    | cons b L' =>
      have hb : b ∈ m := hcoe ▸ (show b ∈ (L : Multiset ℕ) by rw [hL, Multiset.mem_coe]; simp)
      exact card_le_one.mp hm b (Multiset.mem_toFinset.mpr hb) a (Multiset.mem_toFinset.mpr ha)
  have hc : L.length = m.card := congrArg Multiset.card hcoe
  omega

private theorem blockWideness (a b c p q r : ℕ)
    (hp : ∀ x ∈ (blockShape a b c p q r : Multiset ℕ), 0 < x)
    (hw : IsWide (blockShape a b c p q r : Multiset ℕ)) :
    p ≤ a ∧ p + q ≤ a + b ∧ p + q + r ≤ a + b + c ∧
    a * (p + q) ≤ a * a + b * q ∧
    a * (p + q + r) ≤ a * (a + b) + c * r ∧
    a * (p + q + r) ≤ a * a + b * q + (b + c) * r ∧
    a * p + (a+b) * (q+r) ≤ (a+b) * (a+b) + c * r := by
  have hsub₂ : (blockShape a b c p q 0 : Multiset ℕ) ≤
      (blockShape a b c p q r : Multiset ℕ) := by
    rw [Multiset.coe_le]
    simp only [blockShape, List.replicate_zero, List.nil_append]
    exact (List.sublist_append_right _ _).subperm
  have hsub₁ : (blockShape a b c p 0 0 : Multiset ℕ) ≤
      (blockShape a b c p q 0 : Multiset ℕ) := by
    rw [Multiset.coe_le]
    simp only [blockShape, List.replicate_zero, List.nil_append]
    exact (List.sublist_append_right _ _).subperm
  have hw₂ : IsWide (blockShape a b c p q 0 : Multiset ℕ) := fun _ h => hw _ (h.trans hsub₂)
  have hw₁ : IsWide (blockShape a b c p 0 0 : Multiset ℕ) := fun _ h => hw₂ _ (h.trans hsub₁)
  have hhead (p' q' r' : ℕ) (hs : (blockShape a b c p' q' r' : Multiset ℕ) ≤
      (blockShape a b c p q r : Multiset ℕ)) (hw' : IsWide (blockShape a b c p' q' r' : Multiset ℕ)) :
      p' + q' + r' ≤ if r' ≠ 0 then a+b+c else if q' ≠ 0 then a+b else a := by
    have H := square_count (blockShape_sorted a b c p' q' r')
      (fun x hx => hp x (Multiset.mem_of_le hs hx)) hw'
    have hlen : (blockShape a b c p' q' r').length = p' + q' + r' := by simp [blockShape]; omega
    rw [hlen] at H
    cases r' with
    | zero =>
      cases q' with
      | zero => cases p' <;> simp [blockShape, List.replicate_succ] at H ⊢ <;> omega
      | succ q' => simpa [blockShape, List.replicate_succ] using H
    | succ r' => simpa [blockShape, List.replicate_succ] using H
  have h1 := hhead p 0 0 (hsub₁.trans hsub₂) hw₁
  have h2 := hhead p q 0 hsub₂ hw₂
  have h3 := hhead p q r le_rfl hw
  have hpref (k r' : ℕ) (hk₁ : a ≤ k) (hk₂ : k ≤ a+b) (hw' : IsWide (blockShape a b c p q r' : Multiset ℕ)) :
      p * a + (q + r') * k ≤
        min k r' * (a+b+c) + min (k-r') q * (a+b) + min (k-r'-q) p * a := by
    have H := prefix_dominance (blockShape_sorted a b c p q r') hw' k
    simp only [blockShape, List.take_append, List.take_replicate, List.length_replicate,
      List.sum_append, List.sum_replicate_nat, List.map_append, List.map_replicate,
      min_eq_right hk₁, min_eq_left hk₂, min_eq_left (show k ≤ a+b+c by omega)] at H
    nlinarith only [H]
  have bound (k r' : ℕ) (hk₁ : a ≤ k) (hk₂ : k ≤ a+b)
      (hw' : IsWide (blockShape a b c p q r' : Multiset ℕ)) :
      p * a + (q+r') * k ≤ k * (a+b) + c * r' ∧
        p * a + (q+r') * k ≤ k * a + b * q + (b+c) * r' := by
    have H := hpref k r' hk₁ hk₂ hw'
    let R := min k r'
    let Q := min (k-r') q
    let P := min (k-r'-q) p
    have hk : R + Q + P ≤ k := by dsimp [R,Q,P]; omega
    have hr : R ≤ r' := min_le_right _ _
    have hq : Q ≤ q := min_le_right _ _
    change p * a + (q+r') * k ≤ R * (a+b+c) + Q * (a+b) + P * a at H
    constructor
    · nlinarith only [H, Nat.mul_le_mul_right (a+b) hk, Nat.mul_le_mul_left c hr,
        Nat.zero_le (P*b)]
    · nlinarith only [H, Nat.mul_le_mul_right a hk, Nat.mul_le_mul_left (b+c) hr,
        Nat.mul_le_mul_left b hq]
  have hb₀ := (bound a 0 le_rfl (by omega) hw₂).2
  have hb₁ := bound a r le_rfl (by omega) hw
  have hb₂ := bound (a+b) r (by omega) le_rfl hw
  simp at h1 h2 h3 hb₀
  have h2' : p + q ≤ a+b := by split at h2 <;> omega
  have h3' : p + q + r ≤ a+b+c := by
    split at h3
    · split at h3 <;> omega
    · omega
  refine ⟨h1, h2', h3', ?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [hb₀, hb₁.1, hb₁.2, hb₂.1]

private def rowBlockSize (p q r : ℕ) : Fin 3 → ℕ := ![p,q,r]

private def colBlockSize (a b c : ℕ) : Fin 3 → ℕ := ![a,b,c]

private def rowIndex (p q r : ℕ) (u : Σ i, Fin (rowBlockSize p q r i)) : ℕ :=
  (![r+q,r,0] : Fin 3 → ℕ) u.1 + u.2.val

private def colIndex (a b c : ℕ) (v : Σ j, Fin (colBlockSize a b c j)) : ℕ :=
  (![0,a,a+b] : Fin 3 → ℕ) v.1 + v.2.val

private theorem colIndex_inj (a b c : ℕ) : Function.Injective (colIndex a b c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx := x.isLt
  have hy := y.isLt
  fin_cases i <;> fin_cases j <;>
    simp [colIndex,colBlockSize] at he hx hy <;>
    first | exact congrArg (Sigma.mk _) (Fin.ext (by omega)) | omega

private theorem allocationLatin (a b c p q r : ℕ) (z : Fin 3 → Fin 3 → Fin 3 → ℕ)
    (hz : Allocates (rowBlockSize p q r) (colBlockSize a b c) z) :
    IsLatin (blockShape a b c p q r : Multiset ℕ) := by
  classical
  let R := Σ i, Fin (rowBlockSize p q r i)
  let C := Σ i, Fin (colBlockSize a b c i)
  let X := {x : R × C // x.1.snd.val < rowBlockSize p q r x.1.fst ∧ x.2.fst ≤ x.1.fst}
  obtain ⟨fill, hfill, hrow, hcol⟩ := allocationFill _ _ _ hz
  let len := rowLen (blockShape a b c p q r : Multiset ℕ)
  let W : Fin 3 → ℕ := ![a,a+b,a+b+c]
  have hlen (i : ℕ) : len i =
      if i < r then a+b+c else if i < r+q then a+b else if i < r+q+p then a else 0 := by
    change (sortedParts (blockShape a b c p q r : Multiset ℕ)).getD i 0 = _
    rw [sorted_coe (blockShape_sorted a b c p q r)]
    unfold blockShape
    by_cases hr : i < r
    · rw [if_pos hr, List.getD_append _ _ _ _ (by simpa using hr), List.getD_replicate _ hr]
    · rw [if_neg hr, List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hr),
        List.length_replicate]
      by_cases hq : i < r+q
      · rw [if_pos hq, List.getD_append _ _ _ _ (by simp; omega),
          List.getD_replicate _ (by omega)]
      · rw [if_neg hq, List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
        by_cases hp : i < r+q+p
        · rw [if_pos hp, List.getD_replicate _ (by omega)]
        · rw [if_neg hp, List.getD_eq_default _ _ (by simp; omega)]
  let row (i : ℕ) (hi : i < r+q+p) : R :=
    if hr : i < r then ⟨2, ⟨i, by simpa [rowBlockSize] using hr⟩⟩
    else if hq : i < r+q then ⟨1, ⟨i-r, by simp [rowBlockSize]; omega⟩⟩
    else ⟨0, ⟨i-(r+q), by simp [rowBlockSize]; omega⟩⟩
  let col (j : ℕ) (hj : j < a+b+c) : C :=
    if ha : j < a then ⟨0, ⟨j, by simpa [colBlockSize] using ha⟩⟩
    else if hb : j < a+b then ⟨1, ⟨j-a, by simp [colBlockSize]; omega⟩⟩
    else ⟨2, ⟨j-(a+b), by simp [colBlockSize]; omega⟩⟩
  have hrowIndex (i : ℕ) (hi : i < r+q+p) : rowIndex p q r (row i hi) = i := by
    by_cases hr : i < r
    · have h : row i hi = ⟨2,⟨i, by simpa [rowBlockSize] using hr⟩⟩ := dif_pos hr
      rw [h]
      simp [rowIndex]
    · by_cases hq : i < r+q
      · have h : row i hi = ⟨1,⟨i-r, by simp [rowBlockSize]; omega⟩⟩ :=
          (dif_neg hr).trans (dif_pos hq)
        rw [h]
        simp [rowIndex]
        omega
      · have h : row i hi = ⟨0,⟨i-(r+q), by simp [rowBlockSize]; omega⟩⟩ :=
          (dif_neg hr).trans (dif_neg hq)
        rw [h]
        simp [rowIndex]
        omega
  have hcolIndex (j : ℕ) (hj : j < a+b+c) : colIndex a b c (col j hj) = j := by
    by_cases ha : j < a
    · have h : col j hj = ⟨0,⟨j, by simpa [colBlockSize] using ha⟩⟩ := dif_pos ha
      rw [h]
      simp [colIndex]
    · by_cases hb : j < a+b
      · have h : col j hj = ⟨1,⟨j-a, by simp [colBlockSize]; omega⟩⟩ :=
          (dif_neg ha).trans (dif_pos hb)
        rw [h]
        simp [colIndex]
        omega
      · have h : col j hj = ⟨2,⟨j-(a+b), by simp [colBlockSize]; omega⟩⟩ :=
          (dif_neg ha).trans (dif_neg hb)
        rw [h]
        simp [colIndex]
        omega
  have hrowWidth (i : ℕ) (hi : i < r+q+p) : W (row i hi).1 = len i := by
    rw [hlen]
    by_cases hr : i < r <;> by_cases hq : i < r+q <;> simp [row,W,hr,hq,hi]
  have hindexWidth (v : C) (i : Fin 3) : colIndex a b c v < W i ↔ v.1 ≤ i := by
    rcases v with ⟨j,k⟩
    have H := k.isLt
    fin_cases j <;> fin_cases i <;> simp [colIndex,colBlockSize,W] at H ⊢ <;> omega
  have hvalid {i j : ℕ} (hj : j < len i) : i < r+q+p ∧ j < a+b+c := by
    rw [hlen] at hj
    by_cases hr : i < r <;> by_cases hq : i < r+q <;> by_cases hp : i < r+q+p <;>
      simp [hr,hq,hp] at hj <;> omega
  let cell (i j : ℕ) (hj : j < len i) : X := by
    let u := row i (hvalid hj).1
    let v := col j (hvalid hj).2
    refine ⟨(u,v),u.2.isLt,(hindexWidth v u.1).mp ?_⟩
    dsimp only [u,v]
    rw [hcolIndex j (hvalid hj).2, hrowWidth i (hvalid hj).1]
    exact hj
  have hcellRow (i j : ℕ) (hj : j < len i) :
      (cell i j hj).val.1 = row i (hvalid hj).1 := rfl
  have hcellCol (i j : ℕ) (hj : j < len i) :
      (cell i j hj).val.2 = col j (hvalid hj).2 := rfl
  let T (i j : ℕ) := if hj : j < len i then colIndex a b c (fill (cell i j hj)) + 1 else 0
  have hT (i j : ℕ) (hj : j < len i) :
      T i j = colIndex a b c (fill (cell i j hj)) + 1 := dif_pos hj
  refine ⟨T, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      change j < len i at hj
      have hb := (hindexWidth (fill (cell i j hj)) _).mpr (hfill (cell i j hj))
      rw [hcellRow i j hj, hrowWidth i (hvalid hj).1] at hb
      change T i j ∈ Icc 1 (len i)
      exact mem_Icc.mpr ⟨by rw [hT i j hj]; omega, by rw [hT i j hj]; omega⟩
    · intro j hj j' hj' he
      change j < len i at hj
      change j' < len i at hj'
      change T i j = T i j' at he
      rw [hT i j hj,hT i j' hj'] at he
      have hf := colIndex_inj a b c (Nat.add_right_cancel he)
      have hr : (cell i j hj).val.1 = (cell i j' hj').val.1 := by rfl
      have hxy := hrow (cell i j hj) (cell i j' hj') hr hf
      have hh := congrArg (fun x : X => colIndex a b c x.val.2) hxy
      simpa only [hcellCol,hcolIndex] using hh
  · intro i i' j hi hj hj' he
    change j < len i at hj
    change j < len i' at hj'
    change T i j = T i' j at he
    rw [hT i j hj,hT i' j hj'] at he
    have hf := colIndex_inj a b c (Nat.add_right_cancel he)
    have hc : (cell i j hj).val.2 = (cell i' j hj').val.2 := by rfl
    have hxy := hcol (cell i j hj) (cell i' j hj') hc hf
    have hh := congrArg (fun x : X => rowIndex p q r x.val.1) hxy
    exact hi (by simpa only [hcellRow,hrowIndex] using hh)

private theorem allocates_of_int {e b : Fin 3 → ℕ} (w : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (hn : ∀ i j k, 0 ≤ w i j k)
    (hr : ∀ i j, (∑ k, w i j k) = if j ≤ i then (e i : ℤ) * b j else 0)
    (hs : ∀ i k, (∑ j, w i j k) = if k ≤ i then (e i : ℤ) * b k else 0)
    (hc : ∀ j k, (∑ i, w i j k) ≤ (b j : ℤ) * b k) :
    Allocates e b (fun i j k => (w i j k).toNat) := by
  have hw (i j k : Fin 3) : ((w i j k).toNat : ℤ) = w i j k :=
    Int.toNat_of_nonneg (hn i j k)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply Int.ofNat_inj.mp
    simpa [hw, apply_ite] using hr i j
  · intro i k
    apply Int.ofNat_inj.mp
    simpa [hw, apply_ite] using hs i k
  · intro j k
    apply Int.ofNat_le.mp
    simpa [hw] using hc j k

private def lowerCorner (a b q : ℤ) : ℤ :=
  max 0 (max ((a-b)*q) (a*(q-b)))

private theorem lowerCorner_bounds (A B P Q : ℤ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (g1 : P ≤ A) (g2 : P+Q ≤ A+B) (g3 : A*(P+Q) ≤ A*A+B*Q) :
    let x := lowerCorner A B Q
    0 ≤ x ∧ (A-B)*Q ≤ x ∧ A*(Q-B) ≤ x ∧
    x ≤ A*Q ∧ x ≤ A*A-A*P ∧ x ≤ A*Q-B*Q+B*B := by
  dsimp only
  let x := lowerCorner A B Q
  change 0 ≤ x ∧ (A-B)*Q ≤ x ∧ A*(Q-B) ≤ x ∧
    x ≤ A*Q ∧ x ≤ A*A-A*P ∧ x ≤ A*Q-B*Q+B*B
  have xl : 0 ≤ x := le_max_left _ _
  have xl' : (A-B)*Q ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have xl'' : A*(Q-B) ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have xu : x ≤ A*Q := by
    refine max_le (mul_nonneg ha hq) (max_le ?_ ?_)
    · nlinarith only [mul_nonneg hb hq]
    · nlinarith only [mul_nonneg ha hb]
  have xv : x ≤ A*A-A*P := by
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith only [mul_nonneg ha (sub_nonneg.mpr g1)]
    · nlinarith only [g3]
    · nlinarith only [mul_nonneg ha (show 0 ≤ A+B-P-Q by omega)]
  have xw : x ≤ A*Q-B*Q+B*B := by
    refine max_le ?_ (max_le ?_ ?_)
    · by_cases h : Q ≤ B
      · nlinarith only [mul_nonneg ha hq, mul_nonneg hb (sub_nonneg.mpr h)]
      · nlinarith only [mul_nonneg hb (show 0 ≤ A+B-Q by omega),
          mul_nonneg ha (show 0 ≤ Q-B by omega)]
    · nlinarith only [mul_nonneg hb hb]
    · nlinarith only [mul_nonneg hb (show 0 ≤ A+B-Q by omega)]
  exact ⟨xl,xl',xl'',xu,xv,xw⟩

private theorem lowerCorner_cases (a b q : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    let x := lowerCorner a b q
    (a ≤ b ∧ q ≤ b ∧ x = 0) ∨ (b ≤ a ∧ q ≤ a ∧ x = (a-b)*q) ∨
      (a ≤ q ∧ b ≤ q ∧ x = a*(q-b)) := by
  have third (haq : a ≤ q) (hbq : b ≤ q) : lowerCorner a b q = a*(q-b) := by
    have H : (a-b)*q ≤ a*(q-b) := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr haq)]
    simp [lowerCorner, max_eq_right H, max_eq_right (mul_nonneg ha (sub_nonneg.mpr hbq))]
  by_cases hab : a ≤ b
  · by_cases hqb : q ≤ b
    · refine Or.inl ⟨hab,hqb,?_⟩
      have hA : (a-b)*q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hq
      have hQ : a*(q-b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hqb)
      exact max_eq_left (max_le hA hQ)
    · exact Or.inr (Or.inr ⟨by omega,by omega,third (by omega) (by omega)⟩)
  · by_cases hqa : q ≤ a
    · refine Or.inr (Or.inl ⟨by omega,hqa,?_⟩)
      have H : a*(q-b) ≤ (a-b)*q := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hqa)]
      have H' : 0 ≤ (a-b)*q := mul_nonneg (by omega) hq
      simp [lowerCorner,max_eq_left H,max_eq_right H']
    · exact Or.inr (Or.inr ⟨by omega,by omega,third (by omega) (by omega)⟩)

-- The two row blocks use the symmetric 2-by-2 allocation from Allsop, Kotlar and Wanless,
-- arXiv:2511.10548, equations (24)–(30).
private theorem twoAllocates (a b p q : ℕ) (h1 : p ≤ a) (h2 : p + q ≤ a+b)
    (h3 : a * (p+q) ≤ a*a + b*q) :
    ∃ z, Allocates (rowBlockSize p q 0) (colBlockSize a b 0) z := by
  let A : ℤ := a
  let B : ℤ := b
  let P : ℤ := p
  let Q : ℤ := q
  have ha : 0 ≤ A := Int.natCast_nonneg a
  have hb : 0 ≤ B := Int.natCast_nonneg b
  have hp : 0 ≤ P := Int.natCast_nonneg p
  have hq : 0 ≤ Q := Int.natCast_nonneg q
  have g1 : P ≤ A := by dsimp [A,B,P,Q]; exact_mod_cast h1
  have g2 : P + Q ≤ A+B := by dsimp [A,B,P,Q]; exact_mod_cast h2
  have g3 : A * (P+Q) ≤ A*A + B*Q := by dsimp [A,B,P,Q]; exact_mod_cast h3
  let x := lowerCorner A B Q
  obtain ⟨xl,xl',xl'',xu,xv,xw⟩ := lowerCorner_bounds A B P Q ha hb hp hq g1 g2 g3
  change 0 ≤ x at xl
  change (A-B)*Q ≤ x at xl'
  change A*(Q-B) ≤ x at xl''
  change x ≤ A*Q at xu
  change x ≤ A*A-A*P at xv
  change x ≤ A*Q-B*Q+B*B at xw
  let w : Fin 3 → Fin 3 → Fin 3 → ℤ :=
    ![![![A*P,0,0],![0,0,0],![0,0,0]],
      ![![x,A*Q-x,0],![A*Q-x,B*Q-A*Q+x,0],![0,0,0]],
      ![![0,0,0],![0,0,0],![0,0,0]]]
  refine ⟨_, allocates_of_int w ?_ ?_ ?_ ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [w] <;>
      first | exact mul_nonneg ha hp | nlinarith only [xl,xl',xu]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [w,rowBlockSize,colBlockSize,Fin.sum_univ_three] <;>
      dsimp [A,B,P,Q] <;> ring
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [w,rowBlockSize,colBlockSize,Fin.sum_univ_three] <;>
      dsimp [A,B,P,Q] <;> ring
  · intro j k
    fin_cases j <;> fin_cases k <;>
      simp [w,colBlockSize,Fin.sum_univ_three] <;>
      nlinarith only [xv,xw,xl'']

-- Pick the common off-diagonal entry first. Once it is fixed, the diagonal entries
-- lie in independent integer intervals with one constraint on their sum.
private def yLower (U W A B L₁ L₂ L₃ : ℤ) : Fin 5 → ℤ :=
  ![0,L₁-U,L₂-W,L₃-U-B,L₃-A-W]

private def yUpper (V A B L₁ L₂ H₃ : ℤ) : Fin 5 → ℤ :=
  ![V,A,B,H₃-L₁,H₃-L₂]

set_option maxHeartbeats 1000000 in
private theorem chooseTopCorner (U V W A B L₁ L₂ L₃ H₃ : ℤ)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (h₁ : L₁ ≤ A) (h₂ : L₂ ≤ B)
    (h₃ : L₃ ≤ A+B) (h₄ : L₁+L₂ ≤ H₃) (hgap : L₃ < H₃)
    (hbox : ∀ i j, yLower U W A B L₁ L₂ L₃ i ≤ yUpper V A B L₁ L₂ H₃ j)
    (hll : ∀ i, 2 * yLower U W A B L₁ L₂ L₃ i ≤ H₃)
    (huu : ∀ j, L₃-U-W ≤ 2 * yUpper V A B L₁ L₂ H₃ j) :
    ∃ u v w : ℤ, 0 ≤ u ∧ u ≤ U ∧ 0 ≤ v ∧ v ≤ V ∧ 0 ≤ w ∧ w ≤ W ∧
      L₁ ≤ u+v ∧ u+v ≤ A ∧ L₂ ≤ v+w ∧ v+w ≤ B ∧
      L₃ ≤ u+v+v+w ∧ u+v+v+w ≤ H₃ := by
  let half := (L₃-U-W+1)/2
  let y := max (max (max (max (max 0 (L₁-U)) (L₂-W)) (L₃-U-B)) (L₃-A-W)) half
  have y_ge (i : Fin 5) : yLower U W A B L₁ L₂ L₃ i ≤ y := by
    fin_cases i
    · exact ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _)).trans (le_max_left _ _)
    · exact ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _)).trans (le_max_left _ _)
    · exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have y_le {k : ℤ} (h : ∀ i, yLower U W A B L₁ L₂ L₃ i ≤ k) (hh : half ≤ k) :
      y ≤ k := by
    have H₀ := h 0
    have H₁ := h 1
    have H₂ := h 2
    have H₃ := h 3
    have H₄ := h 4
    change 0 ≤ k at H₀
    change L₁-U ≤ k at H₁
    change L₂-W ≤ k at H₂
    change L₃-U-B ≤ k at H₃
    change L₃-A-W ≤ k at H₄
    exact max_le (max_le (max_le (max_le (max_le H₀ H₁) H₂) H₃) H₄) hh
  have hy (j : Fin 5) : y ≤ yUpper V A B L₁ L₂ H₃ j :=
    y_le (fun i => hbox i j) (by have H := huu j; dsimp [half]; omega)
  have hy2' : y ≤ H₃ / 2 :=
    y_le (fun i => by have H := hll i; omega) (by dsimp [half]; omega)
  have yh : 2*y ≤ H₃ := by omega
  have ytotal : L₃-U-W ≤ 2*y := by
    have hyh : half ≤ y := le_max_right _ _
    dsimp [half] at hyh
    omega
  have l₀ := y_ge 0
  have l₁ := y_ge 1
  have l₂ := y_ge 2
  have l₃ := y_ge 3
  have l₄ := y_ge 4
  have v₀ := hy 0
  have v₁ := hy 1
  have v₂ := hy 2
  have v₃ := hy 3
  have v₄ := hy 4
  simp [yLower,yUpper] at l₀ l₁ l₂ l₃ l₄ v₀ v₁ v₂ v₃ v₄
  let lu := max 0 (L₁-y)
  let lw := max 0 (L₂-y)
  let hu := min U (A-y)
  let hw := min W (B-y)
  have hlu : lu ≤ hu := by dsimp [lu,hu]; omega
  have hlw : lw ≤ hw := by dsimp [lw,hw]; omega
  have hhigh : lu+lw ≤ H₃-2*y := by dsimp [lu,lw]; omega
  have hlow : L₃-2*y ≤ hu+hw := by dsimp [hu,hw]; omega
  let t := max (lu+lw) (L₃-2*y)
  have htlo : lu+lw ≤ t := le_max_left _ _
  have htlo' : L₃-2*y ≤ t := le_max_right _ _
  have hthi : t ≤ hu+hw := max_le (by omega) hlow
  have hthi' : t ≤ H₃-2*y := max_le hhigh (by omega)
  let u := max lu (t-hw)
  let w := t-u
  have hulow : lu ≤ u := le_max_left _ _
  have hwhigh : w ≤ hw := by dsimp [w]; have H : t-hw ≤ u := le_max_right _ _; omega
  have huhigh : u ≤ hu := max_le hlu (by omega)
  have hwlow : lw ≤ w := by
    have H : u ≤ t-lw := max_le (by omega) (by omega)
    dsimp [w]
    omega
  dsimp [lu] at hulow
  dsimp [lw] at hwlow
  dsimp [hu] at huhigh
  dsimp [hw] at hwhigh
  have hsum : u+w = t := by dsimp [w]; omega
  exact ⟨u,y,w,by omega,by omega,l₀,v₀,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩

-- Verify the lower/upper endpoint comparisons for the three possible active terms
-- in the maximum defining the lower two blocks' top-left entry.
set_option maxHeartbeats 4000000 in
private theorem threeCornerBounds (a b c p q r x : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hg1 : 0 ≤ a-p) (hg2 : 0 ≤ a+b-p-q) (hg3 : 0 ≤ a+b+c-p-q-r)
    (hg4 : 0 ≤ a*a+b*q-a*(p+q))
    (hg5 : 0 ≤ a*(a+b)+c*r-a*(p+q+r))
    (hg6 : 0 ≤ a*a+b*q+(b+c)*r-a*(p+q+r))
    (hg7 : 0 ≤ (a+b)*(a+b)+c*r-a*p-(a+b)*(q+r))
    (hU : 0 ≤ a*a-a*p-x) (hV : 0 ≤ a*b-a*q+x) (hW : 0 ≤ b*b-b*q+a*q-x)
    (hx : (a ≤ b ∧ q ≤ b ∧ x = 0) ∨ (b ≤ a ∧ q ≤ a ∧ x = (a-b)*q) ∨
      (a ≤ q ∧ b ≤ q ∧ x = a*(q-b))) :
    let U := a*a-a*p-x
    let V := a*b-a*q+x
    let W := b*b-b*q+a*q-x
    let A := a*r
    let B := b*r
    let L₁ := a*(r-c)
    let L₂ := b*(r-c)
    let L₃ := (a+b-c)*r
    let H₃ := L₃+c*c
    (∀ i j, yLower U W A B L₁ L₂ L₃ i ≤ yUpper V A B L₁ L₂ H₃ j) ∧
    (∀ i, 2 * yLower U W A B L₁ L₂ L₃ i ≤ H₃) ∧
    (∀ j, L₃-U-W ≤ 2 * yUpper V A B L₁ L₂ H₃ j) := by
  dsimp only
  rcases hx with ⟨hs₁,hs₂,rfl⟩ | ⟨hs₁,hs₂,rfl⟩ | ⟨hs₁,hs₂,rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change 0 ≤ (a*b-a*q+0)
        nlinarith only [mul_nonneg ha (show 0 ≤ b-q by omega)]
      · change 0 ≤ a*r
        nlinarith only [mul_nonneg ha hr]
      · change 0 ≤ b*r
        nlinarith only [mul_nonneg hb hr]
      · change 0 ≤ ((a+b-c)*r+c*c)-a*(r-c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3, mul_nonneg hp hr,
          mul_nonneg hq hr, mul_nonneg hg2 (show 0 ≤ r-c by omega),
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hc, mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change 0 ≤ ((a+b-c)*r+c*c)-b*(r-c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hc hq, mul_nonneg hc hg3, mul_nonneg hp hr,
          mul_nonneg hg1 (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb hc, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change a*(r-c)-(a*a-a*p-0) ≤ (a*b-a*q+0)
        nlinarith only [mul_nonneg ha hg3]
      · change a*(r-c)-(a*a-a*p-0) ≤ a*r
        nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1]
      · change a*(r-c)-(a*a-a*p-0) ≤ b*r
        nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg hr (show 0 ≤ b-a by omega)]
      · change a*(r-c)-(a*a-a*p-0) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3,
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg ha (show 0 ≤ -(r-c) by omega),
          mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change a*(r-c)-(a*a-a*p-0) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3]
      · change b*(r-c)-(b*b-b*q+a*q-0) ≤ (a*b-a*q+0)
        nlinarith only [mul_nonneg hb hp, mul_nonneg hb hg3]
      · change b*(r-c)-(b*b-b*q+a*q-0) ≤ a*r
        nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg hb hp,
          mul_nonneg hg3 (show 0 ≤ b-a by omega)]
      · change b*(r-c)-(b*b-b*q+a*q-0) ≤ b*r
        nlinarith only [mul_nonneg hb hc, hW]
      · change b*(r-c)-(b*b-b*q+a*q-0) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3, hW]
      · change b*(r-c)-(b*b-b*q+a*q-0) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hb hp, mul_nonneg hc hp, mul_nonneg hc hq,
          mul_nonneg hc hg3, mul_nonneg hg3 (show 0 ≤ b-a by omega)]
      · change (a+b-c)*r-(a*a-a*p-0)-b*r ≤ (a*b-a*q+0)
        nlinarith only [hg5]
      · change (a+b-c)*r-(a*a-a*p-0)-b*r ≤ a*r
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hr]
      · change (a+b-c)*r-(a*a-a*p-0)-b*r ≤ b*r
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hr, mul_nonneg hr (show 0 ≤ b-a by omega)]
      · change (a+b-c)*r-(a*a-a*p-0)-b*r ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg hc hc,
          mul_nonneg hr (show 0 ≤ b-a by omega)]
      · change (a+b-c)*r-(a*a-a*p-0)-b*r ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hb hc, mul_nonneg hc hc]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-0) ≤ (a*b-a*q+0)
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha hp, mul_nonneg ha (show 0 ≤ q+r-a-b by omega), hg7]
        · nlinarith only [mul_nonneg hb (show 0 ≤ -(q+r-a-b) by omega), mul_nonneg hc hr]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-0) ≤ a*r
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha ha, mul_nonneg ha hp, mul_nonneg ha (show 0 ≤ q+r-a-b by omega), hg7]
        · nlinarith only [mul_nonneg ha ha, mul_nonneg hc hr,
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ -(q+r-a-b) by omega)]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-0) ≤ b*r
        nlinarith only [mul_nonneg hc hr, hW]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-0) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg ha hc, mul_nonneg hc hc, hW]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-0) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg hb hp, mul_nonneg hc hc,
          mul_nonneg hg3 (show 0 ≤ b-a by omega)]
    · intro i
      fin_cases i
      · change 2*(0) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hc hg3, mul_nonneg hp hr, mul_nonneg hq hr,
          mul_nonneg hg2 (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change 2*(a*(r-c)-(a*a-a*p-0)) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3,
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg ha (show 0 ≤ -(r-c) by omega),
          mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change 2*(b*(r-c)-(b*b-b*q+a*q-0)) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hb hp, mul_nonneg hc hp, mul_nonneg hc hq,
          mul_nonneg hc hg3, mul_nonneg hg3 (show 0 ≤ b-a by omega), hW]
      · change 2*((a+b-c)*r-(a*a-a*p-0)-b*r) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hc, mul_nonneg hc hr,
          mul_nonneg hr (show 0 ≤ b-a by omega)]
      · change 2*((a+b-c)*r-a*r-(b*b-b*q+a*q-0)) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha ha, mul_nonneg ha hp, mul_nonneg ha (show 0 ≤ q+r-a-b by omega),
          mul_nonneg hc hc, hg7, hW]
        · nlinarith only [mul_nonneg ha ha, mul_nonneg hc hc, mul_nonneg hc hr,
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ -(q+r-a-b) by omega), hW]
    · intro j
      fin_cases j
      · change (a+b-c)*r-(a*a-a*p-0)-(b*b-b*q+a*q-0) ≤ 2*((a*b-a*q+0))
        nlinarith only [hg7]
      · change (a+b-c)*r-(a*a-a*p-0)-(b*b-b*q+a*q-0) ≤ 2*(a*r)
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha ha, mul_nonneg ha (show 0 ≤ q+r-a-b by omega), hg7]
        · nlinarith only [mul_nonneg ha ha, mul_nonneg ha hg1, mul_nonneg hc hr,
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ -(q+r-a-b) by omega)]
      · change (a+b-c)*r-(a*a-a*p-0)-(b*b-b*q+a*q-0) ≤ 2*(b*r)
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hr, mul_nonneg hr (show 0 ≤ b-a by omega), hW]
      · change (a+b-c)*r-(a*a-a*p-0)-(b*b-b*q+a*q-0) ≤ 2*(((a+b-c)*r+c*c)-a*(r-c))
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg ha hg1, mul_nonneg hc hc, mul_nonneg hc hp, mul_nonneg hc hq,
          mul_nonneg hc hg3, mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ r-c by omega), hW]
        · nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg1, mul_nonneg hc hc,
          mul_nonneg hc (show 0 ≤ -(r-c) by omega), mul_nonneg hr (show 0 ≤ b-a by omega), hW]
      · change (a+b-c)*r-(a*a-a*p-0)-(b*b-b*q+a*q-0) ≤ 2*(((a+b-c)*r+c*c)-b*(r-c))
        nlinarith only [mul_nonneg ha hg1, mul_nonneg hb hp, mul_nonneg hc hc, mul_nonneg hc hp,
          mul_nonneg hc hq, mul_nonneg hc hg3, mul_nonneg hg3 (show 0 ≤ b-a by omega)]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change 0 ≤ (a*b-a*q+(a-b)*q)
        nlinarith only [mul_nonneg hb (show 0 ≤ a-q by omega)]
      · change 0 ≤ a*r
        nlinarith only [mul_nonneg ha hr]
      · change 0 ≤ b*r
        nlinarith only [mul_nonneg hb hr]
      · change 0 ≤ ((a+b-c)*r+c*c)-a*(r-c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hb (show 0 ≤ r-c by omega), mul_nonneg hc hp, mul_nonneg hc hq,
          mul_nonneg hc hg3]
        · nlinarith only [mul_nonneg ha hc, mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change 0 ≤ ((a+b-c)*r+c*c)-b*(r-c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3, mul_nonneg hp hr,
          mul_nonneg hq hr, mul_nonneg hg2 (show 0 ≤ r-c by omega),
          mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb hc, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change a*(r-c)-(a*a-a*p-(a-b)*q) ≤ (a*b-a*q+(a-b)*q)
        nlinarith only [mul_nonneg ha hg3]
      · change a*(r-c)-(a*a-a*p-(a-b)*q) ≤ a*r
        nlinarith only [mul_nonneg ha hc, hg4]
      · change a*(r-c)-(a*a-a*p-(a-b)*q) ≤ b*r
        by_cases hsign1 : 0 ≤ r-a
        · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hq, mul_nonneg hb (show 0 ≤ r-a by omega)]
        · nlinarith only [mul_nonneg hc (show 0 ≤ -(r-a) by omega), hg6]
      · change a*(r-c)-(a*a-a*p-(a-b)*q) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        by_cases hsign1 : 0 ≤ r-a
        · by_cases hsign2 : 0 ≤ c-b
          · nlinarith only [mul_nonneg hb hb, mul_nonneg hc hq, mul_nonneg hc hg3,
            mul_nonneg hp (show 0 ≤ c-b by omega), mul_nonneg hg3 (show 0 ≤ a-b by omega)]
          · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hq, mul_nonneg hc hc,
            mul_nonneg (show 0 ≤ r-a by omega) (show 0 ≤ -(c-b) by omega)]
        · by_cases hsign2 : 0 ≤ c-b
          · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hq, mul_nonneg hc hc,
            mul_nonneg (show 0 ≤ -(r-a) by omega) (show 0 ≤ c-b by omega)]
          · nlinarith only [mul_nonneg hc hc, mul_nonneg hc (show 0 ≤ -(r-a) by omega), hg6]
      · change a*(r-c)-(a*a-a*p-(a-b)*q) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3, hg4]
      · change b*(r-c)-(b*b-b*q+a*q-(a-b)*q) ≤ (a*b-a*q+(a-b)*q)
        nlinarith only [mul_nonneg hb hp, mul_nonneg hb hg3]
      · change b*(r-c)-(b*b-b*q+a*q-(a-b)*q) ≤ a*r
        nlinarith only [mul_nonneg hb hb, mul_nonneg hb hc, mul_nonneg hr (show 0 ≤ a-b by omega)]
      · change b*(r-c)-(b*b-b*q+a*q-(a-b)*q) ≤ b*r
        nlinarith only [mul_nonneg hb hb, mul_nonneg hb hc]
      · change b*(r-c)-(b*b-b*q+a*q-(a-b)*q) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg hb hb, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3]
      · change b*(r-c)-(b*b-b*q+a*q-(a-b)*q) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3,
          mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hb hc, mul_nonneg hc (show 0 ≤ -(r-c) by omega),
          mul_nonneg hr (show 0 ≤ a-b by omega)]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-b*r ≤ (a*b-a*q+(a-b)*q)
        nlinarith only [hg5]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-b*r ≤ a*r
        nlinarith only [mul_nonneg hr (show 0 ≤ a-b by omega), hg6]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-b*r ≤ b*r
        nlinarith only [hg6]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-b*r ≤ ((a+b-c)*r+c*c)-a*(r-c)
        by_cases hsign1 : 0 ≤ r-a
        · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hq, mul_nonneg hb (show 0 ≤ r-a by omega),
          mul_nonneg hc hc]
        · nlinarith only [mul_nonneg hc hc, mul_nonneg hc (show 0 ≤ -(r-a) by omega), hg6]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-b*r ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg hb hc, mul_nonneg hc hc, hg4]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-(a-b)*q) ≤ (a*b-a*q+(a-b)*q)
        by_cases hsign1 : 0 ≤ r-b
        · nlinarith only [mul_nonneg hb hp, mul_nonneg hb hg3, mul_nonneg hc (show 0 ≤ r-b by omega)]
        · nlinarith only [mul_nonneg hb (show 0 ≤ a-q by omega), mul_nonneg hb (show 0 ≤ -(r-b) by omega),
          mul_nonneg hc hr]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-(a-b)*q) ≤ a*r
        nlinarith only [mul_nonneg hb hb, mul_nonneg hc hr, mul_nonneg hr (show 0 ≤ a-b by omega)]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-(a-b)*q) ≤ b*r
        nlinarith only [mul_nonneg hb hb, mul_nonneg hc hr]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-(a-b)*q) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg ha hc, mul_nonneg hb hb, mul_nonneg hc hc]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-(a-b)*q) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg hb hb, mul_nonneg hb hc, mul_nonneg hc hc, mul_nonneg hr (show 0 ≤ a-b by omega)]
    · intro i
      fin_cases i
      · change 2*(0) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hc hg3, mul_nonneg hp hr, mul_nonneg hq hr,
          mul_nonneg hg2 (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change 2*(a*(r-c)-(a*a-a*p-(a-b)*q)) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ r-a
        · by_cases hsign2 : 0 ≤ c-b
          · nlinarith only [mul_nonneg hb hb, mul_nonneg hc hq, mul_nonneg hc hg3,
            mul_nonneg hp (show 0 ≤ c-b by omega), mul_nonneg hg3 (show 0 ≤ a-b by omega), hg4]
          · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hq, mul_nonneg hc hc,
            mul_nonneg (show 0 ≤ r-a by omega) (show 0 ≤ -(c-b) by omega), hg4]
        · by_cases hsign2 : 0 ≤ c-b
          · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hq, mul_nonneg hc hc,
            mul_nonneg (show 0 ≤ -(r-a) by omega) (show 0 ≤ c-b by omega), hg4]
          · nlinarith only [mul_nonneg hc hc, mul_nonneg hc (show 0 ≤ -(r-a) by omega), hg4, hg6]
      · change 2*(b*(r-c)-(b*b-b*q+a*q-(a-b)*q)) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3,
          mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hb hc, mul_nonneg hc (show 0 ≤ -(r-c) by omega),
          mul_nonneg hr (show 0 ≤ a-b by omega)]
      · change 2*((a+b-c)*r-(a*a-a*p-(a-b)*q)-b*r) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg hc hc, hg4, hg6]
      · change 2*((a+b-c)*r-a*r-(b*b-b*q+a*q-(a-b)*q)) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg hb hb, mul_nonneg hc hc, mul_nonneg hc hr, mul_nonneg hr (show 0 ≤ a-b by omega)]
    · intro j
      fin_cases j
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-(b*b-b*q+a*q-(a-b)*q) ≤ 2*((a*b-a*q+(a-b)*q))
        nlinarith only [hg7]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-(b*b-b*q+a*q-(a-b)*q) ≤ 2*(a*r)
        nlinarith only [mul_nonneg hb hb, mul_nonneg hr (show 0 ≤ a-b by omega), hg6]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-(b*b-b*q+a*q-(a-b)*q) ≤ 2*(b*r)
        nlinarith only [mul_nonneg hb hb, hg6]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-(b*b-b*q+a*q-(a-b)*q) ≤ 2*(((a+b-c)*r+c*c)-a*(r-c))
        by_cases hsign1 : 0 ≤ r-a-c
        · nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hb, mul_nonneg hb hq,
          mul_nonneg hb (show 0 ≤ r-a-c by omega), mul_nonneg hc hc, mul_nonneg hc hp, mul_nonneg hc hq,
          mul_nonneg hc hg3]
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hc (show 0 ≤ -(r-a-c) by omega), hg6]
      · change (a+b-c)*r-(a*a-a*p-(a-b)*q)-(b*b-b*q+a*q-(a-b)*q) ≤ 2*(((a+b-c)*r+c*c)-b*(r-c))
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hc hc, mul_nonneg hc hp, mul_nonneg hc hq,
          mul_nonneg hc hg3, mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ r-c by omega), hg4]
        · nlinarith only [mul_nonneg hb hb, mul_nonneg hb hc, mul_nonneg hc hc,
          mul_nonneg hc (show 0 ≤ -(r-c) by omega), mul_nonneg hr (show 0 ≤ a-b by omega), hg4]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change 0 ≤ (a*b-a*q+a*(q-b))
        nlinarith only []
      · change 0 ≤ a*r
        nlinarith only [mul_nonneg ha hr]
      · change 0 ≤ b*r
        nlinarith only [mul_nonneg hb hr]
      · change 0 ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg hb hr, mul_nonneg hc hp, mul_nonneg hc hg3,
          mul_nonneg hc (show 0 ≤ q-b by omega)]
      · change 0 ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hr, mul_nonneg hc hp, mul_nonneg hc hg3,
          mul_nonneg hc (show 0 ≤ q-a by omega)]
      · change a*(r-c)-(a*a-a*p-a*(q-b)) ≤ (a*b-a*q+a*(q-b))
        nlinarith only [mul_nonneg ha hg3]
      · change a*(r-c)-(a*a-a*p-a*(q-b)) ≤ a*r
        nlinarith only [mul_nonneg ha hc, mul_nonneg ha hg2]
      · change a*(r-c)-(a*a-a*p-a*(q-b)) ≤ b*r
        nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hr]
      · change a*(r-c)-(a*a-a*p-a*(q-b)) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hr, mul_nonneg hc hp, mul_nonneg hc hg3,
          mul_nonneg hc (show 0 ≤ q-b by omega)]
      · change a*(r-c)-(a*a-a*p-a*(q-b)) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hg2, mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3]
      · change b*(r-c)-(b*b-b*q+a*q-a*(q-b)) ≤ (a*b-a*q+a*(q-b))
        nlinarith only [mul_nonneg hb hp, mul_nonneg hb hg3]
      · change b*(r-c)-(b*b-b*q+a*q-a*(q-b)) ≤ a*r
        nlinarith only [mul_nonneg ha hr, mul_nonneg hb hp, mul_nonneg hb hg3]
      · change b*(r-c)-(b*b-b*q+a*q-a*(q-b)) ≤ b*r
        nlinarith only [mul_nonneg hb hc, hW]
      · change b*(r-c)-(b*b-b*q+a*q-a*(q-b)) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg hc hp, mul_nonneg hc hq, mul_nonneg hc hg3, hW]
      · change b*(r-c)-(b*b-b*q+a*q-a*(q-b)) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hr, mul_nonneg hb hp, mul_nonneg hb hg3, mul_nonneg hc hp,
          mul_nonneg hc hg3, mul_nonneg hc (show 0 ≤ q-a by omega)]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-b*r ≤ (a*b-a*q+a*(q-b))
        nlinarith only [hg5]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-b*r ≤ a*r
        nlinarith only [mul_nonneg ha hr, hg5]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-b*r ≤ b*r
        nlinarith only [mul_nonneg hb hr, hg5]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-b*r ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hr, mul_nonneg hc hc]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-b*r ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hg2, mul_nonneg hb hc, mul_nonneg hc hc]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-a*(q-b)) ≤ (a*b-a*q+a*(q-b))
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha hp, mul_nonneg ha (show 0 ≤ q+r-a-b by omega), hg7]
        · nlinarith only [mul_nonneg hb (show 0 ≤ -(q+r-a-b) by omega), mul_nonneg hc hr]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-a*(q-b)) ≤ a*r
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha hp, mul_nonneg ha hr, mul_nonneg ha (show 0 ≤ q+r-a-b by omega), hg7]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb (show 0 ≤ -(q+r-a-b) by omega), mul_nonneg hc hr]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-a*(q-b)) ≤ b*r
        nlinarith only [mul_nonneg hc hr, hW]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-a*(q-b)) ≤ ((a+b-c)*r+c*c)-a*(r-c)
        nlinarith only [mul_nonneg ha hc, mul_nonneg hc hc, hW]
      · change (a+b-c)*r-a*r-(b*b-b*q+a*q-a*(q-b)) ≤ ((a+b-c)*r+c*c)-b*(r-c)
        nlinarith only [mul_nonneg ha hr, mul_nonneg hb hp, mul_nonneg hb hg3, mul_nonneg hc hc]
    · intro i
      fin_cases i
      · change 2*(0) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ r-c
        · nlinarith only [mul_nonneg hc hg3, mul_nonneg hp hr, mul_nonneg hq hr,
          mul_nonneg hg2 (show 0 ≤ r-c by omega)]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb hr, mul_nonneg hc (show 0 ≤ -(r-c) by omega)]
      · change 2*(a*(r-c)-(a*a-a*p-a*(q-b))) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg ha hg2, mul_nonneg ha hg3, mul_nonneg hb hr, mul_nonneg hc hp,
          mul_nonneg hc hg3, mul_nonneg hc (show 0 ≤ q-b by omega)]
      · change 2*(b*(r-c)-(b*b-b*q+a*q-a*(q-b))) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg ha hr, mul_nonneg hb hp, mul_nonneg hb hg3, mul_nonneg hc hp,
          mul_nonneg hc hg3, mul_nonneg hc (show 0 ≤ q-a by omega), hW]
      · change 2*((a+b-c)*r-(a*a-a*p-a*(q-b))-b*r) ≤ ((a+b-c)*r+c*c)
        nlinarith only [mul_nonneg ha hg2, mul_nonneg hb hr, mul_nonneg hc hc, hg5]
      · change 2*((a+b-c)*r-a*r-(b*b-b*q+a*q-a*(q-b))) ≤ ((a+b-c)*r+c*c)
        by_cases hsign1 : 0 ≤ q+r-a-b
        · nlinarith only [mul_nonneg ha hp, mul_nonneg ha hr, mul_nonneg ha (show 0 ≤ q+r-a-b by omega),
          mul_nonneg hc hc, hg7, hW]
        · nlinarith only [mul_nonneg ha hr, mul_nonneg hb (show 0 ≤ -(q+r-a-b) by omega), mul_nonneg hc hc,
          mul_nonneg hc hr, hW]
    · intro j
      fin_cases j
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-(b*b-b*q+a*q-a*(q-b)) ≤ 2*((a*b-a*q+a*(q-b)))
        nlinarith only [hg7]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-(b*b-b*q+a*q-a*(q-b)) ≤ 2*(a*r)
        nlinarith only [mul_nonneg ha hr, hg7]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-(b*b-b*q+a*q-a*(q-b)) ≤ 2*(b*r)
        nlinarith only [mul_nonneg hb hr, hg7]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-(b*b-b*q+a*q-a*(q-b)) ≤ 2*(((a+b-c)*r+c*c)-a*(r-c))
        nlinarith only [mul_nonneg ha hg3, mul_nonneg hb hr, mul_nonneg hc hc, mul_nonneg hc hp,
          mul_nonneg hc hg3, mul_nonneg hc (show 0 ≤ q-b by omega), hW]
      · change (a+b-c)*r-(a*a-a*p-a*(q-b))-(b*b-b*q+a*q-a*(q-b)) ≤ 2*(((a+b-c)*r+c*c)-b*(r-c))
        nlinarith only [mul_nonneg ha hr, mul_nonneg ha hg2, mul_nonneg hb hp, mul_nonneg hb hg3,
          mul_nonneg hc hc, mul_nonneg hc hp, mul_nonneg hc hg3, mul_nonneg hc (show 0 ≤ q-a by omega)]

-- This uses the block allocations of Allsop, Kotlar and Wanless (arXiv:2511.10548).
-- The last block is filled by eliminating its two diagonal entries to obtain bounds
-- on a single shared off-diagonal entry.
private theorem threeAllocates (a b c p q r : ℕ) (hcpos : 0 < c)
    (g₁ : p ≤ a) (g₂ : p+q ≤ a+b) (g₃ : p+q+r ≤ a+b+c)
    (g₄ : a*(p+q) ≤ a*a+b*q)
    (g₅ : a*(p+q+r) ≤ a*(a+b)+c*r)
    (g₆ : a*(p+q+r) ≤ a*a+b*q+(b+c)*r)
    (g₇ : a*p+(a+b)*(q+r) ≤ (a+b)*(a+b)+c*r) :
    ∃ z, Allocates (rowBlockSize p q r) (colBlockSize a b c) z := by
  let A : ℤ := a
  let B : ℤ := b
  let C : ℤ := c
  let P : ℤ := p
  let Q : ℤ := q
  let R : ℤ := r
  have hA : 0 ≤ A := Int.natCast_nonneg a
  have hB : 0 ≤ B := Int.natCast_nonneg b
  have hCpos : 0 < C := by dsimp [C]; exact_mod_cast hcpos
  have hP : 0 ≤ P := Int.natCast_nonneg p
  have hQ : 0 ≤ Q := Int.natCast_nonneg q
  have hR : 0 ≤ R := Int.natCast_nonneg r
  have h1 : P ≤ A := by dsimp [A,P]; exact_mod_cast g₁
  have h2 : P+Q ≤ A+B := by dsimp [A,B,P,Q]; exact_mod_cast g₂
  have h3 : P+Q+R ≤ A+B+C := by dsimp [A,B,C,P,Q,R]; exact_mod_cast g₃
  have h4 : A*(P+Q) ≤ A*A+B*Q := by dsimp [A,B,P,Q]; exact_mod_cast g₄
  have h5 : A*(P+Q+R) ≤ A*(A+B)+C*R := by dsimp [A,B,C,P,Q,R]; exact_mod_cast g₅
  have h6 : A*(P+Q+R) ≤ A*A+B*Q+(B+C)*R := by dsimp [A,B,C,P,Q,R]; exact_mod_cast g₆
  have h7 : A*P+(A+B)*(Q+R) ≤ (A+B)*(A+B)+C*R := by dsimp [A,B,C,P,Q,R]; exact_mod_cast g₇
  let x := lowerCorner A B Q
  obtain ⟨hx0,hx1,hx2,hx3,hx4,hx5⟩ := lowerCorner_bounds A B P Q hA hB hP hQ h1 h2 h4
  change 0 ≤ x at hx0
  change (A-B)*Q ≤ x at hx1
  change A*(Q-B) ≤ x at hx2
  change x ≤ A*Q at hx3
  change x ≤ A*A-A*P at hx4
  change x ≤ A*Q-B*Q+B*B at hx5
  let U := A*A-A*P-x
  let V := A*B-A*Q+x
  let W := B*B-B*Q+A*Q-x
  let D := A*R
  let E := B*R
  let L₁ := A*(R-C)
  let L₂ := B*(R-C)
  let L₃ := (A+B-C)*R
  let H₃ := L₃+C*C
  have hU : 0 ≤ U := by dsimp [U]; omega
  have hV : 0 ≤ V := by dsimp [V]; nlinarith only [hx2]
  have hW : 0 ≤ W := by dsimp [W]; omega
  obtain ⟨hbox,hll,huu⟩ := threeCornerBounds A B C P Q R x hA hB hCpos.le hP hQ hR
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hU hV hW (lowerCorner_cases A B Q hA hB hQ)
  obtain ⟨u,v,w,hu0,hu1,hv0,hv1,hw0,hw1,hs1,hs2,hs3,hs4,hs5,hs6⟩ :=
    chooseTopCorner U V W D E L₁ L₂ L₃ H₃ hU hW
      (by dsimp [L₁,D]; nlinarith only [mul_nonneg hA hCpos.le])
      (by dsimp [L₂,E]; nlinarith only [mul_nonneg hB hCpos.le])
      (by dsimp [L₃,D,E]; nlinarith only [mul_nonneg hCpos.le hR])
      (by dsimp [L₁,L₂,L₃,H₃]; nlinarith only [mul_nonneg hCpos.le (show 0 ≤ A+B+C-R by omega)])
      (by dsimp [H₃]; linarith only [mul_pos hCpos hCpos]) hbox hll huu
  let t : Fin 3 → Fin 3 → Fin 3 → ℤ :=
    ![![![A*P,0,0],![0,0,0],![0,0,0]],
      ![![x,A*Q-x,0],![A*Q-x,B*Q-A*Q+x,0],![0,0,0]],
      ![![u,v,D-u-v],![v,w,E-v-w],![D-u-v,E-v-w,-L₃+u+v+v+w]]]
  refine ⟨_, allocates_of_int t ?_ ?_ ?_ ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [t] <;>
      first | exact mul_nonneg hA hP | assumption | linarith only [hx3,hs2,hs4,hs5] | nlinarith only [hx1]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [t,rowBlockSize,colBlockSize,Fin.sum_univ_three] <;>
      dsimp [D,E,L₃,A,B,C,P,Q,R] <;> ring
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [t,rowBlockSize,colBlockSize,Fin.sum_univ_three] <;>
      dsimp [D,E,L₃,A,B,C,P,Q,R] <;> ring
  · intro j k
    dsimp [U] at hu1
    dsimp [V] at hv1
    dsimp [W] at hw1
    dsimp [L₁] at hs1
    dsimp [L₂] at hs3
    dsimp [H₃] at hs6
    fin_cases j <;> fin_cases k <;> simp [t,colBlockSize,Fin.sum_univ_three] <;>
      (try dsimp only [D,E]) <;>
      nlinarith only [hu1,hv1,hw1,hs1,hs3,hs6]

private theorem smallShape {m : Multiset ℕ} (hm : m.toFinset.card ≤ 3) :
    m.toFinset.card ≤ 1 ∨
    (∃ a b p q, m = (blockShape a b 0 p q 0 : Multiset ℕ)) ∨
    (m.toFinset.card = 3 ∧ ∃ a b c p q r, 0 < c ∧ m = (blockShape a b c p q r : Multiset ℕ)) := by
  let L := m.toFinset.sort (· ≤ ·)
  have hc : L.length = m.toFinset.card := Finset.length_sort _
  have hs : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hn : L.Nodup := Finset.sort_nodup _ _
  have hmem {x : ℕ} : x ∈ L ↔ x ∈ m := by simp [L]
  match L with
  | [] => exact Or.inl (by rw [← hc]; simp)
  | [a] => exact Or.inl (by rw [← hc]; simp)
  | [a,A] =>
    have haa : a ≤ A := by simpa using hs
    have hne : a ≠ A := by simpa using hn
    have H (t : ℕ) : t ∈ m ↔ t = a ∨ t = A := by
      rw [← hmem]; simp
    refine Or.inr (Or.inl ⟨a,A-a,m.count a,m.count A,?_⟩)
    have hA : a+(A-a) = A := by omega
    apply Multiset.ext.mpr
    intro t
    by_cases hta : t = a
    · subst t
      simp [blockShape, hA, Multiset.coe_count, List.count_append, List.count_replicate, hne, hne.symm]
    by_cases htA : t = A
    · subst t
      simp [blockShape, hA, Multiset.coe_count, List.count_append, List.count_replicate, hne, hne.symm]
    have ht : t ∉ m := fun hx => (H t).mp hx |>.elim hta htA
    rw [Multiset.count_eq_zero.mpr ht]
    simp [blockShape, hA, Multiset.coe_count, List.count_append, List.count_replicate,
      hta, htA, Ne.symm hta, Ne.symm htA]
  | [a,A,B] =>
    have hle : a ≤ A ∧ A ≤ B := by
      simp at hs
      exact ⟨hs.1.1, hs.2⟩
    have hne : a ≠ A ∧ a ≠ B ∧ A ≠ B := by
      simpa [and_assoc] using hn
    have H (t : ℕ) : t ∈ m ↔ t = a ∨ t = A ∨ t = B := by
      rw [← hmem]; simp
    refine Or.inr (Or.inr ⟨by rw [← hc]; simp, a,A-a,B-A,m.count a,m.count A,m.count B,by omega,?_⟩)
    have hA : a+(A-a) = A := by omega
    have hB : A+(B-A) = B := by omega
    have hbsub : B-A ≠ 0 := by omega
    apply Multiset.ext.mpr
    intro t
    by_cases hta : t = a
    · subst t
      simp [blockShape, hA, hB, hbsub, Multiset.coe_count, List.count_append, List.count_replicate,
        hne.1, hne.2.1, Ne.symm hne.1, Ne.symm hne.2.1]
    by_cases htA : t = A
    · subst t
      simp [blockShape, hA, hB, hbsub, Multiset.coe_count, List.count_append, List.count_replicate,
        hne.1, hne.2.2, Ne.symm hne.1, Ne.symm hne.2.2]
    by_cases htB : t = B
    · subst t
      simp [blockShape, hA, hB, hbsub, Multiset.coe_count, List.count_append, List.count_replicate,
        hne.2.1, hne.2.2, Ne.symm hne.2.1, Ne.symm hne.2.2]
    have ht : t ∉ m := fun hx => (H t).mp hx |>.elim hta (fun hy => hy.elim htA htB)
    rw [Multiset.count_eq_zero.mpr ht]
    simp [blockShape, hA, hB, hbsub, Multiset.coe_count, List.count_append, List.count_replicate,
      hta, htA, htB, Ne.symm hta, Ne.symm htA, Ne.symm htB]
  | a::A::B::C::rest =>
    rw [← hc] at hm
    simp only [List.length_cons] at hm
    omega

end WidePart

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R1.H3 := by
  intro n lam hw hm
  have hp (a : ℕ) (ha : a ∈ lam.parts) : 0 < a := lam.parts_pos ha
  rcases WidePart.smallShape hm with h | ⟨a,b,p,q,he⟩ | ⟨_,a,b,c,p,q,r,hc,he⟩
  · exact WidePart.latin_of_card_one hp hw h
  · rw [he] at hp hw ⊢
    obtain ⟨h1,h2,_,h3,_⟩ := WidePart.blockWideness a b 0 p q 0 hp hw
    obtain ⟨z,hz⟩ := WidePart.twoAllocates a b p q h1 h2 h3
    exact WidePart.allocationLatin a b 0 p q 0 z hz
  · rw [he] at hp hw ⊢
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := WidePart.blockWideness a b c p q r hp hw
    obtain ⟨z,hz⟩ := WidePart.threeAllocates a b c p q r hc h1 h2 h3 h4 h5 h6 h7
    exact WidePart.allocationLatin a b c p q r z hz

