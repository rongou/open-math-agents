import OMAStatements.S_mo_373493

-- Crux. For every n ≥ 8, every two distinct vertices a, b of Fin n, and
-- every permutation p of Fin n that moves a vertex outside {a,b}, let k
-- be its number of moved vertices. Among all simple graphs G on Fin n,
-- the fraction satisfying G.Adj x y ↔ G.Adj (p x) (p y) for every x,y
-- outside {a,b} is at most ((1/2)^(1/24))^(n*k).
-- The constraints are oriented by a fixed ordering of the unordered
-- edges. Values on the increasing constraints are determined by values
-- on their complement, as are values on the decreasing constraints.

noncomputable section

namespace OMA
open S_mo_373493
open scoped Classical
open Finset Filter

private def Matches {n : ℕ} (G : Graph n) (a b : Fin n)
    (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
    (G.Adj x y ↔ G.Adj (p x) (p y))

private def Active {n : ℕ} (a b : Fin n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ x, x ≠ a ∧ x ≠ b ∧ p x ≠ x

private def Rigid {n : ℕ} (G : Graph n) : Prop :=
  ∀ a b : Fin n, a ≠ b → ∀ p, Matches G a b p → ¬ Active a b p

private def extendCard {n : ℕ} {G H : Graph n} {a b : Fin n}
    (i : SimpleGraph.Iso (card G a) (card H b)) : Equiv.Perm (Fin n) :=
  (Equiv.optionSubtypeNe a).symm.trans
    ((Equiv.optionCongr i.toEquiv).trans (Equiv.optionSubtypeNe b))

private lemma extendCard_at {n : ℕ} {G H : Graph n} {a b : Fin n}
    (i : SimpleGraph.Iso (card G a) (card H b)) :
    extendCard i a = b := by
  have e : (Equiv.optionSubtypeNe a).symm a = none := by simp
  rw [extendCard, Equiv.trans_apply, e]
  rfl

private lemma extendCard_adj {n : ℕ} {G H : Graph n} {a b : Fin n}
    (i : SimpleGraph.Iso (card G a) (card H b)) (x y : Fin n)
    (hx : x ≠ a) (hy : y ≠ a) :
    G.Adj x y ↔ H.Adj (extendCard i x) (extendCard i y) := by
  have h := (i.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).symm
  have ex : (Equiv.optionSubtypeNe a).symm x = some ⟨x, hx⟩ := by
    apply (Equiv.optionSubtypeNe a).injective
    rw [Equiv.apply_symm_apply]
    rfl
  have ey : (Equiv.optionSubtypeNe a).symm y = some ⟨y, hy⟩ := by
    apply (Equiv.optionSubtypeNe a).injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [extendCard, Equiv.trans_apply, ex, ey]
  exact h

private lemma unique_extension {n : ℕ} {G H : Graph n} (hr : Rigid G)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (i : SimpleGraph.Iso (card G a) (card H c))
    (j : SimpleGraph.Iso (card G b) (card H d)) :
    extendCard i = extendCard j := by
  let f := extendCard i
  let g := extendCard j
  let t := g.symm c
  let p := g.trans f.symm
  have hf : f a = c := extendCard_at i
  have hg : g b = d := extendCard_at j
  have ht : g t = c := g.apply_symm_apply c
  have htb : b ≠ t := by
    intro h
    exact hcd (ht.symm.trans (h ▸ hg))
  have hp : p t = a := by
    change f.symm (g t) = a
    rw [ht, ← hf, f.symm_apply_apply]
  have hmatch : Matches G b t p := by
    intro x y xb xt yb yt
    have hx : p x ≠ a := fun h => xt (p.injective (h.trans hp.symm))
    have hy : p y ≠ a := fun h => yt (p.injective (h.trans hp.symm))
    have hx' : f (p x) = g x := f.apply_symm_apply (g x)
    have hy' : f (p y) = g y := f.apply_symm_apply (g y)
    exact (extendCard_adj j x y xb yb).trans
      (by change H.Adj (g x) (g y) ↔ _
          rw [← hx', ← hy']
          exact (extendCard_adj i (p x) (p y) hx hy).symm)
  have hfix (x : Fin n) (xb : x ≠ b) (xt : x ≠ t) : p x = x :=
    not_ne_iff.mp (fun h => hr b t htb p hmatch ⟨x, xb, xt, h⟩)
  have hat : a = t := by
    by_contra h
    exact h (p.injective ((hfix a hab h).trans hp.symm))
  have hother (x : Fin n) (hx : x ≠ b) : p x = x := by
    by_cases h : x = t
    · exact h.symm ▸ (hp.trans hat)
    · exact hfix x hx h
  have hb : p b = b := by
    by_contra h
    exact h (p.injective (hother (p b) h).symm).symm
  apply Equiv.ext
  intro x
  have hpx : p x = x := by
    by_cases h : x = b
    · simpa [h] using hb
    · exact hother x h
  exact (congrArg f hpx).symm.trans (f.apply_symm_apply (g x))

private lemma determines_of_rigid {n : ℕ} (hn : 3 ≤ n) {G : Graph n}
    (hG : Rigid G) : DeterminesPolynomial G := by
  let v : Fin 3 ↪ Fin n := ⟨fun x => ⟨x.val, x.isLt.trans_le hn⟩,
    fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  refine ⟨v, ?_⟩
  intro H h
  obtain ⟨w, hw⟩ := h
  let i (j : Fin 3) := (hw j).some
  have eq_ext (j : Fin 3) : extendCard (i 0) = extendCard (i j) := by
    by_cases hj : j = 0
    · subst j
      rfl
    · exact unique_extension hG (v.injective.ne (Ne.symm hj)) (w.injective.ne (Ne.symm hj))
        (i 0) (i j)
  have hAdj (x y : Fin n) :
      G.Adj x y ↔ H.Adj (extendCard (i 0) x) (extendCard (i 0) y) := by
    have hex : ∃ j : Fin 3, x ≠ v j ∧ y ≠ v j := by
      by_contra! h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have e01 : v 0 ≠ v 1 := v.injective.ne (by decide)
      have e02 : v 0 ≠ v 2 := v.injective.ne (by decide)
      have e12 : v 1 ≠ v 2 := v.injective.ne (by decide)
      grind
    obtain ⟨j, hx, hy⟩ := hex
    rw [eq_ext j]
    exact extendCard_adj (i j) x y hx hy
  let iso : G ≃g H := ⟨extendCard (i 0), fun {a b} => (hAdj a b).symm⟩
  unfold adjacencyPolynomial
  rw [← SimpleGraph.Iso.reindex_adjMatrix ℤ iso, Matrix.charpoly_reindex]

private abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def edge {n : ℕ} (x y : Fin n) (h : x ≠ y) : Edge n :=
  ⟨s(x,y), fun hd => h (Sym2.mk_isDiag_iff.mp hd)⟩

private def permEdge {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨Sym2.map p e.val, by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      change ¬ s(p x,p y).IsDiag
      exact fun h => he (Sym2.mk_isDiag_iff.mpr (p.injective (Sym2.mk_isDiag_iff.mp h)))⟩

private def bits {n : ℕ} (G : Graph n) (e : Edge n) : Bool :=
  decide (e.val ∈ G.edgeSet)

private def bitsEquiv (n : ℕ) : Graph n ≃ (Edge n → Bool) where
  toFun := bits
  invFun f := SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}
  left_inv G := by
    ext x y
    rw [SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨⟨h, he⟩, _⟩
      exact G.mem_edgeSet.mp (of_decide_eq_true he)
    · intro h
      exact ⟨⟨fun hd => h.ne (Sym2.mk_isDiag_iff.mp hd),
        decide_eq_true (G.mem_edgeSet.mpr h)⟩, h.ne⟩
  right_inv f := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp [bits, SimpleGraph.edgeSet_fromEdgeSet, Sym2.diagSet, e.property]

private lemma card_graph (n : ℕ) :
    Nat.card (Graph n) = 2 ^ Fintype.card (Edge n) := by
  rw [Nat.card_congr (bitsEquiv n), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool]

private def Moving {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter (fun x => p x ≠ x)

private def Kept {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  (univ.erase a).erase b

private lemma mem_kept {n : ℕ} {a b x : Fin n} :
    x ∈ Kept a b ↔ x ≠ a ∧ x ≠ b := by
  simp [Kept, and_comm]

private def Fits {n : ℕ} (a b : Fin n) (e : Edge n) : Prop :=
  ∀ x ∈ e.val, x ∈ Kept a b

private lemma bits_match {n : ℕ} {G : Graph n} {a b : Fin n}
    {p : Equiv.Perm (Fin n)} (h : Matches G a b p) (e : Edge n)
    (he : Fits a b e) : bits G e = bits G (permEdge p e) := by
  obtain ⟨e, hd⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx := mem_kept.mp (he x (by simp))
    have hy := mem_kept.mp (he y (by simp))
    change decide (s(x,y) ∈ G.edgeSet) = decide (s(p x,p y) ∈ G.edgeSet)
    simp only [G.mem_edgeSet]
    rw [h x y hx.1 hx.2 hy.1 hy.2]

private def MovedEdges {n : ℕ} (a b : Fin n) (p : Equiv.Perm (Fin n)) :
    Finset (Edge n) :=
  univ.filter (fun e => Fits a b e ∧ permEdge p e ≠ e)

private lemma many_moved_edges {n : ℕ} (a b : Fin n) (p : Equiv.Perm (Fin n)) :
    (Moving p ∩ Kept a b).card * (n - 4) ≤ 2 * (MovedEdges a b p).card := by
  let S := Moving p ∩ Kept a b
  let T (x : S) := ((Kept a b).erase x.val).erase (p x.val)
  have hold (x : S) (y : T x) : y.val ∈ Kept a b ∧ x.val ≠ y.val ∧ p x.val ≠ y.val := by
    have hy := y.property
    simp only [T, Finset.mem_erase] at hy
    exact ⟨hy.2.2, Ne.symm hy.2.1, Ne.symm hy.1⟩
  have hmov (x : S) : p x.val ≠ x.val := (mem_filter.mp (mem_inter.mp x.property).1).2
  let f (z : Σ x : S, T x) : MovedEdges a b p × Bool :=
    (⟨edge z.1.val z.2.val (hold z.1 z.2).2.1, by
      rw [MovedEdges, mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · intro t ht
        change t ∈ s(z.1.val,z.2.val) at ht
        rcases Sym2.mem_iff.mp ht with ht | ht
        · simpa only [ht] using (mem_inter.mp z.1.property).2
        · simpa only [ht] using (hold z.1 z.2).1
      · intro h
        have hh : s(p z.1.val,p z.2.val) = s(z.1.val,z.2.val) :=
          congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hh with hh | hh
        · exact hmov z.1 hh.1
        · exact (hold z.1 z.2).2.2 hh.1⟩, decide (z.1.val < z.2.val))
  have hfinj : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have he : s(x.val,y.val) = s(x'.val,y'.val) :=
      congrArg (fun z => z.1.val.val) h
    have ho : decide (x.val < y.val) = decide (x'.val < y'.val) :=
      congrArg Prod.snd h
    rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have ex : x = x' := Subtype.ext hx
      subst x'
      have ey : y = y' := Subtype.ext hy
      subst y'
      rfl
    · rw [← hx, ← hy] at ho
      have hne := (hold x y).2.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt_of_gt hlt] at ho
      · simp [hgt, not_lt_of_gt hgt] at ho
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm] at hcard
  refine le_trans ?_ hcard
  calc
    S.card * (n - 4) = ∑ _x : S, (n - 4) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum ?_
  intro x _
  rw [Fintype.card_coe]
  have erase_bound {s : Finset (Fin n)} {v : Fin n} : s.card ≤ (s.erase v).card + 1 := by
    by_cases h : v ∈ s
    · rw [Finset.card_erase_of_mem h]
      have := Finset.card_pos.mpr ⟨v, h⟩
      omega
    · simp [Finset.erase_eq_of_notMem h]
  have h0 : (univ : Finset (Fin n)).card = n := by simp
  have h1 := erase_bound (s := univ) (v := a)
  have h2 := erase_bound (s := univ.erase a) (v := b)
  have h3 := erase_bound (s := Kept a b) (v := x.val)
  have h4 := erase_bound (s := (Kept a b).erase x.val) (v := p x.val)
  dsimp only [T, Kept] at *
  omega

private lemma support_active_bound {n : ℕ} {a b : Fin n} {p : Equiv.Perm (Fin n)}
    (h : Active a b p) : (Moving p).card ≤ 3 * (Moving p ∩ Kept a b).card := by
  have eq : Moving p ∩ Kept a b = ((Moving p).erase a).erase b := by
    ext x
    simp only [mem_inter, mem_kept, mem_erase]
    tauto
  have hp : 0 < (Moving p ∩ Kept a b).card := by
    obtain ⟨x, hx, hy, hm⟩ := h
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨by simp [Moving, hm], mem_kept.mpr ⟨hx, hy⟩⟩⟩
  have he {s : Finset (Fin n)} {v : Fin n} : s.card ≤ (s.erase v).card + 1 := by
    by_cases hh : v ∈ s
    · rw [card_erase_of_mem hh]
      omega
    · simp [erase_eq_of_notMem hh]
  have he1 := he (s := Moving p) (v := a)
  have he2 := he (s := (Moving p).erase a) (v := b)
  rw [eq] at hp ⊢
  omega

private lemma matching_card_bound {n : ℕ} (a b : Fin n) (p : Equiv.Perm (Fin n))
    (T : Finset (Edge n)) (r : Edge n → ℕ)
    (hT : ∀ e ∈ T, Fits a b e)
    (hr : ∀ e ∈ T, r (permEdge p e) < r e) :
    Nat.card {G : Graph n // Matches G a b p} ≤
      2 ^ (Fintype.card (Edge n) - T.card) := by
  let f (G : {G : Graph n // Matches G a b p}) (e : {e : Edge n // e ∉ T}) :=
    bits G.val e.val
  have hf : Function.Injective f := by
    intro G H h
    apply Subtype.ext
    apply (bitsEquiv n).injective
    change bits G.val = bits H.val
    have hEq (j : ℕ) : ∀ e, r e = j → bits G.val e = bits H.val e := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro e he
        by_cases ht : e ∈ T
        · have hlt := hr e ht
          rw [he] at hlt
          exact (bits_match G.property e (hT e ht)).trans
            ((ih _ hlt _ rfl).trans (bits_match H.property e (hT e ht)).symm)
        · exact congrFun h ⟨e, ht⟩
    exact funext (fun e => hEq _ e rfl)
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := {e : Edge n // e ∉ T}),
    Fintype.card_subtype_compl, Fintype.card_coe] at hle
  exact hle

private def rate : ℝ := (1 / 2 : ℝ) ^ (1 / 24 : ℝ)

private lemma rate_pos : 0 < rate := Real.rpow_pos_of_pos (by norm_num) _

private lemma rate_lt : rate < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

private lemma matching_fraction {n : ℕ} (hn : 8 ≤ n) {a b : Fin n}
    {p : Equiv.Perm (Fin n)} (hp : Active a b p) :
    (Nat.card {G : Graph n // Matches G a b p} : ℝ) / (Nat.card (Graph n) : ℝ) ≤
      rate ^ (n * (Moving p).card) := by
  let K := MovedEdges a b p
  let E := Fintype.card (Edge n)
  let order := Fintype.equivFin (Edge n)
  let r (e : Edge n) := (order e).val
  let D := K.filter (fun e => r (permEdge p e) < r e)
  let U := K.filter (fun e => ¬ r (permEdge p e) < r e)
  have hdu : D.card + U.card = K.card := card_filter_add_card_filter_not _
  have hU (e : Edge n) (he : e ∈ U) : r e < r (permEdge p e) := by
    have hm : permEdge p e ≠ e :=
      (mem_filter.mp (mem_filter.mp he).1).2.2
    have hne : r (permEdge p e) ≠ r e := fun h => hm (order.injective (Fin.ext h))
    exact lt_of_le_of_ne (Nat.le_of_not_gt (mem_filter.mp he).2) (Ne.symm hne)
  have hex : ∃ T : Finset (Edge n), K.card ≤ 2 * T.card ∧
      Nat.card {G : Graph n // Matches G a b p} ≤ 2 ^ (E - T.card) := by
    by_cases h : U.card ≤ D.card
    · refine ⟨D, by omega, matching_card_bound a b p D r ?_ ?_⟩
      · exact fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1
      · exact fun e he => (mem_filter.mp he).2
    · refine ⟨U, by omega, matching_card_bound a b p U (fun e => E - r e) ?_ ?_⟩
      · exact fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1
      · intro e he
        have hlt := hU e he
        have eh : r (permEdge p e) < E := (order (permEdge p e)).isLt
        omega
  obtain ⟨T, hT, hcard⟩ := hex
  have hTE : T.card ≤ E := card_le_univ T
  have hm := many_moved_edges a b p
  change (Moving p ∩ Kept a b).card * (n - 4) ≤ 2 * K.card at hm
  have hk : n * (Moving p).card ≤ 24 * T.card := calc
    n * (Moving p).card ≤ (2 * (n - 4)) * (3 * (Moving p ∩ Kept a b).card) :=
      Nat.mul_le_mul (by omega) (support_active_bound hp)
    _ = 6 * ((Moving p ∩ Kept a b).card * (n - 4)) := by ring
    _ ≤ 24 * T.card := by omega
  have hkr : (1 / 24 : ℝ) * ((n * (Moving p).card : ℕ) : ℝ) ≤ (T.card : ℝ) := by
    have h := (show ((n * (Moving p).card : ℕ) : ℝ) ≤ ((24 * T.card : ℕ) : ℝ) by
      exact_mod_cast hk)
    push_cast at h ⊢
    linarith
  have hcardR : (Nat.card {G : Graph n // Matches G a b p} : ℝ) ≤
      (2 : ℝ) ^ (E - T.card) := by exact_mod_cast hcard
  rw [card_graph, Nat.cast_pow, Nat.cast_ofNat]
  change _ / (2 : ℝ) ^ E ≤ _
  calc
    _ / (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E - T.card) / (2 : ℝ) ^ E :=
      div_le_div_of_nonneg_right hcardR (by positivity)
    _ = (1 / 2 : ℝ) ^ T.card := by
      have den : (2 : ℝ) ^ E = 2 ^ (E - T.card) * 2 ^ T.card := by
        rw [← pow_add, Nat.sub_add_cancel hTE]
      rw [den, one_div, inv_pow]
      field_simp
    _ ≤ rate ^ (n * (Moving p).card) := by
      rw [rate, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hkr

private abbrev PermSize (n k : ℕ) :=
  {p : Equiv.Perm (Fin n) // (Moving p).card = k}

private lemma perm_size_bound (n k : ℕ) : Nat.card (PermSize n k) ≤ (n ^ 2) ^ k := by
  let enum (p : PermSize n k) : Fin k ↪o Fin n :=
    (Moving p.val).orderEmbOfFin p.property
  let f (p : PermSize n k) : (Fin k → Fin n) × (Fin k → Fin n) :=
    (enum p, fun i => p.val (enum p i))
  have hf : Function.Injective f := by
    intro p q h
    have h1 : (enum p : Fin k → Fin n) = enum q := congrArg Prod.fst h
    have h2 : (fun i => p.val (enum p i)) = (fun i => q.val (enum q i)) :=
      congrArg Prod.snd h
    have hp : Set.range (enum p) = ↑(Moving p.val) :=
      (Moving p.val).range_orderEmbOfFin p.property
    have hq : Set.range (enum q) = ↑(Moving q.val) :=
      (Moving q.val).range_orderEmbOfFin q.property
    have hs : Moving p.val = Moving q.val := by
      apply Finset.coe_injective
      rw [← hp, ← hq, h1]
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ Moving p.val
    · have hx' : x ∈ Set.range (enum p) := by
        rw [hp]
        exact hx
      obtain ⟨i, rfl⟩ := hx'
      rw [congrFun h2 i, congrFun h1 i]
    · have hx' : x ∉ Moving q.val := hs ▸ hx
      have hpx : p.val x = x := by simpa [Moving] using hx
      have hqx : q.val x = x := by simpa [Moving] using hx'
      exact hpx.trans hqx.symm
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_two, mul_pow] using hc

private abbrev Failure {n : ℕ} (a b : Fin n) (p : Equiv.Perm (Fin n)) :=
  {G : Graph n // a ≠ b ∧ Active a b p ∧ Matches G a b p}

private abbrev Witness (n : ℕ) :=
  Σ a : Fin n, Σ b : Fin n, Σ k : Fin n, Σ p : PermSize n (k.val + 1), Failure a b p.val

private lemma bad_card_bound (n : ℕ) :
    Nat.card {G : Graph n // ¬ Rigid G} ≤ Nat.card (Witness n) := by
  have get (G : {G : Graph n // ¬ Rigid G}) :
      ∃ w : Witness n, w.2.2.2.2.val = G.val := by
    have h := G.property
    simp only [Rigid, not_forall, Classical.not_imp, not_not] at h
    obtain ⟨a, b, hab, p, hp, ha⟩ := h
    have hk0 : 0 < (Moving p).card := by
      obtain ⟨x, _, _, hx⟩ := ha
      exact card_pos.mpr ⟨x, by simp [Moving, hx]⟩
    have hk1 : (Moving p).card ≤ n := by simpa using card_le_univ (Moving p)
    let k : Fin n := ⟨(Moving p).card - 1, by omega⟩
    exact ⟨⟨a, b, k, ⟨p, by change _ = (Moving p).card - 1 + 1; omega⟩,
      ⟨G.val, hab, ha, hp⟩⟩, rfl⟩
  apply Nat.card_le_card_of_injective (fun G => (get G).choose)
  intro G H h
  apply Subtype.ext
  exact (get G).choose_spec.symm.trans ((congrArg (fun w : Witness n => w.2.2.2.2.val) h).trans
    (get H).choose_spec)

private lemma failure_fraction {n : ℕ} (hn : 8 ≤ n) (a b : Fin n)
    (p : Equiv.Perm (Fin n)) :
    (Nat.card (Failure a b p) : ℝ) / (Nat.card (Graph n) : ℝ) ≤
      rate ^ (n * (Moving p).card) := by
  have hr := rate_pos
  by_cases hp : Active a b p
  · refine le_trans ?_ (matching_fraction hn hp)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.card_le_card_of_injective
      (fun G : Failure a b p => (⟨G.val, G.property.2.2⟩ : {G : Graph n // Matches G a b p}))
      (fun _ _ h => Subtype.ext (congrArg (fun G : {G : Graph n // Matches G a b p} => G.val) h))
  · letI : IsEmpty (Failure a b p) := ⟨fun G => hp G.property.2.1⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Nat.cast_zero, zero_div]
    positivity

private lemma bad_fraction_bound (n : ℕ) (hn : 8 ≤ n)
    (hbase : (n : ℝ)^2 * rate^n ≤ 1) :
    (Nat.card {G : Graph n // ¬ Rigid G} : ℝ) / (Nat.card (Graph n) : ℝ) ≤
      (n : ℝ)^5 * rate^n := by
  letI (k : Fin n) : Fintype (PermSize n (k.val + 1)) := Fintype.ofFinite _
  have hr := rate_pos
  let den := (Nat.card (Graph n) : ℝ)
  have hs (a b k : Fin n) :
      (∑ p : PermSize n (k.val + 1), (Nat.card (Failure a b p.val) : ℝ) / den) ≤
        (n : ℝ)^2 * rate^n := by
    calc
      _ ≤ ∑ _p : PermSize n (k.val + 1), (rate ^ n) ^ (k.val + 1) := by
        apply sum_le_sum
        intro p _
        simpa only [p.property, pow_mul] using failure_fraction hn a b p.val
      _ = (Nat.card (PermSize n (k.val + 1)) : ℝ) * (rate ^ n) ^ (k.val + 1) := by
        simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
      _ ≤ ((n : ℝ)^2) ^ (k.val + 1) * (rate^n) ^ (k.val + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast perm_size_bound n (k.val + 1)
      _ = ((n : ℝ)^2 * rate^n) ^ (k.val + 1) := (mul_pow _ _ _).symm
      _ ≤ (n : ℝ)^2 * rate^n := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hbase)
  calc
    _ ≤ (Nat.card (Witness n) : ℝ) / den := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast bad_card_bound n
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ p : PermSize n (k.val + 1),
        (Nat.card (Failure a b p.val) : ℝ) / den := by
      simp only [Witness, Nat.card_sigma, Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, ∑ _k : Fin n, (n : ℝ)^2 * rate^n := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro k _
      exact hs a b k
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

private lemma typical_rigid :
    Tendsto (fun n : ℕ => (Nat.card {G : Graph n // ¬ Rigid G} : ℝ) /
      (Nat.card (Graph n) : ℝ)) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _
    (tendsto_pow_const_mul_const_pow_of_lt_one 5 rate_pos.le rate_lt)
  have hb := tendsto_pow_const_mul_const_pow_of_lt_one 2 rate_pos.le rate_lt
  filter_upwards [eventually_ge_atTop 8, hb.eventually (eventually_lt_nhds zero_lt_one)]
    with n hn hbase
  exact bad_fraction_bound n hn hbase.le

private lemma probability_ge (n : ℕ) (hn : 3 ≤ n) :
    1 - (Nat.card {G : Graph n // ¬ Rigid G} : ℝ) / (Nat.card (Graph n) : ℝ) ≤
      probability n := by
  have hcomp : Nat.card {G : Graph n // Rigid G} + Nat.card {G : Graph n // ¬ Rigid G} =
      Nat.card (Graph n) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have h := Fintype.card_subtype_le (fun G : Graph n => Rigid G)
    omega
  have hden : (0 : ℝ) < (Nat.card (Graph n) : ℝ) := by rw [card_graph]; positivity
  have hs : (Nat.card {G : Graph n // Rigid G} : ℝ) / (Nat.card (Graph n) : ℝ) +
      (Nat.card {G : Graph n // ¬ Rigid G} : ℝ) / (Nat.card (Graph n) : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hcomp, div_self hden.ne']
  have hle : Nat.card {G : Graph n // Rigid G} ≤ Nat.card {G : Graph n // DeterminesPolynomial G} :=
    Nat.card_le_card_of_injective (fun G => ⟨G.val, determines_of_rigid hn G.property⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun G : {G : Graph n // DeterminesPolynomial G} => G.val) h))
  have hratio : (Nat.card {G : Graph n // Rigid G} : ℝ) / (Nat.card (Graph n) : ℝ) ≤
      probability n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) hden.le
  linarith

private lemma probability_le (n : ℕ) : probability n ≤ 1 := by
  unfold probability
  have hden : (0 : ℝ) < (Nat.card (Graph n) : ℝ) := by rw [card_graph]; positivity
  apply (div_le_one hden).mpr
  exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end OMA

open OMA OMA.S_mo_373493 Filter

theorem OMA.solution : type_of% @OMA.S_mo_373493.main := by
  have lower : Tendsto (fun n : ℕ => 1 - (Nat.card {G : Graph n // ¬ Rigid G} : ℝ) /
      (Nat.card (Graph n) : ℝ)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub typical_rigid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn using probability_ge n hn
  · exact Eventually.of_forall probability_le
