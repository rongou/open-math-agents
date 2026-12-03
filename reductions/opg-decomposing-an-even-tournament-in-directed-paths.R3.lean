import OMAStatements.S_opg_decomposing_an_even_tournament_in_directed_paths
import Mathlib

/-!
A source and sink can be removed together without changing the excess at any
remaining vertex. From a decomposition on the smaller tournament, recover
the missing arcs with one two-edge source–vertex–sink path per old vertex and
the direct source–sink arc. Arc reversal also preserves total excess, so the
single-extreme case only needs to treat a source.

The two residuals are tournaments with no extreme vertex and tournaments with
a source but no sink.
-/

namespace OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R3

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths

open Finset

private def excess {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : ℕ :=
  ∑ v : V, ((univ.filter (fun w => D.Adj v w)).card - (univ.filter (fun w => D.Adj w v)).card)

private def pathDecomp {V : Type} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ (len : Fin k → ℕ) (path : (j : Fin k) → Fin (len j + 1) → V),
    (∀ j, IsDirectedPath D (path j)) ∧
    ∀ u v, D.Adj u v → ∃! j, OnPath (path j) u v

private def addExtremes {V : Type} (D : Digraph V) : Digraph (V ⊕ Bool) where
  Adj
    | .inl v, .inl w => D.Adj v w
    | .inr b, .inl _ => b = false
    | .inl _, .inr b => b = true
    | .inr b, .inr c => b = false ∧ c = true

private instance addedDecidable {V : Type} (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (addExtremes D).Adj := by
  intro a b
  cases a <;> cases b
  all_goals change Decidable _
  · exact ‹DecidableRel D.Adj› _ _
  · exact inferInstanceAs (Decidable (_ = (_ : Bool)))
  · exact inferInstanceAs (Decidable (_ = (_ : Bool)))
  · exact inferInstanceAs (Decidable ((_ = (_ : Bool)) ∧ (_ = (_ : Bool))))

private theorem filter_card_sum {V W : Type} [Fintype V] [Fintype W]
    (p : V ⊕ W → Prop) [DecidablePred p]
    (q : V → Prop) [DecidablePred q] (r : W → Prop) [DecidablePred r]
    (hq : ∀ v, p (.inl v) ↔ q v) (hr : ∀ w, p (.inr w) ↔ r w) :
    (univ.filter p).card = (univ.filter q).card + (univ.filter r).card := by
  classical
  rw [← card_disjSum]
  congr 1
  ext x
  cases x with
  | inl v => simpa using hq v
  | inr w => simpa using hr w

private theorem excess_addExtremes {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    excess (addExtremes D) = excess D + Fintype.card V + 1 := by
  classical
  let G := addExtremes D
  have hc0 : ((univ : Finset Bool).filter (· = false)).card = 1 := by decide
  have hc1 : ((univ : Finset Bool).filter (· = true)).card = 1 := by decide
  have outOld (v : V) : (univ.filter (G.Adj (.inl v))).card =
      (univ.filter (D.Adj v)).card + 1 := by
    rw [filter_card_sum _ (D.Adj v) (· = true) (fun _ => Iff.rfl) (fun _ => Iff.rfl),hc1]
  have inOld (v : V) : (univ.filter (fun w => G.Adj w (.inl v))).card =
      (univ.filter (fun w => D.Adj w v)).card + 1 := by
    rw [filter_card_sum _ (fun w => D.Adj w v) (· = false) (fun _ => Iff.rfl) (fun _ => Iff.rfl),hc0]
  have outStart : (univ.filter (G.Adj (.inr false))).card = Fintype.card V + 1 := by
    rw [filter_card_sum _ (fun _ => True) (· = true) (fun _ => ⟨fun _ => trivial,fun _ => rfl⟩)]
    · rw [filter_true,card_univ,hc1]
    · intro b
      change (false = false ∧ b = true) ↔ b = true
      simp
  have inStart : (univ.filter (fun w => G.Adj w (.inr false))).card = 0 := by
    apply card_eq_zero.mpr
    ext w
    cases w <;> simp [G,addExtremes]
  have outEnd : (univ.filter (G.Adj (.inr true))).card = 0 := by
    apply card_eq_zero.mpr
    ext w
    cases w <;> simp [G,addExtremes]
  change excess G = _
  unfold excess
  rw [Fintype.sum_sum_type]
  simp only [outOld,inOld,Nat.add_sub_add_right,Fintype.sum_bool,outStart,inStart,outEnd,
    Nat.zero_sub,Nat.sub_zero,zero_add,add_assoc]

private def spanLen {V : Type} (k : V ⊕ Unit) : ℕ :=
  match k with
  | .inl _ => 2
  | .inr _ => 1

private def spanPath {V : Type} (k : V ⊕ Unit) : Fin (spanLen k + 1) → V ⊕ Bool :=
  match k with
  | .inl v => ![Sum.inr false,Sum.inl v,Sum.inr true]
  | .inr _ => ![Sum.inr false,Sum.inr true]

private theorem spanPath_valid {V : Type} (D : Digraph V) (k : V ⊕ Unit) :
    IsDirectedPath (addExtremes D) (spanPath k) := by
  cases k with
  | inl v =>
    refine ⟨by simp [spanLen],?_,?_⟩
    · change Function.Injective (![Sum.inr false,Sum.inl v,Sum.inr true] : Fin 3 → V ⊕ Bool)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> rfl
  | inr u =>
    refine ⟨by simp [spanLen],?_,?_⟩
    · change Function.Injective (![Sum.inr false,Sum.inr true] : Fin 2 → V ⊕ Bool)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      exact ⟨rfl,rfl⟩

private theorem onPath_span_iff {V : Type} (k : V ⊕ Unit) (u v : V ⊕ Bool) :
    OnPath (spanPath k) u v ↔ match k with
    | .inl w => (u = Sum.inr false ∧ v = Sum.inl w) ∨ (u = Sum.inl w ∧ v = Sum.inr true)
    | .inr _ => u = Sum.inr false ∧ v = Sum.inr true := by
  cases k <;> simp [OnPath, spanPath, spanLen, Fin.exists_fin_succ,eq_comm]

private def allPathLen {V : Type} {k : ℕ} (len : Fin k → ℕ) :
    Fin k ⊕ (V ⊕ Unit) → ℕ
  | .inl j => len j
  | .inr q => spanLen q

private def allPath {V : Type} {k : ℕ} {len : Fin k → ℕ}
    (p : (j : Fin k) → Fin (len j + 1) → V) :
    (j : Fin k ⊕ (V ⊕ Unit)) → Fin (allPathLen len j + 1) → V ⊕ Bool
  | .inl j => Sum.inl ∘ p j
  | .inr q => spanPath q

private theorem reindex_path {V I : Type} [Fintype I] (D : Digraph V) (k : ℕ)
    (hi : Fintype.card I = k) (len : I → ℕ) (p : (i : I) → Fin (len i+1) → V)
    (hp : ∀ i, IsDirectedPath D (p i))
    (hc : ∀ u v, D.Adj u v → ∃! j, OnPath (p j) u v) :
    pathDecomp D k := by
  let e := Fintype.equivFinOfCardEq hi
  refine ⟨len ∘ e.symm,fun j => p (e.symm j),fun j => hp _,?_⟩
  intro u v huv
  obtain ⟨z,hz,huniq⟩ := hc u v huv
  refine ⟨e z,?_,?_⟩
  · change OnPath (p (e.symm (e z))) u v
    rw [e.symm_apply_apply]
    exact hz
  · intro y hy
    exact e.symm.injective ((huniq (e.symm y) hy).trans (e.symm_apply_apply z).symm)

private theorem onPath_old_iff {V : Type} {ℓ : ℕ} (p : Fin (ℓ+1) → V) (u v : V ⊕ Bool) :
    OnPath (Sum.inl ∘ p : Fin (ℓ+1) → V ⊕ Bool) u v ↔
      ∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ OnPath p a b := by
  unfold OnPath
  cases u <;> cases v <;> simp [eq_comm]

/-- Adding a source and a sink preserves an exact path decomposition. -/
private theorem exists_decomp_addExtremes {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : pathDecomp D (excess D)) :
    pathDecomp (addExtremes D) (excess (addExtremes D)) := by
  classical
  obtain ⟨len,paths,valid,cover⟩ := hD
  refine reindex_path (addExtremes D) _ ?_ (allPathLen len) (allPath paths) ?_ ?_
  · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,excess_addExtremes]
    omega
  · intro i
    cases i with
    | inr q => exact spanPath_valid D q
    | inl j => exact ⟨(valid j).1, Sum.inl_injective.comp (valid j).2.1, (valid j).2.2⟩
  · intro u v hu
    have htest (j : Fin (excess D) ⊕ (V ⊕ Unit)) :
        OnPath (allPath paths j) u v ↔ match j with
        | .inl k => ∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ OnPath (paths k) a b
        | .inr (.inl w) => (u = Sum.inr false ∧ v = Sum.inl w) ∨ (u = Sum.inl w ∧ v = Sum.inr true)
        | .inr (.inr _) => u = Sum.inr false ∧ v = Sum.inr true := by
      rcases j with k | (w | q)
      · exact onPath_old_iff _ _ _
      · exact onPath_span_iff _ _ _
      · exact onPath_span_iff _ _ _
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        obtain ⟨k,hk,huniq⟩ := cover a b hu
        refine ⟨Sum.inl k, (htest _).mpr ⟨a,b,rfl,rfl,hk⟩, ?_⟩
        rintro (j | (w | q)) hj <;> have h := (htest _).mp hj
        · obtain ⟨a',b',ha,hb,hp⟩ := h
          cases Sum.inl.inj ha
          cases Sum.inl.inj hb
          exact congrArg Sum.inl (huniq _ hp)
        · simp at h
        · simp at h
      | inr b =>
        have hb : b = true := hu
        subst b
        refine ⟨Sum.inr (Sum.inl a),(htest _).mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
        rintro (j | (w | q)) hj <;> have hh := (htest _).mp hj <;> simp_all
    | inr b =>
      cases v with
      | inl a =>
        have hb : b = false := hu
        subst b
        refine ⟨Sum.inr (Sum.inl a),(htest _).mpr (Or.inl ⟨rfl,rfl⟩),?_⟩
        rintro (j | (w | q)) hj <;> have hh := (htest _).mp hj <;> simp_all
      | inr a =>
        have hba : b = false ∧ a = true := hu
        obtain ⟨rfl,rfl⟩ := hba
        refine ⟨Sum.inr (Sum.inr ()),(htest _).mpr ⟨rfl,rfl⟩,?_⟩
        rintro (j | (w | q)) hj <;> have hh := (htest _).mp hj <;> simp_all

private theorem excess_eq_of_equiv {V W : Type} [Fintype V] [Fintype W]
    (D : Digraph V) (G : Digraph W) [DecidableRel D.Adj] [DecidableRel G.Adj]
    (e : V ≃ W) (he : ∀ u v, D.Adj u v ↔ G.Adj (e u) (e v)) :
    excess D = excess G := by
  classical
  unfold excess
  refine Fintype.sum_equiv e _ _ (fun v => ?_)
  congr 1
  · refine card_bij (fun w _ => e w) ?_ (fun a b _ _ h => e.injective h) ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _,(he _ _).mp (mem_filter.mp hw).2⟩
    · intro w hw
      exact ⟨e.symm w,mem_filter.mpr ⟨mem_univ _,(he _ _).mpr (by
        simpa using (mem_filter.mp hw).2)⟩,e.apply_symm_apply w⟩
  · refine card_bij (fun w _ => e w) ?_ (fun a b _ _ h => e.injective h) ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _,(he _ _).mp (mem_filter.mp hw).2⟩
    · intro w hw
      exact ⟨e.symm w,mem_filter.mpr ⟨mem_univ _,(he _ _).mpr (by
        simpa using (mem_filter.mp hw).2)⟩,e.apply_symm_apply w⟩

private theorem decomp_of_equiv {V W : Type}
    (D : Digraph V) (G : Digraph W) (e : V ≃ W)
    (he : ∀ u v, D.Adj u v ↔ G.Adj (e u) (e v))
    (k : ℕ) (h : pathDecomp D k) : pathDecomp G k := by
  obtain ⟨len,p,hpath,hcov⟩ := h
  refine ⟨len,fun j => e ∘ p j,?_ ,?_⟩
  · intro j
    refine ⟨(hpath j).1,e.injective.comp (hpath j).2.1,fun i => (he _ _).mp ((hpath j).2.2 i)⟩
  · intro a b hab
    let a' := e.symm a
    let b' := e.symm b
    have hab' : D.Adj a' b' := (he _ _).mpr (by simpa [a',b'] using hab)
    have hp (j : Fin k) : OnPath (e ∘ p j) a b ↔ OnPath (p j) a' b' := by
      unfold OnPath
      constructor
      · rintro ⟨i,hi,hj⟩
        exact ⟨i,e.injective (by simpa [a'] using hi),
          e.injective (by simpa [b'] using hj)⟩
      · rintro ⟨i,hi,hj⟩
        exact ⟨i,by simp [hi,a'],by simp [hj,b']⟩
    obtain ⟨j,hj,hu⟩ := hcov a' b' hab'
    exact ⟨j,(hp j).mpr hj,fun l hl => hu l ((hp l).mp hl)⟩

private def Dominates {V : Type} (D : Digraph V) (a : V) : Prop :=
  ∀ v, a ≠ v → D.Adj a v

private def Dominated {V : Type} (D : Digraph V) (b : V) : Prop :=
  ∀ v, b ≠ v → D.Adj v b

private def removeTwoIso {V : Type} [DecidableEq V] (a b : V) (hab : a ≠ b) :
    ({v : V // v ≠ a ∧ v ≠ b} ⊕ Bool) ≃ V where
  toFun
    | .inl v => v
    | .inr bit => if bit then b else a
  invFun v := if h : v = a then .inr false else
    if h' : v = b then .inr true else .inl ⟨v,h,h'⟩
  left_inv w := by
    cases w with
    | inl w => simp [w.property.1,w.property.2]
    | inr bit => cases bit <;> simp [Ne.symm hab]
  right_inv w := by
    dsimp only
    split_ifs with h h' <;> simp_all

private def restrictWithout {V : Type} (D : Digraph V) (a b : V) :
    Digraph {v : V // v ≠ a ∧ v ≠ b} where
  Adj u v := D.Adj u.val v.val

private instance restrictDec {V : Type} (D : Digraph V) (a b : V) [DecidableRel D.Adj] :
    DecidableRel (restrictWithout D a b).Adj := fun u v => ‹DecidableRel D.Adj› u.val v.val

private theorem addExtremes_remove_adj {V : Type} [DecidableEq V]
    (D : Digraph V) (hD : IsTournament D) (a b : V) (hab : a ≠ b)
    (ha : Dominates D a) (hb : Dominated D b) :
    ∀ u v, (addExtremes (restrictWithout D a b)).Adj u v ↔
      D.Adj (removeTwoIso a b hab u) (removeTwoIso a b hab v) := by
  rintro (u | (_|_)) (v | (_|_))
  · rfl
  · change false = true ↔ D.Adj u.val a
    simp [(hD.2 a u.val u.2.1.symm).mp (ha u.val u.2.1.symm)]
  · change true = true ↔ D.Adj u.val b
    simp [hb u.val u.2.2.symm]
  · change false = false ↔ D.Adj a v.val
    simp [ha v.val v.2.1.symm]
  · change (false = false ∧ false = true) ↔ D.Adj a a
    simp [hD.1]
  · change (false = false ∧ true = true) ↔ D.Adj a b
    simp [ha b hab]
  · change true = false ↔ D.Adj b v.val
    simp [(hD.2 v.val b v.2.2).mp (hb v.val v.2.2.symm)]
  · change (true = false ∧ false = true) ↔ D.Adj b a
    simp [(hD.2 a b hab).mp (ha b hab)]
  · change (true = false ∧ true = true) ↔ D.Adj b b
    simp [hD.1]

/-- A tournament with a source and a distinct sink has an optimal decomposition
whenever deleting those two vertices leaves a tournament with one. -/
private theorem exists_decomp_of_remove_extremes {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (hD : IsTournament D) (a b : V) (hab : a ≠ b)
    (ha : Dominates D a) (hb : Dominated D b)
    (hsmall : pathDecomp (restrictWithout D a b) (excess (restrictWithout D a b))) :
    pathDecomp D (excess D) := by
  let G := addExtremes (restrictWithout D a b)
  let e := removeTwoIso a b hab
  have he := addExtremes_remove_adj D hD a b hab ha hb
  have hG : pathDecomp G (excess G) := exists_decomp_addExtremes _ hsmall
  rw [← excess_eq_of_equiv G D e he]
  exact decomp_of_equiv G D e he _ hG

private theorem restrictTournament {V : Type} (D : Digraph V) (hD : IsTournament D) (a b : V) :
    IsTournament (restrictWithout D a b) := by
  refine ⟨fun x => hD.1 x.val,fun u v h => hD.2 u.val v.val (fun he => h (Subtype.ext he))⟩

/-- Checking the conjecture on tournaments without a distinct source–sink
pair is enough. When such a pair exists the order drops by two. -/
private theorem exists_decomp_of_cases
    (core : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      IsTournament D → Even (Fintype.card V) →
      (¬ ∃ a b, a ≠ b ∧ Dominates D a ∧ Dominated D b) → pathDecomp D (excess D)) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      IsTournament D → Even (Fintype.card V) → pathDecomp D (excess D) := by
  classical
  suffices hs : ∀ n (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      Fintype.card V = n → IsTournament D → Even n → pathDecomp D (excess D) from
    fun V _ _ D _ ht he => hs _ V D rfl ht he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ D _ hn ht he
    by_cases hpair : ∃ a b, a ≠ b ∧ Dominates D a ∧ Dominated D b
    · obtain ⟨a,b,hab,ha,hb⟩ := hpair
      let W := {v : V // v ≠ a ∧ v ≠ b}
      have hsize : Fintype.card W + 2 = n := by
        have hc := Fintype.card_congr (removeTwoIso a b hab)
        rw [Fintype.card_sum,Fintype.card_bool,hn] at hc
        exact hc
      have hlt : Fintype.card W < n := by omega
      have heW : Even (Fintype.card W) := by
        rw [← hsize] at he
        exact (Nat.even_add.mp he).mpr (by decide)
      exact exists_decomp_of_remove_extremes D ht a b hab ha hb
        (ih _ hlt W (restrictWithout D a b) rfl (restrictTournament D ht a b) heW)
    · exact core V D ht (hn ▸ he) hpair


private def reverseD {V : Type} (D : Digraph V) : Digraph V :=
  ⟨fun u v => D.Adj v u⟩

private instance reverseDec {V : Type} (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (reverseD D).Adj := fun u v => ‹DecidableRel D.Adj› v u

private theorem excess_reverse {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    excess (reverseD D) = excess D := by
  classical
  let out (v : V) := (univ.filter (fun w => D.Adj v w)).card
  let inn (v : V) := (univ.filter (fun w => D.Adj w v)).card
  have hmass : ∑ v : V, out v = ∑ v : V, inn v := by
    calc
      (∑ v : V, out v) = ∑ v : V, ∑ w : V, (if D.Adj v w then (1:ℕ) else 0) :=
        sum_congr rfl (fun v _ => (sum_boole (R := ℕ) (D.Adj v) univ).symm)
      _ = ∑ w : V, ∑ v : V, (if D.Adj v w then (1:ℕ) else 0) := sum_comm
      _ = ∑ w : V, inn w := sum_congr rfl (fun w _ => sum_boole (R := ℕ) (fun v => D.Adj v w) univ)
  change (∑ v : V, (inn v - out v)) = ∑ v : V, (out v - inn v)
  have hv (v : V) : inn v - out v + out v = out v - inn v + inn v := by omega
  have hs := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hv v)
  rw [sum_add_distrib,sum_add_distrib,hmass] at hs
  omega

private theorem tournament_reverse {V : Type} (D : Digraph V) (h : IsTournament D) :
    IsTournament (reverseD D) :=
  ⟨h.1,fun u v huv => h.2 v u huv.symm⟩

private theorem decomp_reverse {V : Type} (D : Digraph V) (k : ℕ)
    (h : pathDecomp (reverseD D) k) : pathDecomp D k := by
  obtain ⟨len,p,hpath,hcover⟩ := h
  refine ⟨len,fun j => p j ∘ Fin.rev,?_,?_⟩
  · intro j
    refine ⟨(hpath j).1,(hpath j).2.1.comp Fin.rev_injective,?_⟩
    intro i
    have h := (hpath j).2.2 i.rev
    change D.Adj (p j i.rev.succ) (p j i.rev.castSucc) at h
    simpa only [Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ] using h
  · intro u v huv
    have hp (j : Fin k) : OnPath (p j ∘ Fin.rev) u v ↔ OnPath (p j) v u := by
      constructor
      · rintro ⟨i,hi,hj⟩
        refine ⟨i.rev,?_,?_⟩
        · simpa only [Function.comp_apply,Fin.rev_succ] using hj
        · simpa only [Function.comp_apply,Fin.rev_castSucc] using hi
      · rintro ⟨i,hi,hj⟩
        refine ⟨i.rev,?_,?_⟩
        · simpa only [Function.comp_apply,Fin.rev_castSucc,Fin.rev_rev] using hj
        · simpa only [Function.comp_apply,Fin.rev_succ,Fin.rev_rev] using hi
    obtain ⟨j,hj,hu⟩ := hcover v u huv
    exact ⟨j,(hp j).mpr hj,fun w hw => hu w ((hp w).mp hw)⟩

/-- Core tournaments in which no vertex dominates all the others and no
vertex is dominated by all the others. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) →
    (¬ ∃ v, Dominates D v) → (¬ ∃ v, Dominated D v) →
    pathDecomp D (excess D)

/-- The other core consists of tournaments with a source and no sink. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) →
    (∃ v, Dominates D v) → (¬ ∃ v, Dominated D v) →
    pathDecomp D (excess D)

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_decomposing_an_even_tournament_in_directed_paths.main := by
  intro h1 h2
  change ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) → pathDecomp D (excess D)
  classical
  apply exists_decomp_of_cases
  intro V _ _ D _ ht he hpair
  by_cases ha : ∃ v, Dominates D v
  · by_cases hb : ∃ v, Dominated D v
    · exfalso
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      by_cases h : a = b
      · subst b
        have hv (v : V) : v = a := by
          by_contra hv
          exact (ht.2 a v (fun h => hv h.symm)).mp (ha v (fun h => hv h.symm)) (hb v (fun h => hv h.symm))
        have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨a,hv⟩
        rw [hc] at he
        exact (by decide : ¬ Even (1:ℕ)) he
      · exact hpair ⟨a,b,h,ha,hb⟩
    · exact h2 V D ht he ha hb
  · by_cases hb : ∃ v, Dominated D v
    · rw [← excess_reverse D]
      exact decomp_reverse D _ (h2 V (reverseD D) (tournament_reverse D ht) he hb ha)
    · exact h1 V D ht he ha hb

end OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R3
